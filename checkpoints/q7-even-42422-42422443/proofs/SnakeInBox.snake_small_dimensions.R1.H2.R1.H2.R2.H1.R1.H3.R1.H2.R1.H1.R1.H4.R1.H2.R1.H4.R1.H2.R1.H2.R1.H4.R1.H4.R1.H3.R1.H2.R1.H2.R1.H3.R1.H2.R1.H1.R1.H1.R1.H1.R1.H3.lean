import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 1080949679992766492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 666609716033650700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305946681) (lf 990893080071340088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5033385995) (lf 14362894422) (lf 5033385995) (lf 5033385995)) (node (lf 133603213598867) (lf 117660629778496) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 81370840170516) (lf 66526426882073) (lf 66526426882073)) (lf 1056879)) (node (node (lf 12013723795) (lf 1135026965952036954) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 1080981565829988436) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1597603) (lf 13556596784) (lf 1597603) (lf 1597603)) (lf 3162407)) (node (node (lf 88521223348365) (lf 10469212184) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 16376127604) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 134156257230956) (lf 16040943791) (lf 16040943791)) (lf 3227993))) (node (node (node (lf 1204363) (lf 878294296783290396) (lf 1204363) (lf 1204363)) (node (lf 11342758024) (lf 8855220874082240544808) (lf 11342758024) (lf 11342758024)) (node (lf 1728595) (lf 801717702841729036) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 107759119499332) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86321394720907) (lf 107214598209590) (lf 86321394720907) (lf 86321394720907)) (node (lf 1387172460931514418) (lf 138552827412566) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1126020867820241098) (lf 882786896194338836) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1958079)) (node (node (lf 10000416900) (lf 702640712344371216) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150620029098) (lf 990866691188293640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 134152364916786) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 221207) (lf 12214255640) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 1062957271447494724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541484) (lf 1062942977796407338) (lf 140753663541484) (lf 140753663541484)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 981874339434151964) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 963862685006069800) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1062926485121990668) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072701) (lf 1098999263142838352) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 1135014320964337722) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 864791189650931766) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 9003001981259928535060) (lf 14832853149) (lf 14832853149)) (lf 17248952513)) (node (node (lf 84628054252196339615170568) (lf 113259361976336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472891) (lf 882786897200971796) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742763) (lf 13153992772) (lf 7315742763) (lf 7315742763)) (lf 3260741)) (node (node (lf 2214830105) (lf 1116998268757737496) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 120953259155548) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 1062952873400696880) (lf 2007157) (lf 2007157)) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 1116985077504344104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622097) (lf 138550143057966) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 134150351650836) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719085)) (node (node (lf 82209907429036952849072140) (lf 1135020368882270286) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4362543145) (lf 9150566950839874437184) (lf 4362543145) (lf 4362543145)) (node (lf 876647) (lf 129753513033766) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 14698111115) (lf 7896071233846752313360) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 13154115652) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868452) (lf 14764703824) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244369)) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 14832722061) (lf 9127460872) (lf 14832722061) (lf 14832722061)) (node (lf 7986798679) (lf 1062970465587003440) (lf 7986798679) (lf 7986798679)) (lf 878287698908119056)))) (node (node (node (node (lf 90119) (lf 105564055535640) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 9395634188) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445145505848) (lf 9002893916859104002108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 138551351017536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711885015) (lf 7231952420594004721684) (lf 16711885015) (lf 16711885015)) (lf 974959)) (node (node (lf 14161436819) (lf 1135043456478969976) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 8855419057754612645974) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 14764703792) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 121508719763613) (lf 1080949679992307736) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 105015708942384) (lf 1728707) (lf 1728707)) (node (lf 8855513644349823500462) (lf 891803990382477350) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139))) (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 819747496795750440) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 76971183046668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 9002956971651933814852) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940485) (lf 1116999922186387510) (lf 9731940485) (lf 9731940485)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020317460381850) (lf 7748524305053594992660) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8658067521)) (node (node (lf 1677910023) (lf 6420223621556246741008) (lf 1677910023) (lf 1677910023)) (node (lf 1548349) (lf 9396019212) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 115461069619256) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 86441664369572614215221262) (lf 688152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893165191) (lf 1062958370959122502) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 882806686598234160) (lf 7852679219) (lf 7852679219)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1116982328255512604) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943849737030778894) (lf 8855401018067335692328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158341) (lf 97866467393556) (lf 64327135158341) (lf 64327135158341)) (node (lf 68726792364093) (lf 1062968266563846232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892968591) (lf 981890282822516800) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 93469628776486) (lf 16980353181) (lf 16980353181)) (lf 3195139)) (node (node (lf 3959660571) (lf 131951059927056) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 81370840555540) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726091) (lf 13154189380) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 4362346521) (lf 131948912214040) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 6789032397843495747592) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389566549) (lf 990899676335603760) (lf 8389566549) (lf 8389566549)) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 12215148598) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446953) (lf 119858981978166) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 765693303735009300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664527069)) (node (node (lf 720655664502898824) (lf 131952334995540) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639529) (lf 981897974504915022) (lf 8120639529) (lf 8120639529)) (node (lf 1990885) (lf 103365502009386) (lf 1990885) (lf 1990885)) (lf 3522841)) (node (node (lf 33537050976269) (lf 7896134284241535614992) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288176160) (lf 13556768842) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16980517101) (lf 118761349382226) (lf 16980517101) (lf 16980517101)) (lf 3277139)) (node (node (lf 88859811084653856798556166) (lf 138548935098396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906414733) (lf 129751499767816) (lf 15906414733) (lf 15906414733)) (node (lf 16712130775) (lf 7748479285549995622450) (lf 16712130775) (lf 16712130775)) (lf 837759150552727568)))) (node (node (node (node (lf 1138821) (lf 117658683621400) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 11274977320) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855776862350) (lf 111060070252556) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905775325369) (lf 1098981670956695612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11476885643) (lf 16644595832) (lf 11476885643) (lf 11476885643)) (node (lf 7852204083) (lf 136353267253326) (lf 7852204083) (lf 7852204083)) (node (lf 51133398278219) (lf 9002839851673342902292) (lf 51133398278219) (lf 51133398278219)) (lf 2105591)) (node (node (lf 46731190542357) (lf 9663873040) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 630578720997998600) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 101167015591986) (lf 7852564549) (lf 7852564549)) (lf 3326257)) (node (node (lf 121508719730829) (lf 864783491727163416) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 12818448432) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722499121) (lf 91266445082662) (lf 62129722499121) (lf 62129722499121)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 878304192388087836) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 864783493069537320) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 7305757406889440149516) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 8117513259410799607882) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 102265520816186) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 8855256906177794457646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 945837291111841812) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 12282159251) (lf 756683907872915472) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 909804096918732812) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860044900) (lf 134152767569976) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440961)) (node (node (lf 1564833) (lf 16643981336) (lf 1564833) (lf 1564833)) (node (lf 14564253893) (lf 1062960569982378058) (lf 14564253893) (lf 14564253893)) (node (lf 16443662547) (lf 1062950674377408560) (lf 16443662547) (lf 16443662547)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 9150666016837537234984) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 108861583835156) (lf 64327672078421) (lf 64327672078421)) (lf 114852675792889672121417788)) (node (node (lf 26939175854089) (lf 113260637093966) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655849) (lf 9298239979323086733370) (lf 3825655849) (lf 3825655849)) (node (lf 778319) (lf 103365233573926) (lf 778319) (lf 778319)) (lf 3293449)) (node (node (lf 6107389979) (lf 7084333429808762830864) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 12819152934) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 13288407110) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 1319069) (lf 92369446043676) (lf 1319069) (lf 1319069)) (node (lf 15772377291) (lf 91268592222216) (lf 15772377291) (lf 15772377291)) (node (lf 1135043461982863588) (lf 120952453726256) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3359103))) (node (node (node (lf 9731907717) (lf 12886237248) (lf 9731907717) (lf 9731907717)) (node (lf 11216124826914795094032) (lf 105565599039546) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270019068102) (lf 828743699055116308) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445872513900345131228)) (node (node (lf 87970662170760) (lf 138551552344148) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279021593) (lf 8043744299713359953998) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 120957688315946) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 85835946946058649289785356) (lf 1080943082922999824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 14093639762) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584211023) (lf 134154512400466) (lf 7584211023) (lf 7584211023)) (lf 3539285)) (node (node (lf 127005338443943) (lf 9297996768450533867548) (lf 127005338443943) (lf 127005338443943)) (node (lf 129755929673868) (lf 972852292208689160) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577781975) (lf 9002893914660080746552) (lf 16577781975) (lf 16577781975)) (lf 981874338628845584)))) (node (node (node (node (lf 1138823) (lf 131952334995480) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 184723389923344) (lf 120955675049996) (lf 184723389923344) (lf 184723389923344)) (node (lf 141303956054201) (lf 8117459212916736180292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1155085) (lf 1135014320159031342) (lf 1155085) (lf 1155085)) (node (lf 4094107669) (lf 16643981396) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357895706) (lf 846758099175309332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 5704491029) (lf 1080943082922508304) (lf 5704491029) (lf 5704491029)) (node (lf 138001394393259) (lf 882780300131205128) (lf 138001394393259) (lf 138001394393259)) (node (lf 134156258156740) (lf 11946033202) (lf 134156258156740) (lf 134156258156740)) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 1080956277062172696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613957) (lf 909834883244310596) (lf 1613957) (lf 1613957)) (node (lf 111225898279995991730552880) (lf 6936777505910978658346) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3260771))) (node (node (node (lf 9463472261) (lf 89620667334684) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 9298023796645367906344) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970752647314) (lf 990868890010124300) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 1098993765584617552) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 981891933633462330) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 9150449847353957941294) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 1098959680724140052) (lf 1810651) (lf 1810651)) (lf 17249018097)) (node (node (lf 14429905047) (lf 95667175669776) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 1062926485121916940) (lf 8389140541) (lf 8389140541)) (node (lf 13282196226605860028456) (lf 12617318460) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567)) (node (node (lf 1564823) (lf 864791188308672536) (lf 1564823) (lf 1564823)) (node (lf 14497136836) (lf 1098993765584617535) (lf 14497136836) (lf 14497136836)) (node (lf 16846315731) (lf 909830483788398640) (lf 16846315731) (lf 16846315731)) (lf 3408249))) (node (node (node (lf 13355835527) (lf 92369916166184) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 118757188632596) (lf 64327403610133) (lf 64327403610133)) (lf 139105067245757)) (node (node (lf 44532435656717) (lf 981897979403911246) (lf 44532435656717) (lf 44532435656717)) (node (lf 35737953558553) (lf 1080969471202066496) (lf 35737953558553) (lf 35737953558553)) (node (lf 17181671584) (lf 115459861659686) (lf 17181671584) (lf 17181671584)) (lf 3326221)) (node (node (lf 12550643867) (lf 9150368766067990708240) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 12819251250) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408036) (lf 13556842570) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440975)) (node (node (lf 319523) (lf 102265050841116) (lf 319523) (lf 319523)) (node (lf 14832722117) (lf 101164197019656) (lf 14832722117) (lf 14832722117)) (node (lf 138555110105316) (lf 1098993765584617520) (lf 138555110105316) (lf 138555110105316)) (lf 3506559))) (node (node (node (lf 1138699) (lf 1335380) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 909808493555744788) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9335178535360133824700)) (node (node (lf 10134659219) (lf 1117010366271782998) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184553) (lf 8855419053356566134862) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925315) (lf 12348489776) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 86322065875085) (lf 8855401004873196158992) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 14764728412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 14764802140) (lf 16175194343) (lf 16175194343)) (lf 3490135)) (node (node (lf 127005875364007) (lf 927827290783072284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 9002983960264349253640) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1098979471933440056) (lf 2039929) (lf 2039929)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 90117) (lf 1597464) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 8043744272225569259548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 666609717644263436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66527500640313) (lf 9003002001051137835064) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 119859653066816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865689) (lf 1062930883168043028) (lf 66526426865689) (lf 66526426865689)) (lf 1056863)) (node (node (lf 14161207443) (lf 1117024659922944112) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261800) (lf 1080983764853276756) (lf 136352328261800) (lf 136352328261800)) (node (lf 8929278100447367282850) (lf 655408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 103914654638229) (lf 819740897712504856) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 16375513183) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 765703199339659302) (lf 16040911055) (lf 16040911055)) (lf 3277145))) (node (node (node (lf 1335435) (lf 10469269532) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 9150368779262130241576) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033618231379) (lf 828739301008605196) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410180837560) (lf 1062957271447371844) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731940491) (lf 963870386754863158) (lf 9731940491) (lf 9731940491)) (node (lf 11363716799950966112276) (lf 131956025983066) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 990912328639266970) (lf 7748515297854340235284) (lf 990912328639266970) (lf 990912328639266970)) (lf 1153058960071049406)) (node (node (lf 85771907383428) (lf 8043483056850111528976) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 1062924286098661384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 103366441533496) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 516123) (lf 12482723864) (lf 516123) (lf 516123)) (node (lf 12027736550504384708614) (lf 909835982755938374) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17181843694) (lf 828760191729549360) (lf 17181843694) (lf 17181843694)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 981891931620196380) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 1080956277062533160) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 91269397528596) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366109) (lf 134148204068944) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 927847087293972544) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 8855301946572114755638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 1062930883168501780) (lf 139103053766813) (lf 139103053766813)) (lf 2105537)) (node (node (lf 84628054252200188107210760) (lf 9664364560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139101174472861) (lf 909808494965243924) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181262891) (lf 115461874925636) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 2214830097) (lf 113255335444504) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 1062970465587028060) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727597867093) (lf 1098981670956531760) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 1122313) (lf 1134999476013858856) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 6936723450620822208532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304224719037)) (node (node (lf 82209907429036952849072136) (lf 117658683621460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4362543129) (lf 9150666030031676768320) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 134151559610406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 14698373275) (lf 8043645186436697161744) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010417) (lf 13289119814) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175177963) (lf 852048) (lf 16175177963) (lf 16175177963)) (lf 3293521)) (node (node (lf 1466531) (lf 119857237147676) (lf 1466531) (lf 1466531)) (node (lf 15906463885) (lf 115457848393736) (lf 15906463885) (lf 15906463885)) (node (lf 7986667575) (lf 1098999263142838320) (lf 7986667575) (lf 7986667575)) (lf 10939924496)))) (node (node (node (node (lf 155659) (lf 113260637044760) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 102265856147496) (lf 57727649128487) (lf 57727649128487)) (node (lf 130855776895174) (lf 101164465455116) (lf 130855776895174) (lf 130855776895174)) (node (lf 113643749955257345633878072) (lf 990895278289190972) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 13825114190) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 828743700665794580) (lf 16711885015) (lf 16711885015)) (lf 974943)) (node (node (lf 7748434236364146507923) (lf 1135043458626453624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 9150566962934502342742) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 852016) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 103914386137229) (lf 1116978477548142616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 103360468844592) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 909818389160394790) (lf 1974385) (lf 1974385)) (lf 3244381))) (node (node (node (lf 7158066364012550996100) (lf 819744752848519196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 8855256902879259574312) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 990868890009862156) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255135803) (lf 9003002007648207601732) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 1135014320695902262) (lf 10537279629) (lf 10537279629)) (node (lf 30239992635415) (lf 138554572243056) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 9002902902068126203924) (lf 1810525) (lf 1810525)) (lf 8658034801)) (node (node (lf 3691192343) (lf 6715371526736136437776) (lf 3691192343) (lf 3691192343)) (node (lf 4362575931) (lf 76972189679628) (lf 4362575931) (lf 4362575931)) (node (lf 15503777959) (lf 118759604551736) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 1319067) (lf 14362001432) (lf 1319067) (lf 1319067)) (node (lf 15503909063) (lf 945866978798223434) (lf 15503909063) (lf 15503909063)) (node (lf 7718199347) (lf 101160438923312) (lf 7718199347) (lf 7718199347)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 9150548923247225389096) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 101165002326036) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658419804) (lf 1062970465587101788) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7600842263877932630150) (lf 1080969474624847936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 8855301948771138011194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 11140464678) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 1062930883168428052) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726059) (lf 129755526299716) (lf 15906726059) (lf 15906726059)) (lf 3227975)) (node (node (lf 4362346513) (lf 136347495596056) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 81372987424776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104933028083) (lf 1098986069003108400) (lf 139104933028083) (lf 139104933028083)) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 13087719478) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695639569) (lf 131953610063926) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215052822) (lf 6936741465019331723284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104664527037)) (node (node (lf 720655664502898824) (lf 136350381572180) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639513) (lf 1080977167783460942) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 107763548586026) (lf 1876163) (lf 1876163)) (lf 3244315)) (node (node (lf 51129237020685) (lf 8043708236831480463376) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268019740704) (lf 1564752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16980484325) (lf 120960372670546) (lf 16980484325) (lf 16980484325)) (lf 3375445)) (node (node (lf 88859811120682653817520134) (lf 9150404801462079504412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611341) (lf 134149546344456) (lf 15906611341) (lf 15906611341)) (node (lf 16712130743) (lf 8117414167024857743410) (lf 16712130743) (lf 16712130743)) (lf 864780748316999696)))) (node (node (node (node (lf 1204357) (lf 117660831105048) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 117659019165736) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071970524325265550) (lf 9395896332) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303956283609) (lf 9002956967253887303740) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (node (lf 4094058517) (lf 14362001492) (lf 4094058517) (lf 4094058517)) (node (lf 67626206978131) (lf 7231970434992514236436) (lf 67626206978131) (lf 67626206978131)) (lf 2105583)) (node (node (lf 1677893637) (lf 783705503086870544) (lf 1677893637) (lf 1677893637)) (node (lf 103916399648923) (lf 12818907144) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 103366038880306) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 8117288054694580748428) (lf 927833887449874456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565910645915652) (lf 118753631862832) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 70926084153425) (lf 972868785957175334) (lf 70926084153425) (lf 70926084153425)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 7896071247040891846696) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 7453331359479384997900) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 9002956974950468698186) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 107214866645050) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 864786791604420654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 990873288056635412) (lf 68725718556701) (lf 68725718556701)) (lf 17249050865)) (node (node (lf 14429642899) (lf 8855193839290336739344) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 945832893937762316) (lf 8389107771) (lf 8389107771)) (node (lf 13282160193960349040680) (lf 107764756545596) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729)) (node (node (lf 1269911) (lf 16912449560) (lf 1269911) (lf 1269911)) (node (lf 13356277897) (lf 972892974609006674) (lf 13356277897) (lf 13356277897)) (node (lf 16443662515) (lf 1098979471933243440) (lf 16443662515) (lf 16443662515)) (lf 3539313))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 9298239969427482083368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 111060607123476) (lf 51133264076821) (lf 51133264076821)) (lf 114852675792886373586534460)) (node (node (lf 44533509398543) (lf 113262784577614) (lf 44533509398543) (lf 44533509398543)) (node (lf 3825655833) (lf 927847081992372288) (lf 3825655833) (lf 3825655833)) (node (lf 17181671640) (lf 107763280150566) (lf 17181671640) (lf 17181671640)) (lf 3326217)) (node (node (lf 85232590957988797898440714) (lf 783705505637187600) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516155) (lf 12819185706) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 134153707094086) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 12953329809) (lf 756690504942682140) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 93467615510536) (lf 14698504331) (lf 14698504331)) (node (lf 138555110105330) (lf 134148203872304) (lf 138555110105330) (lf 138555110105330)) (lf 3383707))) (node (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (node (lf 11216124835161333678096) (lf 113262180548666) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 972895731106496662) (lf 846758097833033748) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445872513900345131196)) (node (node (lf 87970662154376) (lf 981902377450422358) (lf 87970662154376) (lf 87970662154376)) (node (lf 106115288719529) (lf 8855401038958056620110) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 11409358890) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 1116971880478834704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151800) (lf 14497079384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584210991) (lf 120960775323736) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 100616656707719) (lf 7600923335263932383260) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682572) (lf 828737103596027912) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577781943) (lf 972878680488017976) (lf 16577781943) (lf 16577781943)) (lf 1080953530431176720)))) (node (node (node (node (lf 1204359) (lf 136350381572120) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271052884099088) (lf 9396092940) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153058410315284696) (lf 9002902928456405270596) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1206973497100812292) (lf 837769597188259894) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852236857) (lf 16912449620) (lf 7852236857) (lf 7852236857)) (node (lf 121510733439179) (lf 7969840197942238478356) (lf 121510733439179) (lf 121510733439179)) (lf 2056383)) (node (node (lf 85771907383428) (lf 1116971880478343184) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 891787499385962504) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 118759201898546) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 8117414157133615890572) (lf 1116985074618007576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 945863680263340100) (lf 1630279) (lf 1630279)) (node (lf 140753663541484) (lf 882798992432857130) (lf 140753663541484) (lf 140753663541484)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 107212853379100) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981793255562) (lf 927833887852838952) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076883) (lf 76972793921548) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846250171) (lf 118754235842640) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 1080966176089964602) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 1080959575597416494) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 8117513229723985657876) (lf 16980353243) (lf 16980353243)) (lf 2105593)) (node (node (lf 963870385950048390) (lf 100065222246416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 12819005460) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 129754989428796) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 1564815) (lf 100061195714584) (lf 1564815) (lf 1564815)) (node (lf 13289160840) (lf 990910671653404760) (lf 13289160840) (lf 13289160840)) (node (lf 16846315699) (lf 103359462211632) (lf 16846315699) (lf 16846315699)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 107213658685480) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622121) (lf 11677630510) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 120956211920916) (lf 64327672045637) (lf 64327672045637)) (lf 139105067180253)) (node (node (lf 44533509398541) (lf 981897981551394894) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023607) (lf 1116998268757901376) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181638816) (lf 118758396592166) (lf 17181638816) (lf 17181638816)) (lf 3375377)) (node (node (lf 14698127515) (lf 7084369458605781860368) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 12819300408) (lf 1564859) (lf 1564859)) (node (lf 1639371844329750628) (lf 134153975529546) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490127)) (node (node (lf 352291) (lf 105563585773596) (lf 352291) (lf 352291)) (node (lf 15906463941) (lf 103363220307976) (lf 15906463941) (lf 15906463941)) (node (lf 2023543) (lf 990910671452045360) (lf 2023543) (lf 2023543)) (lf 3539327))) (node (node (node (lf 2885787659) (lf 688195) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 138550948364346) (lf 7717969971) (lf 7717969971)) (node (lf 1777753) (lf 945837291111579668) (lf 1777753) (lf 1777753)) (lf 9445872510601273245884)) (node (node (lf 10403094675) (lf 1135024764781297750) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897448) (lf 9150566958536455831630) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925283) (lf 12616958000) (lf 1925283) (lf 1925283)) (lf 3440927)) (node (node (lf 103914386186389) (lf 9150566924451595370512) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 1564776) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 134155183489116) (lf 16175194319) (lf 16175194319)) (lf 3539287)) (node (node (lf 6715398561535624495238) (lf 7896134290838605381660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 81373255860236) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440393817) (lf 8117513249515194957880) (lf 66528440393817) (lf 66528440393817)) (lf 89620666875928))))) (node (node (node (node (node (lf 286725) (lf 102265520603160) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 9298239962830412316700) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 9002677717688710758412) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950943288) (lf 1062950674377801784) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9597722763) (lf 14631329882) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 131954281152576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248486510676) (lf 1098959680723877908) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1007735)) (node (node (lf 12013756563) (lf 1135039058432458864) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1117024657037197396) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 14093533232) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 121506840682645) (lf 864776894657298456) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 972870984376451114) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 828753594659766310) (lf 16040911023) (lf 16040911023)) (lf 3359067))) (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (node (lf 101166412513416) (lf 7084369471799921393704) (lf 101166412513416) (lf 101166412513416)) (node (lf 63227757764691) (lf 846753699786522636) (lf 63227757764691) (lf 63227757764691)) (node (lf 2056315) (lf 1098986069003206724) (lf 2056315) (lf 2056315))) (node (node (lf 10537246859) (lf 1080963977066709046) (lf 10537246859) (lf 10537246859)) (node (lf 1387172460931514388) (lf 136354072559706) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1126020867820241050) (lf 8117450179329202356244) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8658067577)) (node (node (lf 10470203524) (lf 9297861653864642740240) (lf 10470203524) (lf 10470203524)) (node (lf 9224227824150619963546) (lf 666609717040283660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 107764488110136) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 778267) (lf 12885426200) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 972886377539240006) (lf 14430101703) (lf 14430101703)) (node (lf 17181843692) (lf 846774590507466800) (lf 17181843692) (lf 17181843692)) (lf 3195245))) (node (node (node (lf 882786900221427845) (lf 1080953531236483100) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 91277957943850287122169870) (lf 1116985074618368040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045651) (lf 93468420816916) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329366077) (lf 9003002015344788996178) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 105564055699520) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 1098959680724336660) (lf 2072797) (lf 2072797)) (lf 3162371)) (node (node (lf 84628054252200188107194376) (lf 117657408552976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105565801365660) (lf 972858889748545556) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040960235) (lf 118760409858116) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 4362346525) (lf 963883575726948376) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 129749620686943) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389599349) (lf 945863679390810160) (lf 8389599349) (lf 8389599349)) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 11678277678) (lf 13745036271623) (lf 13745036271623)) (node (lf 62125695688721) (lf 12214501430) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 747678908983590932) (lf 1761367) (lf 1761367)) (lf 141304224653501)) (node (node (lf 79724190736521) (lf 117660831105108) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120705081) (lf 9298239982621621616704) (lf 8120705081) (lf 8120705081)) (node (lf 1892581) (lf 11408900138) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 8043618171440365453450) (lf 8855301925681393827856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96716463925156082222497824) (lf 13288333382) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16980484331) (lf 15838576720) (lf 16980484331) (lf 16980484331)) (lf 3162451)) (node (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 120955406614536) (lf 15906611397) (lf 15906611397)) (node (lf 16712130803) (lf 134148204068912) (lf 16712130803) (lf 16712130803)) (lf 13087408144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 105564391079976) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813011087502) (lf 103363488743436) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905775554777) (lf 103361072988220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 4094107699) (lf 117661569302606) (lf 4094107699) (lf 4094107699)) (node (lf 2040025) (lf 7969822183543728963604) (lf 2040025) (lf 2040025)) (lf 115457138689183988937637950)) (node (node (lf 1220629) (lf 702640708586242064) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 9298140915524447191126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 15838576688) (lf 7852630117) (lf 7852630117)) (lf 3506479)) (node (node (lf 121506572181645) (lf 11274616856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221260487139394) (lf 107758515421232) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129722695761) (lf 6936777503711955402790) (lf 62129722695761) (lf 62129722695761)) (lf 3277149))) (node (node (node (lf 1089541) (lf 878301993364799516) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 9150404808059149271080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 828739302619283468) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 1062957271447568452) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246853) (lf 864793393975787578) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258023) (lf 138555109113976) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 7748542319452104507412) (lf 68725718605909) (lf 68725718605909)) (lf 8658034753)) (node (node (lf 5838675991) (lf 7084306408210998558736) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 882782499154460684) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720617126) (lf 12348883000) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375425)) (node (node (lf 1319063) (lf 14630469656) (lf 1319063) (lf 1319063)) (node (lf 14430036103) (lf 972888576562495562) (lf 14430036103) (lf 14430036103)) (node (lf 16577896691) (lf 972878680487821360) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 9298122875837170237480) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 103364025614356) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658419772)) (node (node (lf 1187857) (lf 1116998271643877440) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9298023806540972556346) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 97867675353126) (lf 778331) (lf 778331)) (lf 3227907)) (node (node (lf 3959644179) (lf 138548129792016) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198940) (lf 1098959680724000788) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943819) (lf 134153572876356) (lf 16040943819) (lf 16040943819)) (lf 3293511)) (node (node (lf 10805813393) (lf 981902372551442456) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 6789068426640514777096) (lf 14698537163) (lf 14698537163)) (node (lf 139104933028069) (lf 1098987168514752560) (lf 139104933028069) (lf 139104933028069)) (lf 3506557))) (node (node (node (lf 9731907719) (lf 12483584058) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748167) (lf 765693307493105684) (lf 119311441748167) (lf 119311441748167)) (lf 139104664395965)) (node (node (lf 79724123619464) (lf 136352529055828) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953443865) (lf 1117005965339295822) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 11409162282) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 51131384569877) (lf 8855364976076177129488) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557171361) (lf 778320) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135039063399416036) (lf 14093713490) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391829)) (node (node (lf 100617059377319) (lf 7084387479601361141788) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137682628) (lf 828737101985349640) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880279) (lf 7748515317645549535288) (lf 16577880279) (lf 16577880279)) (lf 89619862028304)))) (node (node (node (node (lf 1335429) (lf 119857706909720) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 119858042454056) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434513) (lf 115458116829196) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303956283577) (lf 9002983988851651575868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624500363) (lf 16913031292) (lf 13624500363) (lf 13624500363)) (node (lf 7852236851) (lf 14630469716) (lf 7852236851) (lf 7852236851)) (node (lf 104576584825608357357961290) (lf 7305757411287486660628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105535)) (node (node (lf 46730922074117) (lf 864770297587499024) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001394393267) (lf 9127583752) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 107764085456946) (lf 15906676933) (lf 15906676933)) (lf 3391797)) (node (node (lf 8117414157133615939732) (lf 92364614205464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910645915652) (lf 129749620613168) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454063665) (lf 1062940778773151782) (lf 62129454063665) (lf 62129454063665)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 927831143905607708) (lf 4630618117) (lf 4630618117)) (node (lf 129204361715851) (lf 8855301938875533361192) (lf 129204361715851) (lf 129204361715851)) (node (lf 981902380672499858) (lf 846753701128798220) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 9003002010946742485066) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 963872585778118714) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 7896071250339426730030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716436) (lf 81370840432660) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2105597)) (node (node (lf 12282159239) (lf 9150341744470226436112) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 972854491702034444) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004648) (lf 111063291478076) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497)) (node (node (lf 1269903) (lf 864786790262095896) (lf 1269903) (lf 1269903)) (node (lf 14564253833) (lf 990907373118521426) (lf 14564253833) (lf 14564253833)) (node (lf 16577880275) (lf 882808885621522480) (lf 16577880275) (lf 16577880275)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 783718705078321192) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 9298275998224501112872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 9932767252) (lf 64327403610181) (lf 64327403610181)) (lf 139105067245805)) (node (node (lf 26939175837705) (lf 963883580894396494) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 7896134310629814681664) (lf 8120639543) (lf 8120639543)) (node (lf 14765719712) (lf 111061815083046) (lf 14765719712) (lf 14765719712)) (lf 3178765)) (node (node (lf 10537361555) (lf 7895990169053459496976) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 1564720) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 13556645962) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 1319057) (lf 95667980976156) (lf 1319057) (lf 1319057)) (node (lf 129207314768011) (lf 9127198728) (lf 129207314768011) (lf 129207314768011)) (node (lf 136355885498596) (lf 972892974139195440) (lf 136355885498596) (lf 136355885498596)) (lf 3408255))) (node (node (node (lf 11342585993) (lf 13825761358) (lf 11342585993) (lf 11342585993)) (node (lf 11216124835161333628944) (lf 12482936890) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1108004270019068054) (lf 882786895388868628) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445872513900345000124)) (node (node (lf 1812111379) (lf 981902379597906006) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 9150548944137946316878) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892515) (lf 129753781469226) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 1134986279256752144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445602264933595545760) (lf 14496292952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 14496366680) (lf 7449731119) (lf 7449731119)) (lf 3408215)) (node (node (lf 127005875314855) (lf 8855301932278463594524) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970471896088716) (lf 8117414143935113560072) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577650871) (lf 101162049732664) (lf 16577650871) (lf 16577650871)) (lf 1116982327450206224)))) (node (node (node (node (lf 1335431) (lf 138549404860440) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 7084333443002902364200) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513271052884099088) (lf 129751768203276) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153058410315284664) (lf 8117477227315245695044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206980094371930122) (lf 927841589735833654) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7852204053) (lf 131955757547606) (lf 7852204053) (lf 7852204053)) (node (lf 138003542139091) (lf 9002857866071852417044) (lf 138003542139091) (lf 138003542139091)) (lf 2023663)) (node (node (lf 85771907383428) (lf 85771570872336) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 909801897895477256) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 11946229810) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 270359) (lf 1134999473395925016) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 972885278027612228) (lf 47834057990151) (lf 47834057990151)) (node (lf 140753663541484) (lf 93465468338218) (lf 140753663541484) (lf 140753663541484)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 963859940924637212) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 7896134297435675148328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972369477) (lf 1098955282677628940) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846119099) (lf 1062968266563715152) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745239183) (lf 1116994973108994106) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 8855401021365870575662) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 9002956945263654748180) (lf 14832853149) (lf 14832853149)) (lf 17249018049)) (node (node (lf 84626873552489231146975240) (lf 102264245534736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 828743699524943892) (lf 8389107741) (lf 8389107741)) (node (lf 7449976939) (lf 134153036005436) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 855771900466610318) (lf 1116992771199516696) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14497136776) (lf 118754235899992) (lf 14497136776) (lf 14497136776)) (node (lf 16309182643) (lf 990895278289027120) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 963877533915988008) (lf 13355901063) (lf 13355901063)) (node (lf 26941189333009) (lf 131953073193006) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 9932963860) (lf 51132995510293) (lf 51132995510293)) (lf 139105067180221)) (node (node (lf 44533509398537) (lf 1117005968225271886) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772715033) (lf 8043744292016778559552) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 120957419880486) (lf 843877) (lf 843877)) (lf 3440913)) (node (node (lf 12550627475) (lf 8855256889685120040976) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 12819333180) (lf 1564855) (lf 1564855)) (node (lf 1639378441600868458) (lf 14093533264) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178833)) (node (node (lf 417827) (lf 113260167282716) (lf 417827) (lf 417827)) (node (lf 13624713357) (lf 108860778528776) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 118754235842608) (lf 8121147479) (lf 8121147479)) (lf 89619861536784))) (node (node (node (lf 5033271307) (lf 1597524) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 113262583201856) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882133) (lf 972858889278455828) (lf 66526426882133) (lf 66526426882133)) (lf 1056891)) (node (node (lf 12013707411) (lf 1135024766928781398) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 9298140911126400680014) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990851) (lf 13153894448) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 103914386186381) (lf 9298140877041540218896) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 852063) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 15838576744) (lf 16175194287) (lf 16175194287)) (lf 3178841)) (node (node (lf 8486322024707362447522) (lf 8043708243428550230044) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028331806795) (lf 666609713886167052) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306077785) (lf 9002956965054864048184) (lf 66528306077785) (lf 66528306077785)) (lf 107212852920344))))) (node (node (node (node (node (lf 548869) (lf 107214866432024) (lf 548869) (lf 548869)) (node (lf 31339370061863) (lf 95668786282536) (lf 31339370061863) (lf 31339370061863)) (node (lf 113813078204559) (lf 91268860657676) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 7969876248729490063420) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403029131) (lf 16107044899) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 136352327729216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777879) (lf 6936804515414115024916) (lf 1777879) (lf 1777879)) (lf 1007711)) (node (node (lf 14161240211) (lf 1135039060579942512) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1135039055815114836) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 14496235568) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 103914654638221) (lf 927827290380009496) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 990885382885965866) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 846767993437683750) (lf 16040714415) (lf 16040714415)) (lf 3391835))) (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (node (lf 12349415560) (lf 7600878305864728363048) (lf 12349415560) (lf 12349415560)) (node (lf 102158438020456222141603906) (lf 882782497342357516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 8117513256112264724548) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720901) (lf 1116992774085738550) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 9002893894868871446548) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8658067569)) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 12818939916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 12348686392) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 778263) (lf 13825064984) (lf 778263) (lf 778263)) (node (lf 15503843527) (lf 990900776048754758) (lf 15503843527) (lf 15503843527)) (node (lf 7852679251) (lf 846777889042399280) (lf 7852679251) (lf 7852679251)) (lf 3244397))) (node (node (node (lf 1105927) (lf 1080971123422527516) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1134999473396285480) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995624981) (lf 9932505108) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329235005) (lf 1062964968028962898) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706439) (lf 963875884313002048) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 8855401025763917086774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810589) (lf 9003074038853966594068) (lf 1810589) (lf 1810589)) (lf 3187075)) (node (node (lf 1269787) (lf 119856431841296) (lf 1269787) (lf 1269787)) (node (lf 138551351550138) (lf 990873288258060308) (lf 138551351550138) (lf 138551351550138)) (node (lf 16846266603) (lf 120959433146436) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 2214797329) (lf 981897974504865816) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 76974940848136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121131093) (lf 972885277557686320) (lf 8121131093) (lf 8121131093)) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 13087653934) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737416572945) (lf 117659958689846) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106587207) (lf 9002758786880050085908) (lf 48934106587207) (lf 48934106587207)) (lf 141304224522429)) (node (node (lf 88520417976457) (lf 119859854393428) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825541145) (lf 963883575726997582) (lf 3825541145) (lf 3825541145)) (node (lf 1925349) (lf 97867943788586) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 1286173) (lf 9150449830861283524624) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 13557555274) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175177957) (lf 16375513168) (lf 16175177957) (lf 16175177957)) (lf 3227987)) (node (node (lf 30239724216359) (lf 136349911810076) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832672909) (lf 9127657480) (lf 14832672909) (lf 14832672909)) (node (lf 16712130791) (lf 1099008059235991600) (lf 16712130791) (lf 16712130791)) (lf 819744752043212816)))) (node (node (node (node (lf 1106053) (lf 13086916632) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 113260972589096) (lf 57728185999399) (lf 57728185999399)) (node (lf 130855776895118) (lf 107761535320076) (lf 130855776895118) (lf 130855776895118)) (node (lf 136905775554745) (lf 1062952873400860732) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (node (lf 3825623061) (lf 131955220676686) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 8117396136133673811988) (lf 1794139) (lf 1794139)) (lf 2105595)) (node (node (lf 1946361877) (lf 756683904919994384) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 9150666042126304673878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 16375513136) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 121508719730837) (lf 783718697226534936) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459212463387459588) (lf 108858027065392) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129722695729) (lf 882796793409601574) (lf 62129722695729) (lf 62129722695729)) (lf 3318163))) (node (node (node (lf 872488965) (lf 837759151358033948) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 7600923341861002149928) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 8117396131735627300876) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 9002956972751445442630) (lf 16980599019) (lf 16980599019))) (node (node (lf 702640716170477700) (lf 927848738104918074) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633159703) (lf 7084369475098456277038) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294557) (lf 9002920916466635718676) (lf 51133398294557) (lf 51133398294557)) (lf 8657969217)) (node (node (lf 5838921751) (lf 7600815242275805528080) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 891789698409218060) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 129754720993336) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 1319055) (lf 16107044888) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 990902975072010314) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 101162049536048) (lf 16846332147) (lf 16846332147)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 9298140890235679752232) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 107762072190996) (lf 51133264076869) (lf 51133264076869)) (lf 114852675792889672658288700)) (node (node (lf 26939175854093) (lf 1135012670153392192) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543159) (lf 8043744288718243676218) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 101166210285606) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 3959644171) (lf 6715398548333900709904) (lf 3959644171) (lf 3959644171)) (node (lf 138551351550108) (lf 1098959680724262932) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040943787) (lf 13288210502) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 12953329821) (lf 1080981565829988376) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 9002677715489687502856) (lf 13893197963) (lf 13893197963)) (node (lf 1135043461982863588) (lf 1098989367538040880) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539325))) (node (node (node (lf 11342520455) (lf 13087752250) (lf 11342520455) (lf 11342520455)) (node (lf 11216124835161333678120) (lf 138550679928886) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 9002776801278559600660) (lf 118211661586583) (lf 118211661586583)) (lf 139104127525053)) (node (node (lf 87970662170764) (lf 138549404860500) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023577) (lf 1135020364117213262) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 118758665027626) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 51131384569869) (lf 981863889644453904) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197728441) (lf 14094426194) (lf 141300197728441) (lf 141300197728441)) (node (lf 1957999) (lf 129756465823826) (lf 1957999) (lf 1957999)) (lf 3424597)) (node (node (lf 96218610196615) (lf 8855274910680699322396) (lf 96218610196615) (lf 96218610196615)) (node (lf 120959836651660) (lf 846751500763267080) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880247) (lf 8117450199120411656248) (lf 16577880247) (lf 16577880247)) (lf 963859940119330832)))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 131952670539816) (lf 57727649128457) (lf 57727649128457)) (node (lf 184725470322766) (lf 118756651761676) (lf 184725470322766) (lf 184725470322766)) (node (lf 136905641107641) (lf 1062952873401057340) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7453250302387237781643) (lf 107214061338670) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852154901) (lf 16107044948) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357961242) (lf 7453331363877431509012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439)) (node (node (lf 5704458261) (lf 79170474541072) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 74773166424072) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547845) (lf 108863597101106) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 963862685005709336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1876165) (lf 891820484734795844) (lf 1876165) (lf 1876165)) (node (lf 111225898279995991998988336) (lf 846770192460939306) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 927848736091652124) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 9150449844055423057960) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089988771729391762) (lf 8117414146134136815628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 972892974139195472) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 981886984287633466) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 8855301942174068244526) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788973043740) (lf 1062930883168305172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249050817)) (node (node (lf 14429642887) (lf 9297915697060171284496) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 990868890211549196) (lf 4362575901) (lf 4362575901)) (node (lf 13282196226605860044840) (lf 12617121852) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522881)) (node (node (lf 1237135) (lf 1080959575597105176) (lf 1237135) (lf 1237135)) (node (lf 14564237449) (lf 1062964968028889170) (lf 14564237449) (lf 14564237449)) (node (lf 16577880243) (lf 891816085010481200) (lf 16577880243) (lf 16577880243)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 115458653700116) (lf 48933972254741) (lf 48933972254741)) (lf 139105067245789)) (node (node (lf 44531361882121) (lf 963883583041880142) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558569) (lf 8043708263219759530048) (lf 35737953558569) (lf 35737953558569)) (node (lf 140752254075040) (lf 11140726822) (lf 140752254075040) (lf 140752254075040)) (lf 3293453)) (node (node (lf 10537361547) (lf 8855220860888101011472) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 778288) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 118760812511306) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 1581217) (lf 100066027552796) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 97865662087176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554908754148) (lf 990907372917112880) (lf 138554908754148) (lf 138554908754148)) (lf 3441023))) (node (node (node (lf 756683911430455428) (lf 688163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 891794094777827348) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9445872513899808129212)) (node (node (lf 5570453523) (lf 1080981569252753494) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297257) (lf 9298122896727891165262) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 11945787440) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 85837127663781805736230924) (lf 8043744265628499492880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 14765514844) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194347) (lf 129756868477016) (lf 16175194347) (lf 16175194347)) (lf 3424599)) (node (node (lf 100617059360903) (lf 9298023790048298139676) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137633420) (lf 1098953083654373384) (lf 129757137633420) (lf 129757137633420)) (node (lf 9150697582724241866934) (lf 1062950674377605176) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1134996725959720976)))) (node (node (node (node (lf 1597575) (lf 138551552344088) (lf 1597575) (lf 1597575)) (node (lf 12349415590) (lf 7895990182247599030312) (lf 12349415590) (lf 12349415590)) (node (lf 184725470322704) (lf 134149814779916) (lf 184725470322704) (lf 184725470322704)) (node (lf 1121531563521802424) (lf 9002920942854914785348) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1206980094371930116) (lf 927848737836482614) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852236821) (lf 136353804124246) (lf 7852236821) (lf 7852236821)) (node (lf 138003542139083) (lf 7305793440084505690132) (lf 138003542139083) (lf 138003542139083)) (lf 2023615)) (node (node (lf 10470203538) (lf 7084252365015470014480) (lf 10470203538) (lf 10470203538)) (node (lf 7010609527555859234970) (lf 972852292678778888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 129754318340146) (lf 7047274535) (lf 7047274535)) (lf 3473719)) (node (node (lf 778273) (lf 11677319192) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 990899676537126980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175186156) (lf 972870984980430890) (lf 16175186156) (lf 16175186156)) (lf 3228009))) (node (node (node (lf 10000375941) (lf 963877533110681628) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 9150512894450206359592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610195) (lf 972854492306014220) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298289549712696230074) (lf 1098997064119550032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892722831) (lf 1135009371618508858) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 9150666020136072118318) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 9002983966861419020308) (lf 16980353243) (lf 16980353243)) (lf 2105585)) (node (node (lf 84628054252200188107210772) (lf 105562780467216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115557187741) (lf 828743701672427540) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742795) (lf 111063828348996) (lf 7315742795) (lf 7315742795)) (lf 3227973)) (node (node (lf 1318945) (lf 1080969471201902616) (lf 1318945) (lf 1318945)) (node (lf 14497120392) (lf 1062968266563772504) (lf 14497120392) (lf 14497120392)) (node (lf 9224480056519836713138) (lf 103361072824368) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 1080956280485314600) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 136351119769646) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045589) (lf 129752305074196) (lf 64327672045589) (lf 64327672045589)) (lf 139105067049149)) (node (node (lf 44533509529617) (lf 1135020366734786638) (lf 44533509529617) (lf 44533509529617)) (node (lf 66524279136281) (lf 8855401031261475225664) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 11140923430) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 14698111123) (lf 864770298930003984) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 13154902084) (lf 1564847) (lf 1564847)) (node (lf 1639378441399517284) (lf 14496235600) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211601)) (node (node (lf 1368227) (lf 10469670940) (lf 1368227) (lf 1368227)) (node (lf 15906611403) (lf 111059801817096) (lf 15906611403) (lf 15906611403)) (node (lf 8121147447) (lf 1098997064119550000) (lf 8121147447) (lf 8121147447)) (lf 734172510832263184))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (node (lf 133603213631667) (lf 12885590080) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603545) (lf 990873288056373268) (lf 48934106603545) (lf 48934106603545)) (lf 1056887)) (node (node (lf 14161191059) (lf 1080983768276009050) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 981902372551442516) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990819) (lf 13288128560) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 121508719730843) (lf 9150666003643397701648) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 15839256684) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 16375513192) (lf 16040943823) (lf 16040943823)) (lf 3211609)) (node (node (lf 8486285992611741450374) (lf 9150512887853136592924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 6789068428839538032652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 972878681561825336) (lf 66528306077753) (lf 66528306077753)) (lf 92369915805720))))))
set_option maxRecDepth 524288 in
private def p26058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32364c6c900191b16362800c861f0d4c1874497899a125a234c4cf08d111ae267846a88071344201440189a210021e2c37f07890f261bf83c887870dfc1e14429870210a2727c4571c9d3c9e1ad8f329e1f0d64787437983ae0de278cc1df1e313c860f08f269e270d6c7894ef387123c82766c52b1d993b962a18ef29d6f074c7724e8586f63a12753c3531d6d39ee1be8ea69cc70d7c73d44c38986398a12ac35f04a908de0f082368477078411d423983c208e21ebc38707ad17660f185d8858b0d7416242c986ba0b22165c35d059510ce1c48432864f0d6c193432186b60c8218fc35b063d08060ef820083fb077c0fe420383be080a11ec1e104790a0e0f18282850f078c1434435871210d20fdc1df03f50b0e1ae82c2858f0d7416349bd86b626f2145c1e305150a160f182848513078c144423f83c208fa1d7c385075d10e61c4843886e70d641b9437586b20dd21b8c35906e13c961c28f3a9e13078478445018a023c92771c1cf1dc53ab60f18eac9d130d747444f478afa168a7a2c0f100ae07fa372c7bd0dc9095e0fd82010a4a095a7a1c253018a02f403b46f98df206a23bcc7910ef11c763de871c9e83015c0de4f3f839e0dda79ec6a304a206f279dc05f0a560eba79cc0c5018200aa1c9c37b072530ae63f8dbd02d230aa21bc389086d3cde1af80bd1cf53cd62268e268deb1ce437a415182a218ac21184969e6718cc190423384660c82788cf111a86313c2238d469e6315e42bb85028f771ef43dd4f2f998238ac2258e449e5b1a4434b8670886f16f421b4f2b8be20eac23b4e13993a384c2258e089e53372c642844b1bb110de08484369d671acc7598f170a053c9e1c385550a053c96279801f04010c8e1ad83229e47014c03b4f2181fe10e278fc017003e01da78ecf171e313c6e00d807688773c6c221843b1a893c6e6b4844f1a853c6602982009e2f14a429286a29573099455c4f15871203fc21b4f138c660c8a788cf1118ae110c62d4f1188ba112c6b54eb38d663aca787c6b706e9373e1c484368da31e843c786d09b9b37346e783fb1ba5386e70d8e1f07f63892786c0b3048d0c961ad83249e1705640cb4f098aaa025411e4f078d4a1714327425986be0962782c359039e0dc2781c50b0a6908ae0ed807b04553c06494892d04c624ca77fc2551dfb16142c08502871f0dec1c74efb8d7e136a1bcc6c306f12f265e48bed01ae308a5e4c0db01ba2f2277cc6970d1e188277bc6a70c9d3bd61ad85af0b660c9a779c1db010608ba1cac50f07291d0e3c787429de319b42e94a2d8a5628b2777c11902e53bb61ac86c303ae0dd2775c6c309b13ba636181d706ed3b9e2b9835704ca02cc1224ee5817a03ba771c3431dc31adc1bb4edf8d520d9a76ec1d306ed3b6e1bd850f07213b6676486b10d453b5e0ea8ec49dab1b0c76940f3810608b2076c0f3035e03b24a8c25f04d22542769c1d709b50ace1aa82b29da300c41c84ecf870a016406483ae9d9b0adc5164ecb8e5a1c263e987088ddf1f2c3774ec98c5e18b42814ec783a63b1605e80f09d8715342c441ff83be07fa516c1df14593b061ac86bd05ea0de275fc35906f13af60e980f28933052c24c4e6b819239aa75dc38504b2103c02f83ae9d73074c0784eb78c5605441874eb586b618ec759c5770d453ac61ad863d0d453abe0eb83789d5b16f408482869d5702f40e980e89d5316b4281819b8bce17520ccc1990356066a74ec4e31d3a157a753c521009a0e8a752c57d0b413a8e07e803f0316046a311c6330d45187e31186910c3d3a863b987d30dc13a7e363873a9d3b1e8c3e187929d37163c2ad4e998b1a14fc2ad4e978a82156a74ace8d031639d407280ae9d270144027800f1d1a3a4618b81bc9d1f1cfc3d3c7b50f4d3a360c380e7015d3a2e0be81bc9d1317d409c82c68e9f1d3c3e1873a9d0f063408e4e858a2200dc23083949d0717d409c84749d0304b42ee81430c1239fe37387910f7d39f62bd85a09cf715f412c41258c62129208fc1250026047a2b0c089015d15762b084df0ab9169673a811a8b3f167c34985a49ceb03ec07c81bc8e0339d43804e6b8b0e103a33dc35f04ad19e633c868f0cf51d363c7874c8e0f39ac38347478f861d3a363c6c70e8d39e600280010a3e07a273bc7471ceb1f0c3cd4e738f861c1a738c7490ea11da600280030a8208b2367c6cf0ed139be00380010f3b14741d046cb8d961e723a4c6cb0e9139b63a987b50ecd39ae3e187a28e071f14381425386be094a734c7c30e01399e07f8122826f04cc09b802a9ccb04d4098802a86ef0d641bb4e638c622b160ad84a4945b017c1004a25879a103a4dec33f039e0dda1b4c35106d1176607e82868ba7176427485d285a30b4417282cf05c228b2168c9bd158a0b4451b49bd85aa0ba451249b9937a398c17582d51371398e4de8ac505a627024dec2e5059e0b8c4de4e058b2a16447024e61835a06cc0cb4e59835e06d40cb4dfd88b6110c6fe4e57856e0bf272ace551cb2395a72fcd271a6e0a3468c4e599cb234f272ace5505360a346904e5d99f20a6c6874e5b8d2a1a3c0ac83229cb30a446894e579a46395669882951a21385e70b85910b1a36fa70bcdc10b2a385a729c05700b606f24acc26304da2562728c03f0245393e21e844f197539361bd8457071d) (q (ReplayFast.packedGroup 6 0x3d2e7a5836aa083075c775503f8be60b2a81ec1d109ad40ee0ea84daa073178c09781eaa06f074c817c2f9205d40d612c8f8f0d2626f2819c33514ed40c609685dd08d11c9e38e8726a05f1af475f502d97b234b410b8cf8a05729ac814c2df0256177c0f55027827211e2812c5dd0c0d408e095812d14cd041e083810303793bde31384ad1ded40860e483390d520b8c1b3501f86ba0bcc3c4501d86b605640de501b815603b280cc5870192104280bc3b304413f7e0978fdea02b02941e783eea027060c73a5011811240327e9cfd30721403e03a80f0a01b152c11d500b8476023404480eea01316cc2ea500783963b9c35787090e5a0daa802c14b095e3bba068c039015d033e0a48353038603440b880cf01aa1bac372813c81a31bc437686e50d9a034409e50038a261742024c04903b13fa62c38fe8a003094c0db82ca9fff154c11e4ffd821e07040b94f778dce1c82757cf7702ed25ee4bd8eaf150d3fee13c8ea69d5f1b0c7574ff981fa0a0a7fbc13908ed3fd61358a1889470e241c384a29fe709e46d24fe9819209627efc5e305652b867358f091dbd25ee4f3864115c225fc2e989730966172408c8fdf1fe625ea7efcfe90382246a570c64103862aa47ef85d315b612cc2e481191fd22b847f9c4b9023e3fba7f4c14b0c4e3fa27f8c3d302c2129a7f5c3cd1fd53fbe2e4811919813fae3478693094e06d42074fdf9fd63ba436184d91de23f7a7f6c6910d263f6a7f5c4150d8613647f58fed15213fae32085d31fd62a627f6c6410ba6099406d8a5f153239ac2e48119023e0f846024feb8b92046408f8c849fd305cc3e78ef69fcf099452f4fdf9fbe2a627f2c03f0ac13f8e3e7864e9fc300fc0574fdf8b92046408f8cb89fbb06d42534fd983da0954129869d1fb13f6e0f682591fb306dc1644edf81923b7a7ebc07d006a0e4404d86d90e893f563a283909fa714d47e8c6cb0e793f3e1f5859e9f9b07447d24fcb874a104270ac03b1d2a00aa703ce15193611847034fc980763f1e74a80769f8b0f341f74fc3836a03c20bac6ef02e93f0627384f70ba93efe73282fe9f7b0fac26c4495884612527ddc6f30e693ee603183ba9dbb1b0476e4fb782aa055c0154fb582ba06f2770c1d31dc13ece28b85d49f631ad431986768bdb17b435145b78b6e1a8a7d7c1cf0d820dda7d6c57504893eae31d83249f5318c425d86769f4f0cec35483689f4b1afc26c4fa38a9608e27d0c6bf1eb53e7e36085a29f3b1eb43974f9b8d86074426c81911d6d3e660558f709ecf1ad47b34f97898e07447754f958d961e927c9c3c107fd3e4635a84c51e753e3e12982590b0208f27c6c5690b3d3d8626286b51ec13e2e1b38f899e3a050a7c3ce6505913e1631e84a89f0701d47634f81822204fa7bfc12f08d53cf62b88f3c9efb0da47a580e09ef318dc7bc4f7b817603c27bcc15d05020c9a7bbc6f10dca04fa7bac6ef0df13dce1eb83f08f9f1bd43e74f7180ea03b27b7c0bf01e13db602981fe9ed703bc1f1840e9ed304b40a14f6783a2132426c4f65898a13627b1c1b501d53d860eb84d89ebf02fc7aec0ab01dd3d6e0e88eae9eb30f347abc1630c7a129a7aac11102e53d4e1d284110d3a11da7a8c1c51e9f1abc1b44f4d817e03ba7a5c6df0e693d2605e867a9e7b02d41ff45998f5e16623d9c7370f653cee0ea84d89e67052c0a281730dde1b8a78ec6e70e693c360a586271dff108c24b4edf8b0e19ea123c575048d3b4636787409d77189c24b4eb38422342a1bcc35906f13abe26384d89d2b013c02881bc9d2706a43cb4e8d8af61042740c01900ed39361d284768933189c24c495199fa144468747db889231d23ecc57d04a91f5e08485bd05111f563d686528fa7077c75947d186be3aea3e5c35f1e791f2600c8e928f8b00fc74a425783be095a3e1c35f1dfd1ef60ef8f1c8f6b12047404151899a0542119c35f04651ec61ab8f0c8f3b09ac4a8479186a23b7a1cac37b07291e3e1bd8ed081e7150c0794499899a12623c4c6bf1d5d0df61be879c879700e4746436b86a20daa122c357048908be0ed822e845b076c11643a386fe0f2a1cfc37d073d0ad61be83a283d70d5415a41d983b207aa0f4c1d903d1091e1ab8246878f0dfc1e342b186aa0ac2186c353061909261ab824886cf0d441b3436586a20d921c8c37b07211ce601b8e4c871b0dec1c643a186fa0e82213c381084d0ffe26883fe892b133424a46f78e721bda39bc7390e6d1ba639c86e883531e440d446f38f221bca3adc7910eb51cae3c887888dbf1e4436f46e78f221b9a388c72b0e211b6639586d88da71cac36947638f1e1d8a36bc78f0dad1ebe3d887ae8e171ec4385476f8f7a1dba38bc7bd0e2d1dde3de87768f5b1f2c3e447878f961e1a3b6c7cb0ed91c963e587248e2b1f2c38a47938fa61e4a366c7d30d991e163e987848ee71f4c3b947578fa61d5a391c7d30e451c663e987188f1b1eb43c647838f5a1e0a0a9c7b502a51e2e3da878a8ec31ed43b047538f6a1d4a3bfc7c50efd1d7e3e2875e8df71f0c37d46c58f861b123b2c7c30ec91a363ed868c8f331f5434647978fb21a323cac7d70d191e4e3e8868c89c71e6427146ff8f2e138a37ec79509c51bee3c984e283531bf40d446f78dfe06a2375c6fb03511b3637b81a882a71bac0a9400d8d9a) (ReplayFast.packedGroup 6 0x4222851c13f21373c741b3508d8b8e2c1a841c021024541de0108011024141ce07e811a87430fec1d0507188462a8a7fccff90e7941be01d8f1b024141a62a5823ca0cf1b840a1503da11640c27eac6d91fa9409e2a5856c9ff31b2c2984fd181fa0a221d0c04d0a420e827d6c18f023d3e5604a855507ad3d8e00c80ae8b3309b42cc4f039f3a1932780c31106893bce02181209d1f03f40904e8786ee0bf2737c0b71f591dfe3bf873c8b331abc2b881cb082a0dac2cc87329cdb3e743274b91a0de1e825c0c0ff0869132635a84c920790ad629f850f05692dfe0ef821e96ef1ae431046238d66188a5b7cfd10a652dae0d58f6296cf01340f447258e4a0c3a5b1cbd7052e2f2a5afc48d1df52d762fe8484806314740184b5b856e0802381c51d0a691b2638186c896b317d48134b53875e01541df4b51840a0bea59dc49b1de52c9e3568b1386ce0e543034a958c2e3bc207bc0f70b5610a23cbd0830f2d1bf628985d68def144c834455f8c2e174a212c6ad0c0e0f1e1b583958e6e1f021bec37d16b20e541e38b3b05262d721e3c37d16be2c9c212839516ba2d6c5ac835d06b20a545c0907116e60f1c2af827906562b022afcb5f16ba0a545c0907116e60f1c2af46d39e061e843a1838c8abf0d6c53a43c7807e10f422786d2872b0df45ac8b5f084a2d6c1ca8b6f01ee16ac59386f706b60d648338347068a2d4c0c581911676157c1e38b7e8abf00dc37b869b0d2a155c287867107261d0c2af44c38316047a1cacb2709862c9c37b83950abe0a5c5c0455f8f520d6c1ac9067068e2d4c320866b16fe143c2a0855e872b00dc1ad83590e860a5c5c083470cd60e545bf46f78dfa2dbc1ad83590dee2ddc0c883490cda2e042308b3b12db03fc72846fd887a11245b9907117011bde22e84c3967600fc26146d396de2ddc07f8e868a37139c84b44c38316399a212cb59164e109459d835b06b20a348398b5c884b0a3c5ac437d86fa2c9a1e3c3eb07c62ddc5b380830a8612442148e6d07910df683b835b06ba0d647fc82850b660df41a38b6f16be2cec225869b06b61a541ac83450322130c5bb867107c62d9c2488a9486fb2e0459d829f16b90ad61c98e8f0ab500c60258030847f163429940478dee1dec818403187f60e82003c3e9077500065bd823f0002150429f908c80032d44000823f20ae42045b1820512da2daa000c001008e2c4c0178b268003001c023800116a242045bd8b6300622d7c84d907d16a5001e11f804700062d44840835d06be415c029820504062dec5b1851b000e2d7c1ee8b6b16ce14fc1fd8b91078e1d4c3cf400796a2415c5aa823f16f6163c283835d06be014c101851b09e242045b18205008e001c0008005006e2cec299879b0f421b2c3638743056a0e342328f1516de109422186fd16ee14fc1f08b66847f011c5a8908116f62d8c5bf851d047e3c041f180310a162d9c5b5905707f608145aa8e6f0b2a1b1c3cd8532847f011c5bf8b5121022d8c5bd86a103761a540d88b27006a08fc5af40478da60df40238f0196be0fa45bf404786fa011c10286d316a242045bd8b6316be0f745b58b670a7e25b25c8c5070a66163c2c68b908daf1474299437d86fa1a8434a835f06b22dec5938b7f0a0e3c045a985410b3a2d542c78a5d150a156c13086d70f513c0683e8b5092db141c28e858d0a663e542ad46d78dae423a1bec6d316a2420435081bb0d2a06c45bd8b6316be2c9c11fc3db08222dac5b383fb16aa168c077859501b625b2023c6d316a242041ad835d06be07ec0fe8047003213bc11f8b7b16c62d4c5af909b164e01ec78083db16d62d9c1fd854306f93c061ad835f16a20d740fe84ef03f6006411f86d316a6011c5bd908116c62d7c82b909b16262dec35081bb0d2a06c485380e90b3a3c045aa509b87ba0fa45b58b6716fe14fc1fd808306fb0df4738ce71078d3c061af8359042e3c02369c38b16a21b4c8518b7b07221cf4365909a936b099413689b48da70e2c5a8908121462dec5b18b551626012c10b878f0e8a1b4c03580dd16d542ae2d88dcea11b2d4c8468b66806300c458950a98b62140a853cb5501aa2c9a852c2df05de298a83ec35b06ba0d7c11c907d046d428e5bd850b16bd428650382611419427e0969025213b39fc09f4ab384da0994559509ba1022d8c28e9057040a2d54299859516d5426624d8432a12f13dc2e85095801e006c09050938cd6175a848c285050613c400d8202a11f01ec04d508d86b60d7c2aa8095047d422e3bc8796a113150437d50878a860f1a842c35d06b20bea841c4d1016e06a2840c35d06be41fe295805f040541f62778019040541ee28e839ea0f316c42e7507786b60d7408485bd0515419e1ad835f20cd41d654382d914d93e8e1ad835f1f4541ce0c583449d37141c74d507186ba0d6430b82fca0df1d0c1c8506d831a3942835c6690ba541a62d886690bad419e0448236a0cb147402582b4a0c71474781506188da3c5282fc03b20bb03fc090505b876e188282cc5b11de5415e1ae835f20ab014c0fd5031890240c2829c3390f2141461a986290f25413e38c872c9efb1abc0e5826d1ef941360f081df04a916de2dd85b6a0971afc79d504983aa3bea047c08f010a0fc2823c0ab039a065a822c1630c7a1292821c0b9017600aa7b2c6b51ec9))) (q (q (ReplayFast.packedGroup 6 0x7948148721222a29ac095835509d213943508949038e053c52e82030166003c00c805b00ae06f40a3817d03522ca406a8b14829f29ac1aa86990482161c128824d04de2a3c89a870f09a202d473981a9028e0c9c53b8279029e347c3e48ce684f70db413d8bd3135d2f5e0078f6297a7285c27384e517a6162452e825d1ede25225e9cec50b0e285c554894900d22f9c1058bd117a6145c1dd83bf090e3c925e9d11d17d509ee50b836d09ca0bd453589af04f629740fe81e719be085c5e8427b9d8a29ac2fc8a17111613a4282894900d22fa45f3820b17a243b4516825117a62f7489a851d17ae14c413d90890f353b2e11f8a7b22b208848ab81e5150a0b3419484e709ca1a642b782fd1cae07b42c48a5d1d96252405f80ed01e242b40d581cd064e0d128abc329150a0b344d7915722b717042e68aab152e408408b87310e2e0a928acc30322ae145c30b83bea2af0e5c28c51559ace0a4468c515385d60b944d2515185c628328a7d0f1226207b416982e314c5453614b8d18a29728448a4c26b128505f60be80aea283450412f826b1271443e01f910ea28f267c12f898c8e9b25142e281c1021e427a382c7050e9a39ea8a2c243140d450e15e8200a283249c1328a0694f729ec2c8914094f729ec6be51418b1e358a89fc91104ca267a52bca5704ca24ea89ec9a504c6267a827d04f06cd444e0ea84e709ca3b5c8894317862e02447c7513b922209ac4c65139931a09a44d2513785de0bc450651358d420a1c1428313020206f2899c117213d44c64d2826d12213fd67fa894aa25f44bc1318269140d44be506825f14b140ae0f281ed205544b61638e89024e2a742408142a257279419f8a76a2532aac893c4c50ce1449608b8a96a2470bc44d751218d42062c2d2436392f6161c1b1511f928609b453f46d1817e1622035c6d100d544762e38a96a237074c75f5119950e09a450c5117950e3f9e136894a92f73f9c4a5436386c20ca44a589b114da2a444bd812b09a20d0c1a089e706c629e24bdc97b1559445627384e51d8e444e7b78588a2232a6c2e28a98a21f062c08d910d804202ba884c10f1d5f070475750f1a1e20994131893ea1e3296413689389a732a24136894c9a6b09ac297894a86c7043c067423f847e0d8c34990f11a6a2a1479f89e5152e047c08c8c5c9a6b34d469c50fd822e277a87dc26b1239027e2ef8608813b027c001809ca1e316446b15033a06624fc1348926a06709ac1368a0c9cf317145544d3b943609ac4a64d33817a094a1b1cd7d047f08fc1b1858f0d260dcc5428d331a4634d619c90fd155534ce17189ae9a5f098452e43638d2608fc1b98d3b1a5e0d8c5428a7b8b2a35923b4c24d0b110f761ee8339065629ea1eeca7106662a22183c5c90b8e2ab211fd0fb060e0e5c1ee85950ed208142ca84e70a0a34cc11f8bdb043601d466889490e0e036c1208243181a42b4674423fa1e21cf439f86cb0f4e08fc3d4c4e11d351c1e28f870687bb16543b48d3a860f43ec18383dd0b2a1da687e91088e0f14cc3cd87a11cd21d0c73c839087bb16542728a170416085c6688bdb0e0e43b47b68ce90482150474d87a30f5239cc3a1876901e634d41ee8edb1a650c1e2ca8d3b0d321a4c50b820b042e338481983070b9a19ca883c03516df2dbc1c851058bf2174a880c51f0a6543b627384e5220d0c1e27384e517d2014c7b68b5b049a441468f8cf5060e29dc2978a78a067139c272869317d2014c7b68b5b049a441468f8cf520664404183826914e11c1e69d8c0d0b1e285c10b8bdb1eda09041268ce90a8243b43838e9aa217099c54250fb8d321a4c87d8d650b1e34dc884c693155640cc19c833d150a26f44f25033955629dc819832f1e7e2a12883c24d03fe006411d51058d320c84191824d2207024411d510186ee3cfc819826b03a6247449e8335129943fe1058cd6a1fb1a6434990fb898a19da819c9e520662aaa3e8cecf0fa13f4e2858fd2a13f120484f47c580421f12765c1cb1d9508fe283823ea1af00d41c84fef89663fba3ded0570f79188e1ad86229d33141c74c500784da401a786c4af1e193e6e7cd8ee89f4f04d486b4eeb838a3e9a119c63b04653a360e98eea81e7076c079478986b21e226cec0bf1d1936466ce82431b2143e60d581b501dd43de12e8850a1eb0d1c879c34f02b20c9a878c50b0f1d43be816821517cd43b603d87c98a8208b211bc089009e014c3e48f8f046d43ae1e780c308193fde2fa8ff6a1d3177c15950e7897a3f32042c089010a19ea872c59f07d203b2871c1d109a9438614e8beaa1bf1a7434c85bf1e6143760d981ad0325436e2a683d6a1b301640de50d783e60b2286ac063205a084e10982191a153b2e13083651d961ec2869c121032507a628f81e8a1a316dc1444813817e06f23c5c1c9027d1d9e40888130a0512de25b878b0ecd433e21184af1975433613c82a2a197168c1108579040515fe2bf85029fd712e41e68feb09b206ac0d784a70d32103a864c0b5082a15c420044d783ae1b0c26b50c7811208f2862c6930d3219c2861c6b10c3543060ea80ee9fcb062c7f250bf8076048285ec26b01c542ee2d985d0a173409485bc7730f6d42d60c6811ea1670f641dc50b183163f82857c21b1e3142b6044823aa127144c84950a796a60ee2844c1db0a0e) (ReplayFast.packedGroup 6 0x45cc09485130d26460469d81f722163d6c76a826b21f6121c3a641f78bf23ba41948379059a34ec7ad904121f612ac25c81c103ee34d42e28e4283ef284450a81f7200944d617981ed043d445610b8d1c8da338440e986d100ea4452368c6931c22446c8c282f50d2638440e983770252144c27484e709ca44d42c480bf0da144d63498e1103a60ddc094851309d202f4368d1350d26074c1bb86d1224245342ca8d1d98ba34746bf514d9ace453462a51858d26384488d812905fe15ac34981d306ee13b427586a1222a1b44036807101ca028c0558e6500563ed41a651838b8a45fe35286e30dce1eb43df864d8c9a1a1430347c9955229ac4f2812b0f9207048bf51818ad604a28bfc10f027d45f602a840c9a3b0a5c68e4b678d261a7417c861c8e0b1c145b34f5d839a3d72889c4b909a5426e21184689c23384488981290a261a4c34e8a85135e426c23d861b19cf339c554509b935e018c349869d1eb6279484d91771551426e35682ef213545e675081429c23384481986f1017a04a48a7c69321a5384609485130d261a748b98e1122ee445a708ce1122e6444c03186932262453c7ad917922f7120c88f5179a26209b448e86af2135384609485130d261a747089177891a186a708d17321e2161c09485130d26250449f9117082a15ac7ad89db1a720d3c2e2833d1c2145d62438ff6a29f0b348a7821ea2e704a427384e50d263ef42c480bd21a5458e0998438a1a743041f58f3a9f7b075434980bf1f7a03ba0abc02102ae434a889d163222640ca8b8c1b3059545be09590e8833b02840ce516d9e3a1e2a8b5c5dd08d5459e095813ea2cb12ec2535163a2c604a42c382210a2a144c349869d22ca459a8b4cf250775459e11081ed05fa089a8b2c61b0776122c7925163a2264586878912f929234be6978a848de31bc48978a8504b629728afc9a5133e098c4d746d782a606f2035c06b0dad448601f9120a2bb02a4732412989da04a284dc1c9021e0cdc84d8140a2b704140de47d58faa1cba6cace7f028536466c885911b2a090c6d05159828639fc303515782720b228a1c4890c41250653e826d128145062e18d3896cf14845b3512d8eb61002894c1ad08ed449e531826d127544960828cc2a23b071419d87908de344bc50b4653821e04f2305cf91155507de2e286a70de21bcc3dd87cd1e0e194c342911c833b1a84732901d037a3e3c0aa81f70055051630587bf0dce05060a2819d0281448e24384d6979f06840b94237846e26bc0878bcea23b163c302510b924e105450750fba1f62742877d141142e252412e8a5ca06740cc50b910b129143b67928ecf04a5435604a83f0a19f02541eb508d9a220a5c6254207842a081c66f50518d5a31427c5c2eb14a137de6b3829d18a9354e7028df70b1e37d268bc99905de28d2515c999146a0b6451546d189ce139475b86d101dd31460e48f8a82fb354c62882971a2d021e043817ca09f1f5c1654f23933229442408a48846f00e47918236a057058c1934fbf80be07fa7b1cbd104162f9a7a1c05b22852d8e5b18bea9d97123417e4cbf8b8e045c2418cbe9c47171484643178b8e32e20a9c1b5062e094a089c5c50d4a02d426881c70c0e1efc3db86e70eb606a48288793027e050c1ff80f50102189c087811300ca00360a9800c99870c4c1444cb78b1e388a390c11f054b1c841524cb5821e433a5f4c6990d26449a58ace3b0b1e38f2390c5950b22330a152ccb70b1e32d211fc1170b8e0a92094c23f065229ec0948721162a01d410f8949135e2fa468fc37915092fa60e3826114ba07b453582d917d22aa4356904f20552fa6349869d22b6187258ac3790d26285c3908a85162a2aa489183290d5a26bc0e483670e621c5c37280630d321a74696820b199e1ef48968be90a3234c41db85fd1a552fa613b83290b820a8258aca8506521a4c34e861d05c2456c4d74721844e285c0a7d0d521dd04a653d823f059a053c031872102520bcc17c89af14d62aa4673812b0f9244940a047c98bbe1b8437387190f7e0acc13c8a7706822aac380c6a50b8a181a094c21b040a018c16683290a0a1a7454287c915521ab403a8949135e072c1b387310dca1c5c17e82a7162a339c6ba8cdb0286147c09485330e02076258ac06308f60edc0a18519024e1704165827705411f2603182cd0d321a4c34e82f714d626bc8ad812b0392186c23d81430dca1cc482991288e4308fc53d814f162a1f24554872106da13ac27384e50d4226bc038806d17d216247b680bf01de0bfc8908d1f010e0284045881313ca103409c810f076a2a742408c589a3f1a8434e8fbf00560b2c082881297d308fc53d814f162a1f24390836d0d260bfc68f8d33207602f42c3807109d61a845f48eb7037a02247324d1f8b0e0db434c86930d3a0af43e5903b17d301b403884eb09ce0edc75b8519010e3bc41f6802b02be0f5a58ac949142e097452e87c9155226bc5f48237162a2f4c673c483152d2c561db8b14846f1a8401c8077046e3d0a5f4c05300ee00f401c8b158a323bc41fb47c98e421a6434982f50f7a2c543e4903a97a735d41058cda962b26bc50b8a9720de045c62e820b18851f261db86170a311c868ab830284f7014c02882ca84a30c44165414f94f608fc765836d06c209ec10282f305f208844d78a6b1552)) (q (ReplayFast.packedGroup 6 0x177409681c70b0e15f454780b509a2222c443856f022629ac1aa82df047e427c3ac86eb0f2a03d4088811508020ffc04086270c520e7400641138b0e15f4547888b110e15bc89a8a8522a60d44089409f833a04bc04f4877898e3cea1b1c2e30f69027e0ce809f062e0d8c89847b986721c8619e89da86c7067404f8317223e04a42c28581222a15f4349869d091a186c2e581170ada3d6c390431783ae40ba0a9ce7f0f15027e0ce809f025f01d476b409f825e44c4097911722f6027a097c09f08f63b5204fc19d013e44c42c3913506f23ba44d389b11222268416686ab082a02d489989ab135204bc2ef8587134e1a642b785c70c0e1efc3db87790eb61c6423483ff2072108421183c103ca26b40a984a8813f027c1b0826d222e0c5c4a28363223d1ed60e490a286c704b417786af039238fa18bc09f06c2445c88f83610d3a067409485850b0244542439121224e04ac1778693039209b41b08f5b09a6247426281111a721e2c19d8f1d0f21027e4a0809f222e2a042ee812d127e071c355915320ea447a04fc19d0afa161c09486990d261a7489a837903ae3ba481182cd06c61aac3da83170b2a3b5426c8a951276027c3df87b70ef21c6487482770b7e10848188945082a2a3218bc6ab1dd20de4166902303ae1a4c2b7893b06aa177c18b88768e2b177c83a81170b8e0704303891d0f7226f438a90cd127908fe3dd823f0b82409218bc3171eca174a43bc32912862a2c43b887b09a2044c54d8ee30682277c60180cf14e924ee811893b14ce29940e38e3f8bba41d23dac6ab204616042c29199038e38fc2ef87b520eb045c2e382b0862f3d6c08f8c03062d38fe434886b1df925062c384871c7e3b544a08415127d38fe243819d0b0216142c381290d3a44cc4a09115222e24fc8909075224e177c89b911f0d2638fa89bc6ab0b8216c430384710f7e0e6c3ad90c89c7f134c71f84c5228144860f681391d0616f4165511983da0bdc8ab50a3821e0cdc8515115a33209b4869c87110e6140a852c389070a11c283ad0a520e93e6e0f183890b7a140a699c1111515331640088030a051ed643c887d0a051eae88a8b62847f178c09786990d3a1ddc38e913a833b15f411f90330d2607540ce89af142e2a1481d81c905da11ec246848709b23b5c5548a97153a018c356812d0bba050c37086e70ee61efc23490250846170c55184bb155506762be823f2066075413980bd0d2644e481d847b091a121c76b80ef2232018c03886ab226e1eac134852f10e62a048a787b51aa60704180819d13b51eae11f91370d5628345088a13039204b40a186e70f7e171c812427383c2077c699423f8d2608fc0e98377017a446c06683610afa09047cd89af152e09cc81d81170e22123475b90410f562aa489083e1152a171c65790d31ace331474c8cc69f373e6c11f4145822e14bc35584830b8e05127cdc69303a60ddc05e8eb720823e6c89083eb054a452e60189a90232260289dc4691fbe108413b85be9a7716c42ea423f847e34d62468ed4847f15f48a58ee906520de4166913b1fea120c69d8d35129201a408b81410dc61c5411f4d358afa34ec8a5913b1fea0de48cb8d351daa1aac135848306f20b3477486990d3a121c8ca89450f7e1774096877908d210842df8a95208134d67fa86ab1a6a44ec24182cd05fe0adc2e3811722ee051269dcff506f20b3489d8d3b142644ce2438ed49a77249c0e38a170d56452c8998d3b1dc6300c2e3909ea267170c89951978afa16042c28129232e46641358889111a3bf28ccc7e50fc6140a8cbc85110a63bf28cac26b1a6a25142ee8608a27744ec4d74ff59fea2aa28a5d14b152d464e4a5826114bd464619786290b86193a8c7c5c70b8a291a8c6c5c722211d363a689d0a317250c12e8a1083ef07dc50d516388ee458c2385189811a08ea8c3cc67041633127bbcf7705654616313814b2303193c3e7817298a304b4628516980ea122c8b48220a19703c405d90ca8c9b1eec3d685c50c993cce2558fa10972279c54c8aa50382044479940e98476023407447d58d4a408419c85c50fa945fe0e087b4a1ff43fc6b14f459eda3d128bbc2170412337a8b9d17f02810c364cf826113490ac684e860681971c64158401b8042006c06542b18e460ac4121830ca2170be43c450a1890e3bea769c5670b3d24e676990a1127e096c49c50a1924e3b4e850826704ba2962708c139059504a6094859f0ace04a25b3ca191296097452f474d923a09744ea41f7929a0974530412983ee04a44d74237825e11a2094c6931c2208dc0fb81290a262d9c4d88f5b1302047c4d485c702323182368c66f208108de368913b03ef384409485130d2645cc87e81f721de3b4c3a6897a83ef161c0fb82371da71a4c0948e111eb63ba4769837905e611ec28990fd059a1f2211bc58703ee04a428990fd046e2aa287dc10f022e280211bc58703ee45cc34981291c223d6c4f2810f142e25240348ee90a2615ac711811f046e32e406d8c0483ef04a428990fd1c220de41668ee903ae45cc0fb82f306c63844349812922e643ea0fbc1290a2643f48b981f71fe943f6349869d22ed43ee289874c9c872d8c06a8bfa8e9b3d6c820811f07d6300c62a874d0b2a250c2e38cc49807043c87e474d98aa165406d8c0283ef1aac7088379059a) (ReplayFast.packedGroup 6 0x4a43a6848304921ab430585c7066e15fc53381f7190e12ac25785b1068a4114534460b8baa171c5334249801a1d3424189391806047c8a98b3d167e0704305857b02521a6452c887110e629f4531893f016e3cc42e3812b14ce04fc0678c8b0b661b8453880dd01b61b345e68bff028e01cc2b0832682e30704601811f03d6454c387860b001a04a435086990d3a3e4449c874d02e2120c12486ad0eb2321c1b383450e621b9409f8127025a0b1c164888104fe1f4a124c69d03d61c3c8a9811f025200343058f91127205c42c1874d0906300c3498873127e3cc42e38a670ee216cc77882c7035a13620b8c1c11806182c2bc8577001a04a434c86930e9a120c12486ad0eb20d9c39887350dca1bcc09f8141034204b40b98171095612bc06a8947233225142158569208a0d1433b4249890607042bd8577001a04a452c887110e629f449f80b71e621dc41a28f6504fe1a640068d3914b215bc34e81ab035a0c9c1658229215a08ec04a81e504360924721870d0b621bcc254900515051dc634c800d0aee04a443888731e6234e42bd8a7d09a22f3c64d8a71019e04b42438a808e1f07ac30585790aee003409486990e1d1db625c84a48e9b29fc52d826112851c3e8a9834f023e300c2e9918d193a32441ee82fd179e1ee44a0460b813e00345428d2f13ca020454b8949090609d4305457f83920cdc3da836703421cd43798eee84eb04440e4833b09661e4439887350dca1bcc2bf422b82e61f3c78341eb9ec2075c3e486e30af215dc774837906c2027c006811f1806174c8c6834d03d60c14066904b201631bc37a820504ea1c3c7398ee5195e0f8460280ed0456086c1218c668deb3d148c3914518cd1b8e23d8efa83d73ba41a6918d0ba6300c08f87c906f20b340eb800d025207ac17986e3123a27a44eb81c70de91b8e5a68b4f0aee1a6434e81c10e9a1dc44a68a61153629bc059812b027e1b8437187190d9a1db48748147029609dc1938aa70b7e08ec04a84a7084212ac231477183821a940fb90a112751d362bc8577128226b437ac6a503ef04ac2ef82b083d73ba41a6918d0ba6300c3e4832906f20b3400686990d3a0bfc3a681eb03ee070435284b3213e220443d827f0b7e108423187710dea1ba42bf487b8af215dc0068129233221ec79847c99dd20de404f800d152e120c3e490ef1f22027c1bc8ee9152e120c3e481d7013e2a5c55585c313ca285c00690ef02221a8434c8693023e174c8c38f171e891f2616682f30f9139fe0d6847491030e241c28b5911011d6671f83290aee1a645e78759066e20a23acc6a10d321a7479887d303c2078c3ac4e3f866e0cac4ec4d3986520cc45e78a709a3f174472a4cc7858e0b1409a81fe979f09fc546c32122060c8a533c11f1806324252bc1b701e126b643588691e6126ae0db80ee92f71a6434e827f0eb31d64165494191262254281430d861a244249ed193150d222e4ed826113a9033e19880ce910f06ac1bb487ba1ee219238ac4b3230107ae8c58a5a813f003404f81eb2279027e04f869310ee027c7c8800d013e07ac43d858b02521bac4d489811362047c2e985c702321c5243dd037228d07ae0f586930f32027a3dbc14906623bba3ccc48d20751d660d9832683d7027c2c5800d03d613c427b8589017e1d6437881d5201d1d6600681eb09e2162c27b8589013e074c7af8759013e00340f584f10b1613dc2c489e7021e047c7de82a48eb3027c00681eb09e2162c27b858903a63d7c04f8f91013e074c34984d906ee446c26d8a950eb107ae04f8f910d26027c3cc81290ba22ab42c586eb1532172408b81eb0e291e66349809f10ee027c7c881290ba21d66094858b0dd6300c08f918d0e2b331c2c88cb88dd715142b6458383be078c162457f979e04fa264c4832062118c3b68774873b1f1c327423f899e3c3431387870f3107ae43b811e833b01d4113411584c62752089c5830afd027e006858b21de43c418b800d013e1a4c2c590ef21e244fc4bd86ab09060de477482cd05e60ca452b812b0bbe1c540e39074813f296c1328942801b0674097857d013e252454b89af013e15f40ce800d062e2a140e5869d022604a4444888d1dfa1a4c08b82e303d62a74096847f022a04fa0f5c09f0afa06740068317150a1a7408981291112223477e82e3022e072c2c38a8f016a1a4c2b7911914d604ac0f5813d01ba186c2e585b1155611c4810839b225a1cd20f5c69d0d260456372873120a62aac2e5861a801b15f404f89af0afa027c55481130b0e2a3c05a84d1025222244468efd033a1a4c24181c7010207ac54e812d0bba003408a8aab14d613241ce835513ca2a14356823f0dd6052c26984b9154507ae2be809f0102071c24181130b0e2a3c05a81291112223477e819d040a0904349856f0d3a11948908a6b025607ac06e8ed509b6134c54281d1098a41441ffc9e506762aaa0f5c12b0bbe120c1ff8705155613244f28111027e1b8438c875703d51c1635285c30c0d0ffe3df87b70eb61c640f5c4010e0a07aa089c57d013e26bc246857d013e2aa423d819d038e121c54e812d0bba02040068aab022a044c1cecaa901023ba477187c8822b44d4089ca850d5a41d2006c12d038e04a42be809f1112223477e819d0d4a170c006902501ba3652040c2cd05de347a006c5c30d4a)))) (q (q (ReplayFast.packedGroup 6 0x15b20d0c7310e5a1c7439181a10565167634c868f0b39330e09c8ff71d06180c8274ca59c2e36ea64dc6bb09b501ae35c85a28097012c2c78507042e01aa51bc16b02de31ca502c32f1409288e5118263146d1da62a7876892db06344b64c8b8c624592643c5eb22311e6635d879898df17d48ab46038a563efa300caaf0c02180c6f24c6795be115422b8c84985b29940f38a5a8f9f1f3c7414c05a1fe340a5f9c3a51fed2fa678483ee967b014c59e4bd18a5e45fa572cbd115ca31825e8c44908c2315a563c03718a91f6e56387db1e512d365a68c8508b631d25a6c45f08ba372a0fec52503f92b2e5a68aca931f26644c88263131d1ece3d98ab28ed314943b44bcf941a26341778a1895633d3c3d9c7b315612f36041908696cf29fc4ef832d14e92d3e6b58c5b089a35ea5a6d1771ec52cfe2888d7e956b0f9c33842118d421a6434e802b156a3bf2106c20d17ce2f441078bd8841b084410c820d19bd084666782111a59143e287850b1af92cf629281fe88df11bc2544b1598ae31842248c4e95cb112c6b84ae39bbe118463e4adf9b96371c22c8c7495972f547598cca958f3ca422684611b892b0e6a18c4f089a353255dc423022232c249ec24d1279262e2028ec292cf16f44b3498393160bbc4c14ab9997611246524ab5820e16fa559c6af06d52ac635785968fb71f6c63d4aaf9b5a37742ff8dde93d7028c8ae498b93d60b644c54aa78a2642ea187d0e9034306841874701872a1c02392cc2d01aa2fca0ecc7d716b1013602681d88e3704b46ca902485bf12cc7aa4177890205da067c10f02560b7c13c8149019e45bc34387250e3525767958502929f25744a749f786620ccc4fb422b867a08aa0b8c10f02e129e62e286a503960b948298395204929be24384d292ff2acc56c8261157525764ae826d12fd016e350805b1e82080a536c1170b92118a4b3c1090871246e48d896705d6245248dc2e305ca246a4aeca6d1585256e89484da929f256c4a7895c94db099455749b5835613624c2c7f304c61faa4bfc2611561253e131894e92f3074426d495592fe25e44aa497f92fe09941308ade92ff2ad41368abc92a7254c4af826312e125e64b0826312f125664bf895915c6098455f495992b22ae24bfc98512fd244e53689b5122a098c4894a6d937e246413089b6930b25644b34983930a0b6c4c14a698d421a7416581bd19861a84080c10122b5299e0ea8f4c94c31abc1b34a5f858e086c1654a578d5a0d9a4fac523075d27c6707858f1c1926b605f840c9117222c565833113e9016e02d86f493572c542ca85911c91267e2ee85df158d253672b8220928b13944a2400f803a006400781f31cca01824a5cae513ea0cd4565494786560cdc19c89f08f6b06b452b4177825a1ed20b8c33702e23eec0bb494181fa25024a2c4e70b11250682184fd050d222e19b832b13dd1bd635086990d26222a020c041015d1b5e350824d049e1b5a141c6a10dea46247484105820a0c4c141493d8a9e08ea49dc2791fbd024604881bc91173c5c101487b8a4a0892433c1ab1f851f4e01480271ef23cc23e7c1391f360b2a3e4c27f05f907ae16f81ea8f7312e479d47b7835a26aa3b8c2ef090609d23acc56917d11d3608b8423099107de08781c10d4a17140fb4717817e403a115c6270962052c115470f8712411448046f58a9e08e2371c12d0bba182e24182eb20e9092684e860883d71a940e084830222170c0fb409f83c2077c0f1900081030e141c183b8801b020404f800d049207aa186c337200907ae040809f001a0c5c0f585790af61a4c34e8b5f091a43f40d684d30b3e16c423a83e5214d09262bd80750b3e03b41f49169077d07ae04f85790aee04a40f590d2801b092404f8081001a24e40eb8b5e85471d6c39a409f813e092604086930f31027e04f8081001a43bc4a483171a5d05c60e2833706cd032e0ef821c8103020404f89af001a032c18681711f4226020b8c1d50aee402c82584ab136226a434c89a5038a1ab48a981190b8e0cdc1b387310e6a1c5c37982a30f6e3bbc13b89a3028e0c9a065c081013e26bc7d080811362032c04f89af20920de4774904b152a26044d4800d133e047c08c85c70491032e0408981013e26bc0eb8ee9135226c43498911023e04642e384d91de232e406d8fcf180902060068081013e2aa4065893d03aa1b8c0b88fa113cd05c65438a9905c609d47c88aac8197020454c809f1552003452f869306f23ba4166832902e23b8c4de8aad0ba629e42e48629022e032c536901f16ce412c0c78248819704ac866827901961c4a0b8c0811532279c088809f1552075c3718ee90af62a44268800d14be047c0b8904b1de209242e48f61155909260eb800d0aee402c1bc85790d2631bc12186f518ce407c85790ca82e32a640888379059a3ba45b3894b203e29b409580cf14f20d0455685d309663fbc80f8a6d02563ba41948379059a3abc06a8f32810305c404f82491f420202124c1711f42027c0068693049234bc43b89488aff13c427b858884932a5c24183791dc62aac8c686a5022e21dc877894905e6071c0fb8a6a83d715e42bb800d025246640f5826110c907ae2bc8577001a04a48cc8f3104c2219a0b8c70f03d600340b8888b1f2224720b8c70f1f2207ac0b882fd0382300c08f9153001a) (q (ReplayFast.packedGroup 6 0x1d243af8b3916320ed43bf475d81d610745c18509071a1cec363907b0eaa43c41c6873d0ebe1cec3a383b521ed1d5659790e9174503ae20e87611706142426880eb0eaa0e3439d873d0d8e1d7c83d84170b2a2e3c2688b830a120e3439e875f082e165459584d10a120e3439e875f082e16547df80d7076a2c5a3aacb830ec2107407584d1099e2cb45c68b97076a2c6459c875d0eca109c5cd846d1652432a075c3df0eaa2e7c2228b9b08be2d0407f8b2d09a2133c84e84190eba1b1c83d8b9708da418421a84f1079a0ed44b481d501d601641d747558a12116c59b803507221cec39e86c70ebe41ec88c83b5174d10763b08b830f021d541ef841d0efa2e7422d8bba8efb14242428451173d1d5628483ef0efa12145968b9920ea1d543a887830ebe2d7459c8459087e2c645a08b9b0076131c73347818a120fac1f18781090a2d823c0c50909a213345ce8bad1776116c865838d1eae1cec3a383c5074601e48348b84883b1d845c18509083a2e7459a8fbf01b62e4a20ec761170614242428b5d165a10743c0477d973a2cd48748bac8ec31df43b083e907b62c4459a8bad20ea1d443a4875f16722c7c1d98b7496232c6c3ae86c70e8e2c7483a8b10963b0edc26790ad16392c6e1db90cd0ea21d245888b39076241ec58d4b11876e133c588906507622cba866c3b72199446659b8b391641433686690f7967241d458e50cd89a22c4420c80dd165542b683283b117452ce626890f69647134426684cf218e42b47ab8e6b0d891d863be8bbf09a20edc59183b1175241ec3a58761219a10623becb8309a21df488c845117860f9c1ec8b39176241d43a887490ebe41ec20c8ba901ae0ecc59151198efa2e0c2688b5d0f021d845b884168efb0fa41f283db170613443be8451166e2ebc83a87510e921d7c83d8419174e035c1d98b208efb2e0c2688b5d0efa1e0436387470ec241ec20c84170b2a2cac83a80d717460ecc58e51178d76134a88acb4708b22eea5a2c45108be2d12881c5490a0543de06b8418a1470f0485150f189a21cf43af84170b2a2caa874c03520ea1d3c1c84e8588aa11842248e849da32cbc58883b516693a1627b854917562e8c5d6906116852e3683d874b083b1d845c684d10b2a036c20e43a389a21334041854307452e9635a903a972b1ad42694b7d8ebe1d425bcc6b90bd2186a5bad07b17492d762678b5c96e316545ca47a589a2163420b875f0ec61e943d0855b0aba13842e285308a0b0e5c2824b658e8e0f22282c50516c11dfe83d8b968a0b2e0c5be877f0a092d5e26884cf07da2ca61e68ae68a0b13442828b290e7a1d7c20b859516ad2ca61c6845b16f11dfe5be8b8309d214143bf8035090a3b441c8873b0d8e1d1c83d907516e22d945b48b75093611b4219477f970614143bf8449084e1b3c3a0838c8eff2ca41f5877e96771d2c36387530e760f1400183908eff2e0c5be8b29095613a428284d121e241ec2428b3b1d0a1cf43af84170b1a2edc5df8ba908da12e42194485899e11542fe838d0efe121259dc4e90a0a134459d838d0e7a1d7c87450f18a0a1344266874b0d8e1d843a9873b082e0e442c68003078a428a59dc4e909a22cec874c4170b1a2edc5a58bbf20c22ea259dc4e90a0a1344266875d0ebe1d1c39e839100060f148748b3b07c22eac8308ba2a0eb13442669074a1d30f845a150d396662c9459790611669433606e8b94a197134426684cf15d22bfc1d2848707712cee22a845b17762ecc59d8bac9da311241c98ed1084d428e5e18b3907c22ec2213c4cd099e169c2134fbf89a210647df838ca13b036c5c65097811600aa843c089005541ee26884cf20f541d603e83c495e303fc015495d87060e5c4ae46c5890e2bc2117c6bf09a50536739807f045e0534362504f8d6e0dca822c00d04b240321e4c53f07911c5e0e98716a073172c2e68112a04b0d742f586a29fff15f40354e539ca6080a5e9cbd31a0d3f0e18c8ffe9a2b313c14b8d14921715f47318fc304a923b647688f10b8e242a476c5c90b8a23b2811c2550cf60314100501f80d22d8a807c5b90b6a1a8a6a1c4451a85402e2248d6aa00b1b047a35001818219ea7e1c0c104793efe3b0873e9d4316bc2d686a28c9718cc19342478c4e12b432540b7816e091a234c11108fe04fc75084689f7b179c2f285028b2f15c420a859681c7072c0714fbb8bba12043044f9b874a39347b1c1b708213d2e0e5806904ce038e7a580e29ebf09b45594f558af63d3635f85a29e8304b42ee86ad06d61cc437287770f761e2c818844d0c0d3cce096848122d53ca635e911a9e3b3c745594f078c6218b434b848b218617348b183ab1d913bbe2e590c29dcb17a423b4a218d7612342694929925228844998261146925fe6ef8de3089e372a4a9c97f12a5083e67c8d0b041e332a759c54907ad287629386a2925b463c7594929925a09b41318928925b2874132892c9d8741340158f3900a60962759ca450b922952757c1cb156139b60e583689c93170c6e64e438a26425c2b64e0f870e0e0c27c84eb0ada0fb2706c5b10865319e4a18a7f04da2a5a53aca7f065629d2571c4c721c52b7e6338ae315bd2d365a68dc91bc6118463f4de588ba37126eec4e509de15b26cac4151ef934e66e48dd7089631fa697c3390d5239b481042b38a8e) (ReplayFast.packedGroup 6 0x13b428984a90a0a06ac0d684b909a60f54348868f094e1214216847707ee0efc1d683c6895312a4282c4b909a912a6075815309a214141df80631daa27cc26789fb0b821a2c0cf81a70d0606ac4c384a91d061d3c4c189ff22b2120c4fc44a9899e14140a984d113f610b425c80eb08e20ee41df80550a2613b427584d30d1e129c1e383f6890b11cc76a815301d6170434384d1034a067c34184cf15aa2bdc4e282df15cd0e561ca8f0288e314142398ed502a603ac34384d1034a067c34184cf08e2121456a84a913f5141625e90e289532bdc57385c105be2712242c0eb0b5a16c42d7847503661db2238c47108e71ad425d84d288e303ac2e786bb22250f56252868f09a5058625d812482bf05840af43c78072425a1b1c11109060ac20a9cfeb02a61b0c1b183d5078e121c28243c782a61b0c1b183d50ea214121b8c1d306e10d8e1ea84cf02a61afc26683c716121b0c56e839501d60d8c289848486c7054c35a83d50bf20d8c2e780ea872b03ac2e0868b033e1a0c2c6859107290f560a983c7099a133c35d8b0a878f054c24387508747075426a436382a61a4c34880eb0b8216cc2d883a30d761ad436183c708f60d8c34584cd033e1a0c2678b0d15ba2c2c238850516250f1e0a986c30d7e1aec1d183d5078d11c626684cf06520cec1978a031cb62b3a237c64f1f3a295a1e3c4cf099a2c245858add139a141426784cd078e120c57f43c781d61704345819f0d062ef43038595078d0f560a980eb0b621a4c3488363874a0d8a1d1c0eb0b62054c349868f079a102c239840e86c71d04208415382a6121c26d81ad035e3d4a0a9c1531fd60e8a0a9c15308e23d9c2378471098a054c1ea847109520d8a282c4cd099e2b7417789cc86c7410426681a70d06133c7f58add06c62732254c4cd099e11ec24184d309762732242cb71178911c6075910507a911be26684cf1fd6280a21fc1630c7a0c8a1eac153099a133c1ea84d31fd619442628b0c82e30b8c0b843d5899a133c2468feb16150b7e19d82de87a3144c2cd415382a606bc24384da872b0dac1ca860485bf12cc7f182de82a7121c07581531f960f442d883a508e10f4634e83a522c509261c385132205054e512869902a606cc1e6846f0819054e34e8e4c81d7054c1249113090a09240a980eb0a0a2e0c26886910d1e42943aa875d21c613540d581ad094e1294795847708560eb41e8843f07aa109c25443d191a20f423aec4b904911d4634986911f35121612484d1099e12143a886bb1fd62bd23a8c15322260922242c24902a62e0c26884cf0ea21d742e1848509a6136c25d81af144a2bda242cb830eba170c12484d1099e1ad4242475d89a2133c57387559fd609223a8c24902a61a4c88944a9977a11645a4415f82be00aa1e8c3d10a050f56216842b0936140c1ea802b00862d1488a443f89521154228843f173e126c5cd44a9973a112422d8bb309362eea239c1b5080e12a2238c47308e206dc34e84108e9f326c2f48e7e8493054c26684cf04921d3c1e18b0c8e9f054c26784cd04922e0c32886bb1616170c57f46519daa133c2668add0d0e1a0c269903b12f212ac4bb8a0306761d3c37786f30e5e1f34775865104da155c2cf8b088e9f133426789cd034a067c16f8afe8493054c0758b8309a2133412483a515d21d3c2e48afc8e9f054c1e1c6b5098a134a124ced509a213341e181ad035e074423b8ee50d3a10445748ad715f6271c4fe8111090609221e1cc9b09b61a4434986b508ee3d8c26884cd07862ba23a4c40b081a1a743a0c1b708f118e6205840d0d323f7225fc1631f09128625f84a0890b3fac57b4153891a121c5c184cd099e054c58585c70745054e2438153170618e47f584d1099e121231cc6b50c710f0e26884cd078518e625d89b51915182631a86390a0512d62bd840e82a713442678153079a121c25a848d15e912d625a80eb1782054c1e684cf090e13448208ad508f62e0c57384cf09a2117c4e2824985de09220a9c4b5090e054a124c68b033e069c341824882a7133c266904115ba11ec0758b83091a2c2c1d184cd099e1a2c0d386830b862c347b389cd1406044417781530c1112d65c184cd099e121c25c84c515fe2c342e1848d161512165738af50b862bda213c015004e047220ec01121050f0e57d85c315f903ae5c185090f4a2e0c284876101d62e842428bbf0786116c230844917862d2c5db841d08da2ea483d86c70e921cec5d88391006a428a20ec0ff086a126c4b683f0878714245d08485177e0e3439d86c70eca41ec2138ba9176e11b41d184b916ad0e8e26684cf15fd03ae3b080eb083a2d841f183eb16d213445c185090e9e0e3439e875f082e162c3a0878d0e761d1c28284cd07860e8c29d8b230ada2e1c32084b48e9f142422d846108922ebc5a38bb50e9241ec5d3906109ee0ed45918b21170e1e3c3a783a28e9313442668b3a81d710743b08b830a12134426680eb07de1d443a4875d0eaa41ec3a586c70ea61cec1c88003006a0f14598475d97061424224875d08f613441cd846d0efa162c20b875f0e7a0e443c780351da11df65c1850908921d7423085050efa43a459290d301fe13dc21a84bf0ad91df65c184610a0a3a145a1856d01fe12fc21a475d966643a45d547518ec203ac20e875d0e932cb45cc90750ea2))) (q (q (ReplayFast.packedGroup 6 0x23c283851f0a661e6c7398e6900120ecc6754009848615040f48009045903061d98d4100aa0e141e387a5181d023e1d98cd280f70ecc1da820b0182023c3d4807b0022107c044859f0f8a1ebc6c785311b351f160448d930a62367a3d7c0890022115c0908c6518da14c61218a5c883f26ac29885911c5a10f422b844f1c8e0a944b68e4a80f7004420f89ab0f5e0fc404a8d910a62164406d8e2d00f63682298ce2108ae14c23d7cc410b2230ea20fc59f07e20fdc04a90c10f5e255c20f89b7090611fc55f8abd0d7617a43a787650c351ebe679824319bd023e10583b3011e1ea2060c20b0daa03043d4c59f07660ed402a83851a9235d453d843d08ae35b462e88890e251b56006825884170274105453182420a9220fc7af1c75082e2cf83b300aa0e146a48a7b1afa143c1c6873f0f4e156c74b820b0a7e33cc03887a91ab1082e6b18055070a156c74b853f19e635640f08095078e00ac60d807301b624ca04ec3b3076a02745e990ff12d6107c10585310da91ea60f0809500551b562cf86d48f1f0ebc27783d68dab164454b4531887a115c6b6905f18b9082e10583b517a643fc1d9896b013a143c20f86d519c616443c7838d0e7a1cfc36587a70ab6157427085308f1f10f422b8cd920be310a298c5310c82441236ac59108aa17f41c6873d0e7e1b2c3d387a90a61107e6be820b19c10e3e2f48474813b0ecc1da809d17a625ac21e844f08aa0e3c1058d6d1af21bdc6bf438f99c6336437b8cdc84231ae4086409d813a082c10283b5071e0844006825507d63b5426986bf0de1084601c8b7b00aa0e140f0901101121dac015815d04221b540ae898304b23c4c09482811df908461c2805500720784044802b0ed640445bd83cb06221f1420f898304b219ac0948210883f1dac188898720210e3e04e820b076625ac87f83b5183600d406d838f0e8a1cf436c875f12ee33cc20f826901361e3c03c900d017a41124c3c24f130e34724c1c2591cc603ce09486ea813b0ecc4b58cdf0a160e3439d87450e7a39cc36c875f1306334466f90ff00020ecc4b5820501e633244da8c07006a036c04e809b02de01f466e83df12d126d601c9011011241140da86d5835e02f47e486d50ac103ce1d9896b01e643fa4c1c3b312d6337c285838d0e7a1d7c3a286d90e7639cc87f89b5199203ce4e28cdf0b2a0f8c4b4898301e527166038977806a25da4dac3b312d6337c285838d0e7a1d7c87f8595040a0154006808d062233344c38ce3052e310c01d8077019a107a4c3c54b0a2619ac2b685a30d72174a046c54b0119260e12e841e92ef036c847496b99a6082c6a449699ab2082c66a48778416306a3cec79d10ee097412d896490ef255c1338ab6885f0e141d5813308ea10bc2814737806a1a36285851f16dd17ee667820b1a59126635985a287fb34a43898c4a86a33b5456c89c9090207241e18b01160e0eac1d28aeb10ee0d4425584d503aa319a1a8c3511c0217f4701435189a21ab41a884c709722804581833b223a189c39a873708de1cac2fd85fd09321a341fe8df490ef0f0c5838ed515b21ab447485c110ee12ac26384b914022c0c19d862708dd21de1f783f709a613543e686911cfd1f362d882488f831cf439f86cb0f4e1ea4299409d8a16036c04e47af81b630fa3d2c0db083d1e46348869d0b4502368348239011a096236ac3eb0329137e0428ec280f700d403d809b0daa1b647398745045a137c1c8478f9daa24fa3c6cdf30b2a37fa3c1c2151ae91e06240812d22f23cca3bfc79900ed1df62bd89f48edb02f412c44b5817e12d23b5c54b218d1c9e2fa8e10875b0ccc13c8ffb0e4e3f7a025c3ad1e4900be017804a8ecb16c424d84388e6707b412c41d983b23a2236fc4e709ee175a2cbc94713ee27b2070c7350eb610542b880b51f2602d420a87350e661b7c3d780e10b2e02642ab83f28ec302f47ae428b8b6e0a2a3aec0bd21821afc82583eb0b411d5608f8b4c8e8309b420a8ab08e3339d4090471380762bc2362c45308a23212345c0b51b291a1e2f7868386060b22328c48d09b5193e36083728c9b0a5c68746058d82446a0fec1fd0b45141600685a28953139427885d6834f0ccc0d344858bd61882238c6c310ed118e0e48f4088530fbc75983f687ab142c59f409d9faa02721d6ce8314590e567fb860318dd0d8e1af86bf0afa1a8a187c5eb058d0b7e51b8bfd02da3092025c0d500950ac635482e50f221cc4326872e8543169c21441a785aa09e431485c5034e1c4c15041a78e321c8c1874151895a05420d2c4230b9212b423181510f0a1daa0cfc7870ee9054e1af85850d45043679885a281d713440758153099a069426786c481d7069423d815301d6170434584d1033e069c34184cf09724104243848d15ce2b5457a89c505de0d8c158860713f604343e081d121ce056c0ca873715e60ca453041a581d60eb40d284b908e6145c26a84d303561aec83c83d4834b03ac0a9868709a213340d2819f0d060e545748ed515ae170426284c705be2bf21d6ced502a603ac2e0868709a213340d2819f0d060eb456b8395098a2bf457484c705bf27f416f89c6872b13440a984cd1daa2b5c07585c10d0e067c34184d521c6134c0ea89c713fa1aec35f86b512d62bec57c8afd04da0bbc19d839506d50eb6075847109d6) (ReplayFast.packedGroup 6 0x1e9c138826f0ab6157406f80db01a614f43548c1b07c235e4324841706ce0a8c20146cb82061b2c10d8a7b0766143c0028d628d97167c2acc3b5085f3b5481943f99f860dbc351435182ba2b840254235846a16047a4412982661f041da805500063fa412c869d13ea1604094842e826729ec08183510006004c1da805507f204cc03b8ed50f320c02099c59f076a01d439c8707020601d42cf855912aa0fe417e810306a2000c2cf83b50266082c07f90fb0766143c0028c5c8ab301d41fc8103059a167c1da839b00c61b2c17c8913129e15643c1847f12a51e0e2f1812d22f23dfa365c07502060b342cf83b50736018c36587399daa244a365c5590f023b544ac45598392071c76a896487f3040c1a88003059a167c1da839b00c610f41fc807505e60bdc4aa895912261e040e481c712c90fe61da810306a2000c21e809d059a167c02a839b00c6266452483fd07f21e04528443d8e4e042474143fd83923b5451a43f980261dfa1a8c21b0c05040e2cf870702060fe403a8351122625641758d53225d0d461fc821f03da0d444c38d5286a30fe410f81ed02061c1c4dc83f9043e07b44b8807502061c1c2cf83b3076a0ff42d589af09060d421fec43d07fa00841fc8075076a0f8487180d0887b0ff401083f900ea0ecc1f883ed098e03421fec3f900e61f041d98055070a00ac79c800d0f490fe61da83f9074a0ff40258a2d1d12042430187070f82167c02a83850fae40cc038802b046200347a443fd87f2040c38383b500aa02740018c6f002601dc2cf82d10f5e354c52886fb0ab10fe608187070f82167c1da8055070a0fe404e8003043e004c01083fd1f0e149c1d78fe90de10ff62cf82d10f5e354c79143f99e4a0fe473587c50c050fe608187070b3e0ed436583f9135634ac3c18d1714a10fe679286cb0c063b7c04a83f90f820ecc2878055070a26443d48d531a4a349c20b875f0e7a0e3439c843d07f926d633683f68f53085453d8d630766352428784170ebe1cf43d4838c9323040c2cf8a7b1e451b2e081859f0f8a07b44b889871aa61b2c4c889cf08fa27224c8c48109062c02365c6cb1361261e0818707137125c60818707076a26e469547c580ea040c383859f076a2564489895509020bac695410382060ed44b8807514f61e8c383859f225e0214068820b8d7625e2081c3b512e201cc03a8a7b0f461c1c3e0859f00aa0e14081802b04161f146958c6708fe1aec31089578bd22a723e2c707076a1e8c4b8807500e629ec081838500aa1f04015820b0f8a167c89781ed136d082e2cf891304164002081c3b50766187c4b880730f8a1f0402a83850042261c7db89570212040c1878991074a17a421686210d6226d24dbca6b05b22a124dac6df1ee5264683f852b21023b3c4c849578f463be44da895720fd26d6099852b21023b3c4c881ad193526460e881bc930f0ed430f897100ea29ec3e2852b0f463be438387c10b3e0e1464d86bb035e188481285e920fe1f4433d85550f3e319c4f28a85135e2aac54e82e308fe09d248cc91904ce26fa4bbc90f132209b44cc49718f8a0ed43d18ef9145a255e35d90248f8b087c001801300aa1dfa3e0c1df004e000a3d7c59f135628ac695413382660e3a3d2c08521aa19ea3d1c69d0d261882287c50f1a96141c6a4479f8b96173428147638ec6165465b47639c4216447164707876a3b5237dc48314851b2e587847f160916ae5438fe7155114c64b88531148514ce70385331926115464e453388ae1164704453184ce2b62227c26b04da28c221dc3a51d060fdc1f8849b219d107e19e8acc81831a4c7a4408f9c2e27c203dca49143e098c51940098bd217d417f4005800602741d983b5011e01ec00480050182435a004cd5f087a115c6ae80ff18a9001603d8009072200dc20f80051aee317c21e80ff1add001601b8005087610f422780ff18862fec28f85330f3e1e9c298455980ea2662298ce9907c2314a227cc57216a305221dc37b19b6305c62c851f01fe03f42998d691a361e6c2d586fb0a7e0f846ab441f883e31646b980ff0875107e21e844f1ad603fc62d407b9a9635046a28cd30a3e14cc3d0879f0ec61e9c3d28c0f00f6351c229843b01fe313a060c41f0e7a33843659100811f167c54b407b9d320f8469f40098e7a1cfc36587a70a6614e4270851f0bf2336c67085fd0ab2338c32085d28007027403d808f0a161ebc2ca87c50f820e3404e807b011e1ebc3e2841f0a161654298844f0006306466e80c10e0e090c6784003811e14c422a8457087a1ebc3e2809d00f6142c2ca841f0f823b6c0018009180e307c60a8bfb0a3e1d9482c85331822123c5b2879a8013023c2988457087a1f1404e807b0182255c2a08e9b0f4639cc734800919b225b46214957a0da31123e2c07b0f5e1654047850b013a338428f85330f421d0c86b8c1d018233d412187068f5f01ec0478d650a1602742c78cd70a3e14cc3cd87a11ce639a43a1800919da030486b8c128a630ed44d5807b011e35dc285809d076a107c66d8c170e0e090c0608cee883f163c28587c121ad08b629385e9075d082e1d980c121a907a6285838c811f0ecc0478d4a8183078402a83850072421a047c07b0b1e141c04e83b3011e147c29987a10f3e1d8c3d381e903c235040608e991a7d07a604e807b0b1e)) (q (ReplayFast.packedGroup 6 0x81c10743ad898e1b520b2c385070e1c420a2c57d0eb9007e1d6814502ca007c43940c19062213c0d3882c803f3e0c00f8f4901820fd40e980bd06be3a4477443f589e602f400f82591e860de200fc0bd03a6005c1af869306ee0fd42d286d70d3a00340e98029003e104c760813b09164292209c4eb09fa0e0c1c485d10fb621f21fac389070e030425f80bd04a60fd404c86932236074c2798829112a22142588413215e03c2209c1d306ee0ca488d82cd085e22044018891025a120488443f5817a094c349911b059a15f42798eab00c6086c85788291102214c4468895085e1a9c4018bd1112103060e9802509f20d3411e80c106ed05961d6814510e6104c7708341004a02f47c786b72236074c1af802909e605940de8f43043603c21d6c761028b21cc1d68501028a20a41fa81cf09fa0a9c014828710a63b8c81788951122069c437833f0bf50fd63f284fd09960a9c014828709fa13ac2eb8017040a00a478f83f50242407a3c0c1c700d242f20a2c50110e6051440143f589fa13ac27c84f3198905163f28781028a1ebc78f87c507ea0bd43e043f587ea208403482e717b11f16771884a828b1e043f287c1226a3b8c41082eb00d24014423814510751f06771882c8f031f9427e84eb0f0217e42e888950f8244d443547c19e3e21ac35281c7070a0e245ac87c100d22174371885a8f8317145f547818f021ebe89a882d11521ea60e7902e8f031f9478f878100d2214a3c0c85305ce21ac44882f517b1140643985010f011e3609583551eea3ff23c0c167004a005c05784eb09f20e0c1c390050ada0fc22adc817097e201a280c4c5075b21cc1d6878087eb073c1a18f0e875b1f0425181cf09fa007c01284f909e63b8c1d6857d0d8226f475f823d0c7e242c7a1867b040206d43c643ad875a3b8c3e084a3039e13f4014801f09d613cc00b83f504023b042e787ae87eb009481a84eb09f23b8c2b683ad094613f41c183870bae14043d4818b07e914060da81cf0052005c2ad43ad8f8a0b342e08ee30f82128c014802509f20e0c00b8385071223b435e82f5137a0484280823d206a09540db869d08f200345a688b311ce228447883ad11c91f1677181cf1d7e1af447647c1839e3b8c81788ed09fa13ac77181cf205e173c2518029002e1ebe09087a987060e2443e8f2f112a12b444247a5905a2d6441f478d857e1f2a3c1c6b70682221c7894781804a0e0c00b8387015e0fba38ac1190b921c52250c48d0785104e1c383890c621282064c587070a0e1c06484128e7306cc0d681948e2315ec20544a382b6128a36acfa11c1d1b2e1c28389025604b42ae45fb9cb63cfa2aec8a116b223922adc12103290e763138f0d0d4a170c3c2839c8a8b16e4219450589162de2133c9db04ce247224ec5d5229910f621e8c61052a312221ec293053e3482217c1d31d810d4680784388127024c1eb4207840e17ea131c49d0c7d054e43b8c0680f7075464d400590be21541318856800701ec00186b90a09000e00286f1000a10bc03d8003076a015487781d31dc219ac861869d0ab608b2002c07b085e1ac40028003076a01541c28fe9045a430c77785130caa19ac1a88ee106ee01dc0d7801502a604a21a8c003076a01ec02a80051fd240cc05e835104b110be002843d085e157481943518d3a1a4c2a287a313ea186c289835105f5157600180bd13051566289861a887b1bc4217c07b000a000c1da83590d7a10f42174527870a0eac854838e885f43bc6ee8983085e3b3a21ec0550006074c03d86bd087a149c1ac809d0ab1149e34e8527075e156e05f8f6a8ab3000c03d83b50d7a186c22bc5130ad910f6001807b06b20ed435e842f8bd2186c28983fd8ada02762a285470d4501ee3838005013a01ec2ac8a350ab201ec002809d14a20ed4217899907fa294c00185570faa075425584d487fb0ed4002809d085e01ec2ac807108ae018c1fe843b88761bc21fec99907fa294442f839b070a074c35b911b01de3e2c17f90430f0210f45244559885e0ed4824442f876a10bc29ec00d1e99115e02a803900ee001407286d5076a115c82486f088af01ec002809d072b00347cf8a1680f70ed476a80050b1610ec002809d1446115c181858b000a02744c783b5072a01ec24082eb0f19115e16883011a4e1654696443ba0660f86006876c86a30eac15ac5f50f9d0016301800504e315f47a64005800a1562137c97704d609a448a423584963ed4834413384d2257a094cefd0a06152c33d4103a1f604644c4404b92322662002c0750c0602f400183b503aa13541f580ee80070ecc1da8055070a1f040818133000a01c4001804b000a01d40998103076a04a42958ecd1e8608d41a8810a846b04cc00280bd06be075408341298266001405e81288007000c015852b215e08d40068f49010a025421d87d0809704cc00280bd00ea01c41af87c1076a01541c2811f02423edc0e680ff01f2204c0258128800b29ec1da8103000a015401d80770436000c07e8ed501f209bc105897905fa1a4452f426f823e001206fc94b01be27bc19d8ad081bf0cb450240d3831a438a002c3b51daa00142cf8205206500162cf8103000a086c50b40058d9604cc1208103059a0ecc28783b5073600142878d751afa31746a48457006e3b6c15a87450e7a1cfc6ac87110ebe) (ReplayFast.packedGroup 6 0x22ec11b8761063e23fc4228147099a12c419e878c86eb078c01380151f5e046c21e8d3d0b8a223a162c1e303be0bcc16282c30d2206b41ba44fd803a0054428807709f915d617a85008abb2144034855b89fe13b427d84f5198914c625c90408667078c0f08333067a1fa43b087de8a43224c199886c89fb077c56542ad86160aac1568e9289f3192c1a244f38bb60b2a275c0b501c512fe68c8d27051e3152251c4ab01c1125e197886c889f2094196886c86ab109c27f80271b9e20cc4628809118e32d446443358fe61fac3ef87f70fda1fd43f48f5109663e748c8423f839617ea0a8c2ed1e95027e432904d0d263d6c432904d03be078412981af0d2613644328273209a077c0f087d904a606bc34e809f03c606d434c83270d2615bc26d847b1eca12e4243823f0fee1f9c3f487f10fda05443f7423f866a08fc415882f108220e40a8884c847f113c45b889b116222ec45f83550bc61a9c11f444f9106224c434887902a3178c0a8433591c623ec45a883d11ee23cc31383350d4e05240e1871488970bbc7a044418dde1cbc1b244178c6219d21fac4ff09da175a11bc163046d0eb613e832687133eec85b8f32870f183430986a2870b341c2208d048707142c68542df98fa1b1463f426f85be30aa0b5cc351c1605ac64c423783c6078431e832682cb1e7449441338a62113c0998930809709bc02540c983923c743c540818d72186a00bc081091a005a060c3fb1ab1011e34c8674805317ac012c6bb091a188200fc5eb0591005e0128081090e007c02380c1112200a400b8387071203242e188c111fa207c25f83ad1202047455d884e8193007c02384fd09d6173c0148383002e0e247128e390896110c3e08e41098e047200fc8f107120e1c06088b3097e239c266801e808f011c43e401f875a20ec1c48387018222cc25f88e70296189c44886a50aba14841c18385101e1b2c0e080c911a6059444b801f06760bbc7dc905082cb0d5c2ba40c983821b2c1c283870192103444b80b106ae1d72023c4fd09d6173c448823702ca0eb425184ab07ea011c22584b9082e0fec36a84970d561a943ea4497818222441c28387092e236c47a855b135a1e5c371449789fa13ac27c84f3070a0e1c21188fd11ae20fc3b389ad0f2e0cf48c24417889600a400b8385023a32aa023c891008e05941c283f509fa13ac2e783891c5e08dc1fd83ad09461b541c48029002e047465e803711221a941c28e2f07f62ee425580c1097218e43138607092e1e143e382471db61cf43af84170b22376231cc8430222156a303c6a501d60e141c3814b0c4e20dc3fe86bd107e102c818856f2115011e1c283f509fa13ac2e783891c5e08dc1fd83ad018222441c388c1109e12fc480814b008d0fd61d688910b86213c1c483870182230425f89010296059423084490052005c023811d0f49011e42780eb070a0e1c36a88e111fa03244d6840d11321fe405883570386207c1fa804689470eb40b284fd09d6173c0148383002e0e2425186070886047479746078052005c1c48e4508ba047465e44a38052005c1c4845b0892118408e8cba82cb181c2638607046e13f427585cf07060e141c38389094623b47158e1b1c52124446d81651c1d181e11b84fd09d6173c4488383070a0e1c1c486070c721ebc3e885c3109e1c3c2578e271c32108c1fd88fd0e9223823e8c383071238ac7148491108612cc38747af89fa13ac2e780c111220e0c46088b90b8612b4715463989fa13ac2e780c111220e0c1c28387071212fc31c88c1115e170c70d460789fa13ac2e7889100520e0c00b83890c0e38a42e1884f023a207c0888ca28c0f0e0c27e84eb0b9e181c1c383851c3603044488029002e12e436a87d10846210c08e87af0ab51f461c184fd005213ac27c84f3002e20fc08e87670f5f044465346d5870a0e1c1c484650e921b54470883703d62032303c23709fa13ac2e780c1112200a400b8385070e0e242e1844d118212fc480842311fa1d24470811d0f5d08de27e84eb0b9e0e0c1c3823711da387a11bc4fd09d6173c1c4838711da38cc2218237098e00a400b83870712181c2248461023a32b2303c4fd09d6173c0148017070e0e24719844b023a32ba11bc383070e0e2470e8e31089238d20d2c5df05b6181a0cfc6970ce9030601283ad0fae22443e8883b0b8613f427580250b9e0c1429080290706005c1c2838902460ccc0608e1316b20d2441f87fd022e069482084b91085054611b819f02a11f5e01288948fab23840b289068fa300943e888948ebb0e141c383891fd61d24205875d0ade3a4a3e8c87d07060cd444885c309fa13ac01285cf071200a40b38017023a384c182834c8f9f0bbc0e48f5e8abb22441c283890ab900961c18387098a00941f74237884608da2aec5dd0bbe15723e2ce770e051ebe1fd87ae8f8332e42248ca08f5f0e0c1c28cab0892327a3d2c385070e0e246568cb107f632a2012c025002e3d9c7c880ae8d6f1adc88d47978382071c3f04761867e104a3aec4cf099a23d22adc3870712156a3a0c52f1f751b561c28389113e2d6446b43f5870a0e24096812b07e91af61c283890bba177c3d245758aea1e5a2fdc5710e81148623d808082e707140a581728a0317ac162441382b20c7a1b9c6bd06e50136290804c87eb22ac5ac88fc841f))))) (q (q (q (ReplayFast.packedGroup 6 0x3841fa4305838e1fea070c0e1028e0c141a18824860b21d404f87e30166109c13280e10ae6051c1948f6710661abc7578f7d1cda155c04c87350eb63cf41e084c507e503863f180e1060a059c1a6814681c3109c18280e11ec221c2070c1c3013e09940b3814706520d843578e6d069621d426280e08c97043c6234305860a078c0f088930c6b192c0d58f64860b109c3538305028e0ca43f181c30c6a052c313871510f118d643682371105109e44484271a061afc0a3809f0fc6003413085a10da221c2213c635084d1d2635f90fd0b45109e27f84ed0bae078c213914c87eb0fd40f18027002a04848a646359f422222260c63508622b121e9c4c1014a0f4c1f7472980ba4362391c6cb0325155604a855504750a8e15187ce8e2734f414b8d12818f031c015470f80c200aa380c69d0d26187229cc11705c611fc096916d06c914de021905c89bb14e426e85368a47148c50e421185ca1c048294017802e0842094c01702511c3600b879e8daf005c38943c7802e0f1a304c0170c11057e00b815e821b005c08646d5802e3b0a365c0171f6d1af600b8f068d03005c7de464d802e40e231cc01713d5003e00b800e8227005c0894629802e437a306c0172085181e00b8efc8c03005c70a45fb802e3cc22e7c0170f8515d600b8ed88ab7005c7544521802e3b22281c0171cc904de00b81368057005c0154501802e140a26fc01700e2137c07744f3804e00542798121188d13ce27981e309fb193467b44f389fe13b42ea8205002a00740ef877f1595133625c8e8c83cf079c1f844a5894a10a2162c6990b45096e0e582c4800b096c00241778d5a05da24bc6d705050eb60ae83ac8927072c7af444f89121d3a21cc0891f8503ae0758b6c867b005c120809f1e71033e19880ce861b12c48c2430b859a18020bbc2ef02ed05c60e481708507153c141430983c625020fbc2d503ed0b6e3549190855f0cac4fb405b8a4a016a155c1c506190aa676f90ec83cf0fdc26083d6828f0b6c154814703ce3b8c15542ad813e0ab4130826511950ab64c2809e85570aac19e82af013e0d5c0f181df03c21f8c4448871016615cc13281cb0d5e3d3c6cb8d8717161cb4184830b0d9a0ab43c9812709e621a21bac0bf081d0b6e7d08146858b09841b542ab828e079c77181e303c2079c793886d065621c20a3c1471049096e04f825b04be232a0a3c1470fc60aa67c881e6828f3ba40f181e103ce3c9c436814710e20dd40a584cd013e09840e180b306ae0b1436681a905561cb4386872910d239b41b28ea70d020aa43d842c583c6077c09382c510d20b0c16683650e6a1bcc1868878858b04ac4004147828e079c4418569092d0abe0f381e303c23c9c43642ab813e0984059835703c6077c366872d1cda0d9435682cd0a02223a0a3c09f10e209841ba81c30166079c35a81e303c23c9c1ab81df05561c9c21c8147117623fc47b81490c6212ec2678675058a1b3439682ae858b078c0ef84ff09da049c16585eb0ba9051e0f181df0e4e027c13081c30166079c0f08f2706ae13fc01386af1e9e1cb422787091dce0b143668147029222dc25d8dcf02490b1604f857303c6077c3938357024e0b2c2ed8793058a078c0f081e71e4e0b6a21cc1e303be0aac393809f10e209841ba81c30166079c0f08f2706ae13340a588890ae61abc7a787350e5a06a409382cb0bb61e4c31582db916a04b440242af9cda0d9435682cd0a02240a155c09f10e209841ba81c30166078c0f081e71e4e0d5c0ef85210ab613340a582af11762294481862b0d5a0b6c2ef8e6d0e6a06840d482ab1b0d0abe0a584cd091e027c13081c30166078c0f081e71e4e0d5c27f80270ae61abc7a787350e5a06a438487b109fa15d444d82af05561e4c6f58493087237a22bac09f04c215cc7a7872d0e121ec477387230d5e133405981e70d6a0d5c3158ea70f260ab445385dd14de228a2adc1e7098a220c0f386b509fe009c23984d9035604942438dce8a4312840f344fd898a079a24bc6b51f51113e04f826117150dd67748375065a21c21bac1e303c2079c7938ee9089e22b218fc4d9035a0b2a162c30b06790abe39687090e6a0d5c05981cb0f620abc0d442438d5239b477587de83cf079c0f181e106ea224c12182c506760c7c0ac88248487027c0ef81e119f633a41218cd086eb079c438433d813e078c0ef81e11b3236941218d8c86671d4c5e642c5892e21c20f3c09f03c6009c0ef81e1002a0b1419988511126079c1ba8761104a156c19e810f0236318a1bac09f06660b1442881e703c6077c436852104f23632199c33306ea21a2199c869013e0ccc2b982c506ae078c0ef872710a2224c400886d10fe1a9c31484cf09fa223c2ee87950f7614bc1788fba89fb078c0ef857486670ccc76e888886eb078c0ef81e106420c7c34b9170858b0ccc0e981e303c20b1481b83770d1e0c841b9c8691126223c0d3886c86670ccc27e82c510d10cce19984ff03c613b472a83730ba10cce27e82f909da13fc2e881e3004e078400a8333087a046c3b08520866713f444982f909da13fc2e88375013e0ccc13281e303c2173c3b085fb0b8a370a2fdc1e31fe622f22e7c027002a046c69e85c51092206c0878c4c86670ccc3fa85c51a790dd61ba87f3013e02cc0f181e106ea206448181c7034e) (q (ReplayFast.packedGroup 6 0x3c5c729465f8cbe199a3f8d07d035e46242778e528fdf17bc3514201868e09fc305405786be095433d8057040103ce6ee80f320451fb68468d3081230db404847eb8b2a037449947e78fce0eea128c1b704a11fa617d87a28fcf0efc24589f484033c5c10047e588ba119a230c46708c23cba2acc6970ab21f8e2a386370a0117b62f685f10a011f861d5852c8fbf2b8479247dd8e1a1c023ebc63b0a01199e33386a28fab1ed408547d1a0323e523e7c7cf08ba117c6f847cf9bde118470145f388b6323a2f7c5f30bde14023e3cfc30f2d1f0e24187048f5f18cc3cb46158c1e1854351408d811a09523d2c54b0a011c5628e87148277008409d41418906045c0a0479f923e258c65a89608f3b43ec08189a88f2f184430c86a28f270ab46ee478d8d0218723bfc2010d96140c0de47678d2e1a3c30e476198960a7c698475d827606f22bac6810ae91d4e3308ea08e9f14742858b6e8e9341fc00347158a16441a389c1d301dd1c0e6198c3107f630d237fc29d1a791bce20e8fe08d9f03f401546658ace005a324c6430c92370a329c04f22f91946328811702322432328c917021e2482320c5210ce1182614e8d0e8a7f19946ee41bb836206ec07744e38aa20f5a1bfc609094d002e286853f06fe12442d386ff09c61d4c367800a8c6b03bc87c810b0c1918ae0ae802a896b0f8c25a460ba1e60c822dac7131899169603481c705da3e2424945938a2a04a218dc31b037915760bc81bc89eb00ec2d2446788ce13d465e845b194513d62218445194d119e55c8cc0857b120c7c0409186b20afc15e809107f111060e282e30ca5084e2f49142829f0b34109814f17a90aae0e2833708820aaa225c1df0caa19842b28f170a01109e27885b50596297c7b643f59d3e0e321e4c4f10ba90a8628982a0873b03f47794373804208f21aac0ab22c10d0e01d811a860b13bc7b642cf88ce39ea150c54b0cd615b2005c3c900160a8215ac5411d3906862f182cf04f206841b342ad86b61ad431985228487158c2b38500846f15942b58680834b004474040e180723f1a06cc2b50c063fda011c79b0e0500760708f550fc608dc01181a5114e036400e82f316fd007600e81df002a218403b8aca81b308dc0d281df03c6008c453872711f2206c0e380d9028e0ca4466853911d5069606c823703c6077c12182ad034a1c9c17e41a581b206940a381e3004e00541828bd51a1e33dc14b8c470236062c60480d71a050c1618280d904860ab416681470652018c1a188cb11ee1ab419a43438d56071c1a188c70dc623121a1c14706520d9439886e5028e0ca419a83430906238a1a1c141022e238a19ac48118a10c1606c8243055a0b3404f80e1028e0ca41ab81e303c2206440488110ae61aac0e58365099e177439687931fd62054313862b103a18d440242ad99f20b9417588088487008c06c801d002a21a440082eb19f20bcc03b855d17a90366121809e8047027c1218237054e0ab46818305046e06940f180270046005408d8d1d01b202bc60440d9804e005408d80d9066a1fec42288490256164c2ef860b10710cd63258800860b051c1a1833f06e50ab61538237055a26e417e8cf8846f08dc182430d8d763d6a182c1470d763d6c250834e846f06940a381e3004e007400a823700ee0c141a1811b0aba2d8a182c01d002a08dc03b81df159608dc0d2809f10be218c13287ff004e005442c81210b92045c642424384ca222211bc2f916fd069627f84ed0baa13fc27684a10bad048e35d840f035e1942070c0e1034a1f8c09182371f42090c0e1830484873e8435f84ff004e13b400a811b0486410426c84d3106623140d5848d090e17541aa8dcf1fde049446742439f42009c00a811b09fe078c00e84ed004613ec27a84c50972175c1eb87490486356c18683fb02fa0ebc2438ed51012231465f88cc861b20d446f88d911a2237408c822a8487090c47785c511d5090e2e485c7121108de46590411daa131c26284b9091a23a4422890511fe240c08181c30455048e3f181a5013e072c1308237048621140a3832911d2046409184c50972241447f86a90b920c32091c8e9002a009c1218123108a051c19484ff09da206429c88f7090e0f0c48285d71fdd090e0a3832903a2131c26a88e91032121c29c88f6846f3e840f081e306c2051c1a78635068906fe09283d6834b03842c581a5046e1fdc26283c31eca12843ee904108f6121c0df87f50fda0ab43f5844b0fdd08de2c5814706520e7415687eb0fda08dc3fa86bb091a082c26987dd0fbe090c25584b902221cd43f886f302e508de2fc839d0fd6162c15685c3046e1f7c26387dd21c607241778483090e3d043f742378fd6162c15686a70c82051c19481671dd60cd439782370f5a3bdc3f8439d828e0ca48208ed50956131c25c848d090e1fb43ef87f10fea0e743f741a5813e051c1948265082a0fd446f86a7034a230c8208ed5098e12e424688d1106a236446e880b0222170c0e1830c834b051c19481cb1cda1cc439a87bb0de6202c0d2847b0e2a237435d84268e2b120c46841a587ea237c0a38329034a237435d848d084f3d6c26988d1106a12ac25c811102e623620d2c8d105de078c0ef8f410b8623540d2872711390fd626283c31eca1284405904108f6121c0df88dd11a2230c22588d481c3) (ReplayFast.packedGroup 6 0xf9411740d98c0a1f6410084610e0e04e435c85a30b3e159c30287d9040215a406c87e9076a118206cc019003a005c35c85a30fb208044bd834701b20f7440a4201803200347cf8938827318143ec80190b1604e41008f9f001a11842c580190c0a1f64383820192720c0426041398c0a1f642cf856702721b047cf800d08c203662bd857900aa0ed406c89f4827318143ec859f0ad2159c00c801d00c624e43258f4d1f4217ec4bd8687069606b409a81391df627d4237847b102a1de45b3820106761dc415e85dd15121efc382464b8af6102c20783a7036e1a1c121459384e6164a225c56b08950cd61778334825309cc09445cf8392192a234c1c108d1050617581408497092c3f844278b7a109a2ddc2730b9d029e2dd80a68487090c00c801c84e709cc00e466580e601bc03a801d0055149e0f2881687f3149c77241db86b20fe20a6c1db0299192e23e8f4088d304b4234460590123d322f6c46f060633e22a1ce6b0c0513061688736896b0d0c07d8fc888e3194449a890f22e624da1d0c5f107410cee19d8a8088df17c45e7446199fe34046658d030106339220fcdf71a4d03be2d980ee84570704115441b858e160c28143cb8796077c16143d3888e1f9471443a1948a28c41778994865f17ec81243098d4a11ba16bc2eb15b50ac617282e313950abe407899484130bb416b89ba833b000c1dc4145855e107a05dcf2f08c23cd423340a3a2a626c41718a8680333e34051819d0032167c2ab8a1b0f3228640518605141a26340e4881b056102a62f686a2814702ec0f2800101461b040e980a904361fdc7a38867058a199a054c1d30d8202ec7a381e500023d141628f16814702ec0ef8209043603b443383091cae0bf40f98f99096a43940a280a301520efc79287d500550c2605d821b0e9203b2104c0bb06061ae47ff85a30c062cf40a24201865e269205dcf8d0412088400c898d041202ec18489d1021e286c07687b50b3e1e441658201060628645538edd1f3e1714751800d1909080605d82f504010c26104901a8177082411082fb03a602ea114c81f0e422a2205dc0f101763dbc2cf80ed05fe1ae43fd85a28413167c2b48209045201d4184433983920ac619c82b0861300644c68a1914360c0c2e28edd1f3e00348258fa10ba63eb46018c848453167c17a82f70ad2080600c8f37140e1ae42d1857b141e00344c68851141a167c1628a1b20420ce439687091cde08a4332820119f5082603a879905fd07f667c8bd90412333a077c5b10215029e18a828480333e347a680a7003215f42bc820507422b2a00ccf4d0afa029c3da8799003208140778603028903be34e82050d05029e7a6857d0aee1a6434e87990032081459e806d00e2412c0ea820f1f9e1edc07782cb0172462418181e31dba00ac1d684710699028605080a70055051687283ba81c30c5486840b79cba369c3048c72803314f41028019101600644108205134a298c1808a87041e079451690291b3a1c7c53e870b016e051452c40198d72168c10281fd041e0b142cf8f3710362d4476e81d30fae2f4c6028acb091600642b4800d01c2009c32540e1876e0ed4038848b0c2e2d440e98edd0af600342bc85770d423b4c12180e106120d347bc87f906261d72184cead1e6e162c0668f5d0172183418484c10fb630b420d40e18af2090c76983b500e2122c30b8edd0af600342c580cd0c520f4c1a68f5d01c2183436b84c109fa150a325c01510023e84412811b0c952086102882906c20c040a286bf104107f635c8f4703f920a635c8361040a3ffc0fe82fb041d20860fe820e903b0bb416b89a0857b04b415e4779903a2a62373c6b3093215a434c8676857b1de4373903108462a0c87389db03820af2197c9b3065e268a19dc9e106762a823b8c821039220a41b587310dca050c0968a9f13c22a843b88a9290531ab43548aac904326cc19d8980903f0ce419b89e8903b2a1c4d889e704ea2ab240dc47b209113e627c834e88c7283450c898d05de283450c898d1426118c5084819941a263416c8a08902f000478b47d3950e279c54c82ab154914e60e4853887a70f4c3e98434902b365c6dd8d871b6e020c6dc41fb83f609f401544f389e62162260c3df09823aca408c6b90f221882407ca3105b228a23aece950eb9053e0a7902c901b29544ce8a39148e2934177846290171b0417f911a8fc3142c7fc838c8be30b9c17082e9138110c62f887e082bf00ac0af8431024920262be8b3c8e6f308c6d78da9041e1cdc6c2441b9b16362420d8d828a8731e463b8c6908370fec20d8b7d17990e860e98f448107150c04183fb1ce20e8206cc5f501b23ad466145a98b52359a18dc35d02720c6c74444b5896a167a003c00701d91d262cf82f71ffe1d22403c037188d0f2e2f782c6810f00e474083cb010d201625c8f72900712e47ca47ff8bde0b2a3fcc5011ef218323ebc06d1ef518de19386370fad18f675085d080333e8c00c879687a718f481540e180420edc30b848b07a610d431440878072021c07046398ad615942f7428383a60d640728639014602ac3fc81bc827724ac169890e803340341418019027508ae087822a8ffb0f3c20747fb87d21f9a162c68f05891fe6315834c8fef0bcc11347f59d42175427285f68fab11b408f87d48fe7088483f83ba8ccf))) (q (q (ReplayFast.packedGroup 6 0x48c77c861f0d762884812876519f20e141044109834a00dc06f83b900aa000c03b803b02120fdc1e188050dbe17c20a0c3f919f104261ef84d30d76048a070c0032032059201bc0e11a6a00da038c57f1d4100de070835901be0bfc01b8003028243e43db807103a61c4c40980b90212410477486c31f5a133427183d721b61a8c27b84fb0576426431a4141806e000c00b814102fb40648774141834a00dc17f80e106b2037c00b8ed520823ba436183b710062a5425c83df09c60f5c86d851909ee1a8c87782bf0b7500de070817d006e036605f8712806f05041da817d076e0bfc07080df002e0af406c90411dd245d401b8a950fb62a5c54c86d51a15036615e835900760d0c03b81cf009e036420886931e7d05f60a083b5076e0bfc070835901be410477486c303ae45d454a8fad02fa1edc038871301720f7c25c880509c6436c27b84fb0d4610cc15d863482fb03848208ee91f5a0bfc06f8017057a00dc3ed817d147624c420a8a4282fb13f468582b706c6343c58284c51c45042638980b91d6e1edc2fa8479021211540ef827a821310b408483d7060a1c9a0a0ced501c3038418187990281054e0068f490de1050600b9032820701ec53386bb02821ee41eb40e18606037c24686bb09a60f64181848d05f61d2435d84d301be01ec15e87651d06326c0d681a5003a082c2f5835d002e0ee402a8103080a0e9c30a8ea10aa2195c24f82490c7e054c070871e82a70b2c683860305520c6430282291c2d05062a685510f2d00de24d8434806700cc01b803517f9040e1dc878f214e127c29140df82820c2c0818eb701be0edc00b81fb091a41047748ef107e213140a990ff02f9054e262834882830c2c1a5830b06f2037c1db8017061607ec23d806302a612348208ee91de20ca41f884c50aae24b40a085951afd05064cc8a5314a2290c8c1814082a7040c18580df076e0fc41f781530cde3b820a9c0df076e005c18581fb02063adc1f88ddd1eda054c30b8e428207037c1db81030832005c1f883ef20de1cdc6fb44198206349c08180df061607ec246904120de3ba454a82ff229a0adc87f9041098a05f64968d6682070c2c1a5830b06f2037c1db83f1057a037c1db8017061607ec001847b00c6155c2468487208241bc7748ef10cde0ca417f84b9098e10d4081892d08e2036c60f410382a6106415b8d151a3a05f42ca81030a3a388c3f0441982a60adc68e85950f3a31820a9c4c101b6054a081c59502062c521fcc609188d0d2e166837883f7340c06f83b707e207ec18580cd01be0edc1da848d208241ac4a88cfd07f20e4439e875f083234041fd8cfe85a33eb41f741fb81be0edc1f8830b01be0b44820906f1dd2123433781a501be0ed483581fb125a37346428993022e28ea168c2d106951c8614f8d0e86970af40d280df002e41bc1db83ef076a121c25c84c520d610d43ed81fb1a160d2c5828aeb1c46373237bd1511319085610a8d628ca703f472a430b802e0c2c343903282670a5468c404b8266012c08b914d0f8210dc65844c192d625a40a983d51fad11862898720869337747b6430b8bda0b4624680de858f13dc26041fb881640648068b3d08c1048e2378cf881bf048c8608ed5017a037c00b86f081bf0c2c091807b1daa0c0c81d86b50d22430405e80b921f206ec0ea8e9515c61edc00b8653007a037c0fd82c905a233e20fdc1df20aa07ec16340df86060d2423780de8ca70fc4185c01702462b8c03d83a31daa0c0c3ae830b097211bc3e9460f81fe0d0a13dc1e30e4d048e00b81a5057a048c13d803d0c1909ee0ce8123803a005c091803d00ee014c3298ed520de183c64d86bb03621d2428b83c30dbe175c34085b31d4209ec3f4460f9daa0c0c10783c30ba60c2c49a8a51147e105420f412387e20ee476a805500ee00ec2f8877119361aec0d684d30dee19a422781230c1e0bec37e84f10b662d4c2a182ca8ee341ac1f745f18e922b7c181830b19f217c4522475d8e162e547214749a1fa1aec30f84e9204a0bea39bc5130cd21c8636f856c8e3f08a467d470b8cd2390a27ec4fd188d1c1e358878c8e0b0d743f741699c1630e40b48cb28daf222c19a46d58a5e284216ec2dd10311b160288053003e083c5154687a18202f437840df9b6236ac6d780df1b4d192e1ec83a28c1b003436a90ee85bb207453182dd1349037e2c680de8c0b26bc54e847f152d13a634b868f0c3511563068712866b2a1455489af066a2a72157c80507ed08b64c98a2705b228ba104c2af04122b0416e89a8800b09cc00241238d7601543d1862109a608b41ef812288a325fc2288dc708b6376a228c45508a237221c2c385188d116636282df08b2378a260c4e90ad912d6207822c86170c2c5578daf0bfa36ca215c60704b100ce613803318e90fe601a8c08866b1ab419a4257a0ae014c82a80bd04ad0d8e602834b8a5e25cc20a8aec857b004c78d42018c0614ac15440d9896a05ec7e44017803206942cf82c50f220af42cf80d907b60f7c3c882c50ac6159c00c81a5003a080435c80170b4615ec759833b0af61ae400c801d00aa0ed43be861b08560fe40d984a4867712341dc42018b3e03641ef90410c0a1f64100859f01b20f6c2c5846f06061cda06cc791058a167c00c81a501b20af61b1900c81b3167c06c83b70273) (ReplayFast.packedGroup 6 0x453216fc45905be377c22f8dda820b029c082866687e3395c27e416d8902177409690b908d505ae0b6816a87c3375c63f844d1bc50f561ea8d4d0a1235221ecc50b0da50f5e01d90bf20ba03f42df431585760c5435140c383c23e5401580c30ff90e4e403839287a706bc26d407580ea000a1d9c6b51e750dce0d784d882db05b40b78c0086e30d641798e5304410d8e3d584fc86970cf412943499d9e09621a1c4c703310cd608f8532864737146e584451b91036606c83ba864334e42238de4852b0a54687431d84420bdc83f431b852633da18cc0710ba90c2e100830a862711b4792430b8b7613c41544305860607b411042fb84420bdc72941b383660c4c16542eba0ee048428180fd059505162cb894702890b8620283ba818f0b8435140c38186031a023c693008d067e348819e85cf267c56485e3161d02a60548474857b0af45ed4133826634da170c5270b11098e32d85b904c50b262908674853f11b402b4285850a038214bc6310a8909ee14b827b053d0af660680d71a6d0a7e6a18d4c852f35ec8058d46851706647858fd085070fbc202842884f7116c2218d70806b00d460941338266359a054c6970d3a1a7c05442579a6e359c14f8c5484332f1c10c8c1a8493154c18e8373051508d61118004844b004c886419d833a083e24683be833b08941078235033908f6490896f096225d211ac6bf0b3e0fac26980191f422f5c24383bb045b1df47a64215898a1b9a107c37908dd07f64c082d913ad07ee6e18dc10c8636f20cec1fd044a00640ce8926837b1f3c64485f3192104e63198344813729044ca84811489015e8078432800b00142ab81390d761e64103801d077e145404d87a31df21884340854b037a0de40a780572066283450b8927140e15cc16e81cb17921eca0dec81102730de423783bf000a04e40fd81bd01d907ee0a78379000a40cc4938dab07d22f22002c14f000a1aec1098a1306f2167c3cc903301360b744c68dad08fe2842002c3bf03f6001407641fb8b3e0de4819814f06f211bc0fd42099dae1bc2103c3eb222d07ee2cf8dad1b5e36c46d5858d14a21bec4cc41e78d6a19bc26941d98d7e3a920dec1d509aa0f9c1df41a59cba33ea0cecbc90e4a36aa0c4c5ef0591061e2a18f2482ff0724559417d8bce05f203cc07905ce0ba44d8417d8bca090a0aec29119ed04de0fd86f68247044c205410986420c8c118862a820f2b945614103882a13aa080c483132d039e2d48d1881cb35742248d66810731ac6318c950106325a070c43d0b69037e2c389f481b339ac7924087831205fc0de408587ce136200bc01907c21bc2001c0030f32005a036c58d1905013e0c38e8a802f005c0d28003061a0342002c3e70745000e001800505fe0de2002c04f003201b4002846f002e0394073800305fe00e421d86f1001a415c12b8f1909be021427284ef09e214a40838101047a03340ae80871e26347a043c43b1e32018c1948439066a1ef429f8d52809f000c17f804f06b2069400b80871e0a0342027c04f00d902861498da280db11bc00182ff19f1012e3908c468007005c01c80a101b2038403680df002e038407280e700da0064006800306ba00e4031846f0de210ec0028f4909be02140fc877f009604c40de823502ba354c36b40e186ba038402740d98142005c01c80d900da048c06fd11b0d6e0dc434885830505036605080d9024502861ae83030142038400c80df013e214412f888881c3005c01c81a5057a021c0688faf0c190286181835d002e036403680e701ca038473a84f50316051c05040e18606036406f84ed03c613fc27e8f910ba1037e1818ee906060364036801700723e4414140d9802e0d740438ee8819b04dc23a83b508f102ee74183b516b1013e00b803900ee014c02790331cc624e205cc0bb08ce117c1e9409b8d761212025c31b03b100f6289809d0caa15b201bc6390caa0034351402d98ea110c63d401f98e236cc14b8da2802f005c1db8017003e192c06f401f806e00f400bc02d009600dc00f80171a4e3ca410a807994320bac4c6401780f200dc001801f002e02e450b809b0ec502e603c804b005a3adc01b87130172036400f90ff20aa3db421782b709ca13bc27881e7023e1272016c037000601e400f801702fa3504001809b005a43fa04dcd63182629ec38a8d4e805b0af485f850f034a014c03b802d07221cfc3d38d631aca29ec62a8e9b0a76042203cc04b01be01461ef90408097012c01b801f0006085423785f91a82358c6098d4f0a16418c01a8b90809700dc00f80df002e349c18182fb06ba014430b804b019a350460983d5006a0e443a286d9013601e4081404b891641bc0254051833a00de681801f806e081c028801f01c200f601e8017034a0af43064207803e00dc00b820706f21a1a103c01f01c200f401b80df002e01dc1db80531a56081c1ed8e051266036c1ec8c2f20de290c2298bfe80a30de43cc846e803f007c07080df076e192a00fc03719f20de40708037076600f403b8053041e013c02883b7002e11bc36287a3003e104411684150275038601b837901c104260f3879c81c3038408480170d0d042600b903301c30384246810881c33b540ce80e10f3204220fdc2e705c22692084c0370245038600b810901c20af401b80df0772015420280770076)) (q (ReplayFast.packedGroup 6 0xd1c8b08f5b036609543488250820f00346ee82c706b20bcc82086c30bee3eb425c83df0d4610cc20580a7229a041c0cb40338ad2174c02780371e9a15e400682c50f221afc2c5821b040a3d6c12183d702620d3c82083eb006633f4665868d1a1504c6774871e823710dc6e7813114bd016635c80588203061c02340df9996440468540d98ace090c2fd81a4806f013c01b80d900bf0efc24583bb05ee088418e908102f6017c06f87ae81b300dc02782f902360d1c1ad83bf09160eec17b8221063a03640808f25079e09343e3411b8236013c01b83bb077e122c30886190c2e0bdc17c8221063a0364080908100be3c9406f83df079a092414f829504f6319a0b6c4f70b621c9c05481ad1d0d00de1df816d0236390c330866b0e16144c00e8f67208213642ea9009023e3b2c0d581b10b6200dc7898f1114ea33ea0b6c11b009e05b40ca818783ce3b54571834e82db046c0278487008e05b476581871ece1ad433784d9035e047c0d983f1044106ce006873322c1061e08d804f090e011c0b6834f1eb61a3c0e884c71bba3b2c1a3834f02b20d741dd8729075e40540c3900d129a182a0c3c1ed1fd105b6820866f02d905ee1dd87df0fe505b66ee82c705e617dc110810107761fcc06c824d03b60f3c792415b801a45841af86a281b31fcc06c8220826b0d1c142411b809e08841dd83bf00be1142057c01d0056105c057404f8006083c027409388b6110c6ec408782f6046a027c087009e19ac7748302809f013c72180878006013c04380470da20c0a043c3bf090e013c023830306da0bfc043869d07760b1c6ee809302b60b2c09a80df13160fe488782d082b71a8415c912514d21ca420489f481273d0c24b8200810f013c023830306da0dbc17f83bb073637741df82cd010e2b2c24384d9095612e40d9892d02d9021e1dd84870c0608047678090809f00740278513010e15f42fd85b300060eec30182ff0d3a1c9c16581350ef9021e02784990ba5013e2b4804e80bb275412e89d080b31df42d1404f80060eec1df830306b21b040c381cf05521e441628f9f013a15ec2be800d0c062b2c027877d08da28443ed8fad221e05ec83b84a4809f017402c8729010e013c0ad809307dd0aa61818faf030d05b64c6816d143106ce496899d14aa291c526874d149d05b650986a502d9061e181904106060d6417f83bf077600742b1856707be17bc243818703ae3ba41a681b30e5211420cfd149152d04060cf82a90775026e080809a87f30fe427e449b97ee30f406a8dd2890b149c101447d8762103223cc4791b7e147c6c34479806636fc7e98db48143369c0508c7088e312b4491429599ee0a5467d42a985521fca228cf4d090e1df2066d07720ba0332216cdd70892378a10bc217179506761dd8603033910ae4e189c9082a245a214caed12e6105458244178d96042a103c48d040d09ce139842a881f0bbc2e742638a8e098a1d3c6bb0425092e0da824a849f153c127432b83c61b3a180c1e10f490b7e34887f485171a3c2ac400b888a002a0d0c32b034104a6240871a808f020c76a828b07ca1454023819507b60e640418003000a155c180903309a62b8c1e184d50d221a3c6ee82c7204e06ac0d681af064a04a41de840f047e180c16f907305950a2e041819500060efa0cac3a7032a0f6c28a83350106155c08f80471daa0f0c26a8ddd058e15b481381ab035e164c7d5840f22c20b7c11f419581063b541d3833501060a2c22984d30786135434981af04b24584228819485170e9c04183bf00e60a2a1d3c3350106438a1a1cf570c623fc4834433581063b541f2808315c61314114833503290a2e14d90731ca907ce14d85d91ca906961da8470833f0eec2958220832f2a2c4a18415152d05be6dd8c2902de3742023c0470dd5023612c808d036a3c4a041cee90105055608f829a8107020c18190330349020e7748082816f299454d8a9903ee277a041c01d016e14541f283e9076e0ec41ed81551d960d740cb80830aca011c0cf86b50e0a14840fa852c8107409c08f822901c2095c2168e570105065e0e883431cb239d47794155885e02da05cc6cb032d02de243801d016e3b2c05c84c51eca15942b58047033e1ad420b8f67035a1c14319862d0a4207d481f8289004208941d340b9890e02dc765801d0172047c0e884c71eb61a440f9803f1d1e0bac72d815483e70b1c730828b1e160b2c0aac1ed22c2099205cc01d090e02dc76582c702aa07cc0708437017206520f9c01d090e02dc76582c702aa12e42198107032b08a46338cfa82ab07442638f5b06861ce40ca8691015a05540ac86cb051207cc16540b7885213147b280470d6a105c7b381b100ae047c05c8c67016d10a6163829b023e07442638429007e194c0904429851639521d3c429074e0eec238c21b0a5909961ee8cfa82d7275413289e482d305ac0b44467876a089a22ccdfd1be11156006808d22c108fe11f894288a7086c1df424984921a8a11fca8b14fe2a5c5b3823e882f1ad425d8416849f093c8c4444d83da31ba14dc44d05361bfc626429b85360a64630444d8ec2348a21ecd271ace0a6c69b443b8006053a21cc7e3064910be1db822682030404525847f1335040623e8100885b0af43284373881610343498372883330dc06b8bf487f32d8c1b18d1d0fd6) (ReplayFast.packedGroup 6 0x276c357815113a2009416682f704b6401c27585990f66275c39a806500ce141c2a0812b0eb606a4864814d0045068e2448ed4827b049c4f38825010212242f486bb16ee2d7c282822f0b36113c0d681b10c2a098c795828a824f04f44f286bf090e40ec48e81c70102093409388251daa136c26989db035a06c425586ad05de0dac398872f0f761eb41e184b90346277c4f489e30bb60b6c2e184750d462764123900f06a218ec2ab8021044a257415741a39daa276c17781a2849b121c1d2875107a6104209ec13d13ae177c093913313b60bbc0bf87310f76121c0d1c3c313d21f0c4ef413d824e44cc4ed82ef02fe1cd43ad87310ede121c8ba8bf31d060e6c4ee84212192247481d86b5074627a425589df090629b2093c48701023d3476a80e393ca276c08a826d04d2247409789d0817f0b343c440818d2615bc4c080bf13ba1344040813d13ca1aac4ef824d13d2097448e903b090e038c4f084ab024e1774313842320621dd43bb87870f2a068c75d425d827a27940408981017e27742b780b5082a09ec4f0848704ba3b541cd89db0546100213dc981010204f414a89e4849b277c26280e2827b277c07184b913c613144c080e3095602042be89d506ae02fc4ee84d10ade27a435285c30c4e04f44ed81d7214227842ee8423207904f64f48019123a071c1b082ef04520c22071c08113020034349904109a6276c243840f13c102064c0869d104a279c071848d0aee15e411780811a6a12ac2e0870d13b627a46978627024f12e44f140e393ca279c3498981091a1e6487e891d017e277420a80e313c2277c23f84d3097238344f184231c6d038e23289e713021e6448e80bf13ba02d44f28415038e1a7401282cd091a00342b7824d024e274417c89db0d5e124c3d980e30e6a141c3ad84010f8a4192093c0b5082a071c166856f00d21e0436e86db0dca1d5c200839b1dca049c601813c849b02fc4ee869d004a0b343cc891d091a27942cc824c817f09ec05f424d9daa276a05fc9810af627944f0800d050a279c3558295123a02fc4ef840f13b61c5c4e8852f05e20e241cd824d08190a560e38266850b27844c0800d091a288425c89e313be108c23f8dd51c1a43f213dc3a504b9099e35582518dc6277a126c25113ce0f344f18405001a26044ef825d13c2108c207903113b61dd482087870956131412689e884bb1a4c34e848712b50946202848d21662882126c3c1079a278c313849484932794116c0191239082e7b8820e840f000c07684c3040e074c1ac8719036a082c823811e81e3000c078420f800603b2105d0b500063af2103c03f007603b200ac015004e0482100c0212019079e10d800283b706ac25341a584ce2742082c6b5098a15ac16440e18156047a02dcf710156047c02d407b801a13f202fc2ad032d016e07680ab00f6038402d810500bd038602d80e100f504161f483e70cf103861108ee11cae038202dc05b00f640dc1a286330d62017c1f48ab480b70884433807b00b60bcc15b82bf068a13e43198089127a1ad4351405b90ce088403d82fd03a63b1c1b8852910ce07541d98ed700b6197a03dc1a5020a01ec0e982f306ee3b1c75c822110ce1a3c848824b064901ee0d281db044201ec72b41db83b60bdc76541db929a0692082c1a5069e088415b81d31d8e04120d2c0e1034a0bcc1a741a5869e0dbc76387f307ce3cea060c0c11aa1065e24383ae820b0dbc082419587fe2a120c3cc8b1bba0dfa08ac11513b502ee71f80ba82f70034639416d8c8e19246f341539bc219146f141398032457a047c08f194904c635a8672823700640a94115822a2792083c2df0d4504060a3843881bf19c409c867881b329f44ee832d14e5033627283c8817729c419889da816f1a5c347803c815f02bc6be850d1afd02be28485071b01016615d8622806700740278037043600cc02c80af016e02ec1dc83ab08c2159438640bb8a26390c80485d50cd619840b640b7815e00cc05b85e90d76186a05bc059020202be243803280b300cc027803700e6086c102801d0f2201640668487015e144c05b80bb0d7204342d883848177144c83585d51a0e33f42d88e4e816f013c102803704360164019801d0f2201cc0668487015e162c05b85f91a1613743d0874303d233f205bc5690ba502be057858b15be33f406f87a10e860e4a057c38319f901660278037001a086c01984311f3e01ac17e80bb0e4e16f41214033809e00dc10d8205006617e417c8059015e0ee405b82070416061c08f83c3045211e2057c48d00650166019804f006e01bc02c83b90c2e01ac0068791058a162c17b85f90436007406c83d709fa33f46658d0b1d5a147c3ed87e0806700dc01983b5015e041c7218100820f1ad426986690cde0cd205bc00d22c211543c98348815f00dc019804f00de08b2019c04f006e086c1dc8033015e144c721866b0cc219a48048ee90baa3b2c2d6831e815f00cc02780370772086c102808307aa02bc7b386b50cde410426c81af1d960a9c0d9875519fa332c1c6873b1cd2013467f40af809e00dc1dc8033010611ec1638107015e0bcc8208fad098e12e421987db016e26a2057c07300de086c00e834f1d960d1c7ad84c703a21a44175811b0e460294332850304fa02ba083c033009e00dc1dc808304360034083834f1d96)))) (q (q (ReplayFast.packedGroup 6 0x8421a8f67083a3c242a582391cd61dac82086b51f4605f402b888b01b200dc20a8150806f3d9c71f803680af0af40f080e30ca205ea022c3450ce901065a7804118c2111c6b84041888a117c62b40378f3e245200fcf65035a131482086b501d212342b58f671f4605f42a581e100820f6c01b83bb0a460c0402287cd0b7a007c80740458ad63e8c35a804107b60eec291830107c602547b281ad035613147b38161094a0a0c1d485b7023e042c02280c280833d940d784c520821ad4074848d0ad63d9c7d1817d0a9601041f7847d00ae08ec20e831922c2066433a405781d213140be804107de0ec41cc8f65035e06b48208487091a11ec0f0823100ae00ac03081ef20660c0c03f846280af131407483431eca06b40d586b5090e12342b58f671f46047c02f8f13021619ac03d805680bf05f418882810baa020a020cf67202202240208bd71cd6017c1dd401f801a0f2c08f801e81d30f0c07441a1860a0bf2074c0e9204d05f60be80751dad066618884fc830f0fac105417f8ed62fa20bed011041505b63688eec82d7081400141699ac6142c6a04153a18e3c240c383f280cb0664032415182d2008a0a6c1b5035e064a0a5c1fb02da054a0a1c14308b2380a0a1c1431bf611246f741439bfa11146f6413f8d221a5c34e80e2810b021409ec09906f9021634a81b10109049e35086950b45005e842835d06b20b7400081e506be0d6400b8b8882370fa401940f58816093c206408781f6021a079c05b060503a628a83be818b144c15986eb0c2a390a00bc0171271012e0258cfa809f040c0068ddd01ea43bc81980e90cf603cc12a81af018a3b04001804f1c86053c5ad836300f31b0c7ad811e809f03d48779033001a03a433d80f30006249c50b8edf141e105450d81af1d823fd403c8e430b8a126c6fc83e9009d03a600182c71bba0c0428a80f5206603a4027814e81eb000c07680f51dae404207ac00301da03d408d41158156083a074c0e9020700347cf40e99436003450b82c701d2040c49390ef0cf63b7c07981af141e3b0420a8a19200617146b34103800603b407ac3eb208103a607a81d300063b1c2a5901101d103d66ee82c706021454027837881c71a8c1c38fc10ab503264d482b105ad02fe0f280010cb23f0406340b385fa003c181401f9372007a049c323012610b2040c21f000501fe102843a80cf185c804406584de008a031c227000901760a58efe809315f4375402380462602012c0bd01e1008e011891d1f22008c48e87990ba60092011c023004a0204024806300ba2792031c6c306b23a841e885d480bb049c024cd350047276c0d2802313c200942e0805d017e279c3cc891d0d76038c4ea8081091a0124249825b13ca1aa4117859b0cd227a2024c02313c200942e0805d13b602fc4f3848d034601240d281c9025a1cc437287771ed211ac031839b077901260d280e313aa008c4f080250b82017405f89e70f32247405981c906ae04b42678827104619fc34485e10bc6096c39887350e5a1b940d487090f62091403f8151039204b43c58f6901ea019403480670d92012205fc1c909021774177842480bb038c4ea805d13b60454130822c80bb038c02e81d70d863ba475f82f9017d01764ea89d100ba097c12440bf804a1b0c1ac802301020bcc2e98659020d00960718081019224740128f4d02d50096064891d038e008c4f0802513ce277c20789db020602fc13389e48207008c4f089df004a279c064891d038e11fc096810313c6108c818877b0dd2300c09f4103804627844ef802513ce103c29889da819300944f380c913be300c08f85c71909032600c89e503aa038c4ea811504be0d643618ebf13a201d402d4025804a04f4081848d0191040e35d80810b45032616680e30206008c4f089df08fe04b44f2814305f2276c60180c882872744034800317e104f6246861e826318740be859a820727540b5826100ba442c4ed40e380462784040813d13b6040c7a680e3081e277a081c1d90286053448e813d13b6008c4f0882513ce1aec24681fd05ee275c0818fff13ca038c0bf87310e3a3f7c13b81a1127613a430d89d9049a04c41948246826308cc09886810a2a00da126c02313c2279c09e8fff01c6276c11482478a72277a0d0c13d0286279c7ff89db13ca1abc01189e103fa0bdc4eb81c906be02042e086150c4a06844ec863313d234bc2558a208207276c040806304363d347f489e501c62774357810283fb279c24681d9004627844ef8c03023e11fc64641d9827a276c0d2c2cd05de07f401489e68287053448e89d100d204f44ed82ed034a072401189e1025a068c2d2814313ca1b8437287730e620dac33f86ad08d6279c1cd848d077208bc1f281d88347008c4f0815188fe277a0a6c13d13b6008c4f0801913ca1abc09789d105da09a40bf87310f761e643a089e6827b02040eb86c31a6a04f448e80bd1dd2096433d8ebf012204bc17f413da00a279469a812793ce1aac01189e1038e0942012c7991239008e09389e709123b5409e89e5104a049c4f380810d7617a4011835f0d461af44f486a70c4a1e6448e824d13ba105405a81c70912276c071815113a2321c30d81fd0b82124c2518d2e804704f44f2812713ce1e6448e8081049a277420a8571016a13440e385e9104e27540b583570346) (q (ReplayFast.packedGroup 6 0x83c54a819118c20444011404f9ec206ea004c009072a06ea004c1bb001a34d4034804f155201641a0833f1556008c17485c50d4a02c41b789af0456043c0e08aa3213e3ac40048a9c80b33ba40dd404f837634d400680990c9e0bfc02780590f05013e00681bb0d82013a04cc1bb0d8200341a0804e80d30264011806903761b040068f67009f013c2d04069837602640118f671a6a2aa455586a501620b3408a894901d6000c4d78069038e04a454e8aa9152e174c241848717f103ae7b38aab1a6a39e2058c3790375026604c8103037502664d780991292070c53b8149037634d47fa90ef02ce0bc40348ae1151e02d453b8353001a3ba476a904108f604b40b790668133000c076809903763ba419486c3003226bc0e08a7702920d4c0e98167001a03c479d80b1095603ac096c12b025a29ac54e85f503520d320ddc1bb0006006410441bba06609c449c41b997b243845e54199842e31720c4ca91134e0bbc53e4175825a426a075c17501d5027e2c085850482027c38087dd0a2601220adca3b145e28fc4c9840f1479055e27885af0f96080a056cc611a420a3c3f64017815a029400b40bf83962c9a00bc01300550016331866d1e7619ac02089b50b663d9c11282870cc619640f18005002e17341974017800a16cc76985d4800b3d9c0ab822517ae0d04188866d03c6394402080051dbe3d648b08967005a005c05f81b9044102fe06c8a10802f01043368f6702ae089418880051dbe062427285b3050e2f5c0f182b703fe06e41134005831217340208f6702ae089472885b3050e2f5c1a08311013219b433186590652078c0cc82b7058202fc7ec815b037200140a781d7005a0c4c00b41b9878e0fb20ccc5cd044a39442d9828706820c4404c866d0cc60ca406c819902ca09540dc85f522c2087c6e7802d03ad0666112869d128a0d2c1298039036e08843414189808216cc7b38225050e2f5c33686630cb2078c2ea90250c9a0fb41e387e682af3d9c2d9822505110046008815682f7087c1138053090903ae07586f882df03ac36641658cc61964085415f99f60c6c623402d864200b469c41258d1e1acc87a40ef8a2619842b2817d0a01031e05b86eb02f6390a059c3e50065028603a901a804b028452d81d50049029e23d8ba4814304bc52d4095866e008a033c7dd0331018652d8a7f03a601d4762404180820e5c7c88f67098a1ad4030856909b206ac25082151cfa34ec04a81251f2a031a030c3c300820e5c0308067076e185c7c8801d1ece3d8435a83991eca0ec40d581ad035e029c08f8fc11d960c0c05980ef0ffe07b401590eb00e1018605080611eca06ac04ac0411ece3d840538ef50689018603083b70785018602080a10cb20e5c7c8801d0d6a0f0c07180a107860594020866b072e3e4400e8f67098a093c1cc8f65076215840d6806101860fcc7ca8555012a057c139416582ca093c49e8769012a11f20b2c6b500821964293866b072e3e447b384c502a63c84063c3990ac20fca050c4c50d6a028406386770c5e18cc8638f0907e5031e26286b5003e0edc26940a1872e3e4400e8f67098a3d8435a80a1018e19dc2b283e909a613641db81ad035e008c10e820d0312020c0b7892705ba2f22063c0a11f223d9c2628f610d3218cc318825522c2008c10f807f1422282c5068a15065a06ea050c0411f2200747b384c51ec21ad406386770a4e159407a870d02a616cc08f80a3001a0282063c62d014f01041cb84a10ba9025e1f081d918f611146304083801a19ec8b04041812e3d9c2628f610d6a3d9426981ab076e121c0208437052e19d4338801f09f101067b38083023e131402040978eb21262041c3971f2200747b384c51ec21ad4053856507b60fa42b484d309b206ac0d681af02ca18e41cc84a108fa0ec41db8083003e19741a28097075a031c38741658d6a131405384d30ad23d847c884a11d9603246338cf8814f13147b086b50cf219c40b280a703c2128406482fd0fd907867b3811e82cb131435a83971f22007432090c51e5a19c47b0859d0942134c1d8852d03f207d40b285ec818f1c1406385250ed2181c13f863683b30f84223845f1bb1075e51d8a4314621a2c49841bb895e36f209fc11f18990006000813e81e7000407940e38002038a062c0010189016e000805a820f000408341b980020c52063c001018d017e000805e836b00041fe40b7800202da038c00100e106c6000863c8353000432f41a580021e5a0d1c0010ea50666000857482fb0004291417b80020e1a04ec0010139054e0008ea082a30004809413d80021802093c0011ce9042e00086a28213373c000857f201d03d6000844a81d307048b34013802609f420d40d9840a000c56540c3a032155407a40b9851a0a6462440179f660eea000c12716aa02e400081e503721a7c1af8359002e088480b8075076e11dc489895316e611fc4aa40b996aa04f434d86950d3e0d6409381bb02b5026e23690aa80ef01d403b40899e12155421f87d0810b08f449284af12f90176257805c80f70604042855c80bf0bec113405781362032022c01505d500f60a380b8806f051c084401f8d6a03a47d1817d091a007c34b803d0cba020a00fcf650356131482086b501d2121c2b58f6702fa152c0f08557003e08e478481531cd6011411f82a120d2) (ReplayFast.packedGroup 6 0x1ad40858633068a0202067c00900ba00f41798a85014e02544d780bf869e0202053c029153a017e2438ae28053002402e803d05e62a144d781c900522aa42ee8481019d00f60148aa906f22a1402f9161007a072405380bf153a1774067c1770422043a05fc02915520de454282e5014e121c69540a786f2017c8b0803d0052339a02fc02915520174004844d153a017c24089ae80bf002402e81ed001a09640db82c306f22a14076894903963f6c34b85db1fb23fb40148aa905ca08445558f67012a3c0405f85c1020900a6004805d05ee00a202ec0d51ece01747748a85135e0254040405d81aa3d9c011805f059a29ac004805d150a0c5c1a089af155229dc06780e9014e252202ec32901aa3d9c01186b500be0b340068361038a0d14319810b022612ac25d8a97154604640b986ed0dde1e14397836714ae19f4554805d12ad044e1b0805f05fa00340d2911681ab044c06a805f14420bf2089c0d5155629ac00484d7062e3ba423d89af155207dc0d3912a81ab2aac535800901aa044c54283171dd22aa419f81a714ed044e55580d5097a2a8c3138a97135e12ac2e48d2e81ab26bc5558023022603544a4805f0f320bf2089ca6b00120c5c55480fb83d62a5a06ac02314d6017c4d7812b09562aac1668a850d52447439886e502e20354220405f935e0de45428a6b05b2044c0118a970222312c02f8e67023a03e407d811508f612342438275153a0b9c555846902c241c208aca971a56120c302838f1551044e1bc8a8514d626bc16c811502262aa208ac379150a3d9c55589af20421cc43dd82d90bbe1f0c54b4113874e12343028d2a821f008c7b38aaa820b19cc04c8674815b45546934045808a0ee41dd802b008a034c1dd800307be0f8c056806f00e6007420881af0e464064820916101e30d3c03240ad808a00cc05640d3808a00cc1dc83bb0056102c056c00d0281023e3f68105015901161ed83e506e5008602e8685004100fe069818d1f9a0c347b3855f007e03c4747818b031a3d6c34886c31cb60c0c17e83dd008a07b4047835502962aaa078c18b031a05e4823811a81bf1c0407840b1823e19446268095127d02267b080de80f717fc6b340718cc202c2010c47f02e9004e0108012807b03b409c401b8032006a01dc0710a0100ae08f8f670076043c83b90bf1d1e00ac07c807b2162044c2308e548057000c01d83b7021e087c02983b50112007401580fb01f20cac7b3811308c204543d48767061e092c19390f507ba00f208acf67003a014c230803b005603ec19583b520ba043c1db8047031e3d9c1bc8f5b068e1a3c30580c30949044e00d8f4c8113007401581270656047c7b38183030a073c1f7808908260f747d0803d807a33ea087c3b700650416148829d1891040e24680628203121c031408d87ca02a201ec08d058e1184080803d023d04068b0800900be39540f980fd067a06ca01ec05f212a0744263811b007902362b2856b1ece4584004800d00be051c839808d03e214040d1810481eb33e40ae8d0e80f314f48b0405f80f200ec07a805f0202123400681a11e9a4582080c03b0012088407a804308a5017e07a8009007600fc5b580ed00b6047c0e68f670952017c2e940f58076089c0044035806a3502078c6b90261006e2be857b003500968a5802481db04bc00440e9821e04ac2ef82791eee03a2075c307222103860048d0281b33134691828f1a2500162d980050bad02f608f8f670abd02ce33580bd0b9602ca05ec56b0aca007408985010336013a059c66906e60f6c7b38033010a00cc82740b182a603d2027c655009d02a6054803300863a3c05480330a2a02c415986eb204e031403181a5008e410487a40b181523f3401840a981c2082a04ec7d7032d0266265866f0cd20552048d14b023e312a042c11f2296028c6254081a1f604fa034c1db1f49018e571806300d2020426986b50061020603480b300c7018c77d80691e9a08bc0d685790aee1a641388f550d7e00742b3824307ca0efc85380030152109c0bd4063878601a457180630c3e0de402c406380c608d404080638786018c0298085058e024435d90028123115c2a485130dd6134c26d81b507ca06bc72184b5077102162898069003a1e447a68efb0d7e09c404e85fb0dea06b42d983ca80d3061c1d14049847a02142598470806300cc1f290411442016401983e514424104024806107b6145400e822f0ac61afc7d28f4d076e0ec4243810d035615e41bf80310472080421a87c90ba618a2018c34f020205146dd8dbf1b6e365c6dc803117dd0126019851500923d3402c406180660f94820803307ca288429e80599c860d3c023404b809642ec0af404f8cc2042a018c03107f60ccc3a54025823e3182004c1bb1a6a06ec00683791dd2009402c800900c21db2004c0250012013c135891080c33d2405e809105fd01668a38008804b0164004804f0b1600947fa85c7033d00960018009009e097c012811703763ba47468fad03310166004804f04be162c0dd836100b201840cf4059809e06ec7748379001a045c02c85d305fe036415f816480b3318403c81ba809f06ec1bc82cd1dd2002450c86ab009e286c4c68a110b86016449381c70ba6045c84f8c6114263eb489140599432013c50d8a110b8626340dd8ee906f21b0c1038e8d2076))) (q (q (ReplayFast.packedGroup 6 0x11400e8456805b3d9c040809f169a00b404d802e80f7024c5a68b81013e3f1200dc01b001101d600c8460807b0a9401e8c8080db358c03d8d26807f04cc12b80fd007d00f60368d02803b007401e4015802a01d2053c01501a5011600a8044814300542154017803a005a04fc0150de5027600a8fe4810700540414099803a03ba04ac01d01c5023600a81b2810b00542144047802a011a040c015044901f600a85aa80f300546334073802a246a037c01501a101ae00e813c80d300544984061802a25d2012c01512bd007600e801581423e4400a806100d23b547468a950f320092034cee9002b1e6403085d300290186105879906f202ac042405988ba0322027c02b142d00ee2c68037804200ae00c859e800f001c015402f8206001c05980050aca00bc1dd807300de033433581470caa3d9c33486610032003c280803b0b66047c01b904101760362025c74f1a9d00be00183ba803300140078019000609c40ce40198032003c23380628033006400283bb077200ac2b48567001e1afc1bc81031eb614f4025400580c600bc1f283db0009006e0078226800b001c0278fcd000e013c2b48007009e14541db86bf001e0de408183e51f4a06b4002801b0206003c28d81b1217600341e589b917d901261fd8188800b0ec4003810307ca0184080804f001e0de438883b707d2016402480d701ba0014046842f02b500161f483b1000e003c1bc800504521c0a030c007009e0b14034405980b2001c1f483b7001e0de41148419016101660038005809e01640078063000a037c00dc04f07621c441db83e9001e089c0a78009143201f460480d7125e24c47248936800b1454002801a80b315a4027c04107320f941f48059020641040e88e43008e013c86e814d203a0d1a02cc3e50206410402c404f9d1e006e007801b009e023c030809501b1013e00d804f03c21182027c3e5003614540078e552082010481382b321e9006e1c5800f0036013c00084be809f003c72f404380c2036200dc00f0036395432785690ba61bf4035808100660034132401b809e14dc3c882c50032007428a800f003603d42df8629001204347cf821f024a0c040f880788037010c33585d30242047c035801b02a1013e1f4800f00c2013c06c40618172312c1498d10809f003c0478791003219ac2e984a90d7201ac3d1808120b600342178cc7009e053c67c806101ae04ea043c0ff02110206007809e805f003c043400b801a340a000cd41001602040008d5f023e062c0f383b1001e2f846098d4f1ac635940178d02810f340c2178008800335040058099073a02b40ef80430a2e0014000809d0c26047c779808720ee42540c18f6701f2106c0ab85d6813b01042e940998102357a04bc22714310256849866b058d002e040800a812329ec681408188f63eb4871811e801735040058d5f01020edc11180e08103003c0408e3b1c7a02446814081817a359a005cd41012a14dc00785c100860e740408fad023e04840b381511a32039c6b18cd71aba35940578d610a3e0e0422286430016355404c848f012e0ad46764097812e3e5204cc4b701ed025e20380c2812b35041ce85c1015902462cf802680fb0edc03e800f037101f604883e507b6003c1d88bd917ce2f745f08bdf17d62f942ff85090a3a01f41fd85350f361b1c3a3839f078a1194247849117022f8a048c3e9178d023610c8c0a807f00fc728406782823a8c07a406198420a3c5fe403389ee16bc2d98a8c80630264007c00f1f42019c018803305f20172019c00f012201ac0198031011a006428a806100970d3c0254091806600c404683e9001a0f94078408183ba3462007c007001e00c60208032801f0314019804107ca410416383e9003a019c0548063076e0ec41cc803103a2064c0a6872302b2003c09a40318066010401840778652017c33a407580c61234023406780c6123401983e520820c0a02fc0bb0c6608a202ec5d3004b03ac012405b807201da027c00917a900f627384f70a92048a019c0070065009e2c78028802b01d4079400780ea001c01e8226800f017401e80750ad6159402d8007019608dc383806710f6013a003c05b0d6200f410981870012001c01384ff028e00542798dcf0cd6025a003c6b10aca15ac01e807500321c1c03380b702fa001a02dcf67007a1adc042803d9f2201d401e805b00bb061c02e80091a11017600c84ab1bba01d403181d51e76082c34983e307d20dd404e83ba807b00f433483b2807b0064062402180be2aac01e8aa9061a34d45108023032a2a1425c8021154500f602f8aab135e00f454e805d150a1b0c8208f5b095612e454b80231546044421185c30991017601e8a9d135e00a402e405f935e00f454e802909423d845548a8500bb103c54b40218d5200a44d781c106d21cd439587310eee00f454e8021152d00f64d7805f007a01740ca80be80bb00f4555837900ba0bd455485c50ba6009202eca6b00ba34d4554405d807a2aac07d8022807b008c0148a97007a29ac16980911ec22a1417e82ab091211cc551403d807a02547b08a84807b3d8404085f5152e1ad401181c100522a141a282e306ca18cc155873502162a8c3ad856f02c6322c1e08f9112923fac54780b508060e6c8ba4029801a002402e803d05e626bc5428029153a17d40538095019e) (ReplayFast.packedGroup 5 0xc67f8d0106f20122002c0170b2a000c1db8cfd003e33e408183df000a01446848059188d005e00183b5076e005c60d8d2d1ac6342c19d80db06f201ca00bcd63076a005c04580a521d6030404f8023134e34cc62e4017800634b46b183b500de3d9c0128d7d07c6040c00b8f9701820622012cd630b22342a00fc595003d00766a08a7b0096358a001c00302d6003c1db821b003a35046818a7b0002358c66b80350d190076007801d001e005200ec02b1a19002e289800b0b0e0252000c0010005006e6b1851d1fa60e4439d8e6905aa0132000c025003635041da801d040a353c0008d631a061d3c0178a7a804b018c6b28d63004e340a00ecac70716340c6b183b9000a009c6b2400180020074048800f083d00066b380010a2200a40128d5f005a016c0318d651ac617f4102838d07b21cfc27087a71d36340a016c001004a00b46ae8d5f0052359c288805300aa335c6a783f5059d00b607f860f030205e4052806a804b00e4012905d1ab900960028d670b4e0ed46b28d631a9e00a4000837b0a3a07a439d80252112027467640298002359c22d80e512da3582000c001004b00fc21e401d804a340a00dc3b70031001e35a8088800b001c0024019800a004c00aca7b0049004e0098045044d004e022807f000a3434681804f0b1a342a002c00f0206040400d814f044e0074009800500ea019c00a400587d6001400783791ece15ac01689d3148228c40bb89948027040c00d8019002619ac7b38031023e019200cc00f06f2040c080801b1a06053c1138047003a00141dd8d0f0b86015c7b386b50ad600c400c809300f62d341858028808f01a41d08bc8808b003c01dcd0d1a0600ae01d8d0a805300ac04340278056009a012c02b005100460158010804300ac445401f8b1a343200ec14f012d006600c801e802f006400e40138032390a008c08d0011002e081804300320b1c37e800b001e011c1bc834e80170c340218019058e1bf4005800500c611ec00780470026004400c8557010a02840308f9706720092009c0430032002c031847b0026021401084871f2e10545738ad314f22bba009c01900860b1c37e8047000a018c0078011890e3e5c2638f5b03a20d1c348868f02b201144dc846f00263e9c00b8dcf00221292022c1bd1e2a050a021cf67023e3d940d78043001e05b400c808f053601e404181408087003c7b380630cd6195408f80430b66011203cc66f062201040bf401580320052022c099005d002e04d800b00c60064007848d1a060de403e80790146171c6fc400b80c601140058070805f144c01780448137003c10f80e0808b006428980c6803b)) (q (ReplayFast.packedGroup 3 0x410400180071a6a00060008009006e04dc67c800f1a16007c0704001800a00040318014800b011400280630075001e263805c8003000400c40058002089a001c3c3090e0104262804307ee0fb404580051eca06bc0d583c31ece3d8435a8007010201bc25086592156000c17081070022004a002c3c3098a3d8435a8f67023e0014626800b1f6200f4010400b894215ac03b80bb00be002c01985d4800b3d9c8a540039f8206fc2e9400182d600dc00183b5076e005c0028d410002353c693803502d214747e9806d0036335c681801d001a01c403a4005802e007c00b8595000633e400283b5005e029c08180170b2a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26058 : (runProg 6 (evenMask 217) (s26058,get4 s26058 0) p26058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h26 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R Z5175 u106 106),Z967,Z967⟩,⟨Z2002,(R Z6894 u104 104),Z2002,Z2002⟩,⟨Z3087,(R Z7682 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4292 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1280,(R (R Z5367 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2252,(R (R Z7092 u88 88) u116 116),Z2252,Z2252⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z446 65),Z4708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1445 u76 76),(R Z5840 u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2539 113),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3498⟩,⟨⟨Z708,(R (R (R Z4905 u22 22) u76 76) u86 86),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6230 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),(R (R Z7292 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5219,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2083,(R Z6946 u88 88),Z2083,Z2083⟩,⟨(R Z3122 u116 116),(R (R Z7751 u104 104) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z275,(R Z4444 u106 106),Z275,Z275⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z5407 u22 22) u86 86),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R Z2342 u111 111),(R Z7130 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4761 u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1495,Z6015,Z1495,Z1495⟩,⟨(R u49 Z2610 49),(R (R Z7226 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z6563,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7486 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5292 u106 106),Z1129,Z1129⟩,⟨Z2140,(R Z7034 u116 116),Z2140,Z2140⟩,⟨Z3177,(R Z7829 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),Z4512,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5601 u106 106),Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z7169,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3299 127)⟩,⟨⟨Z589,(R (R Z4791 u22 22) u86 86),Z589,Z589⟩,⟨Z1530,Z6131,Z1530,Z1530⟩,⟨(R u49 Z2707 49),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3637⟩,⟨⟨(R u15 Z759 15),(R Z5010 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z6691 u116 116),Z1871,Z1871⟩,⟨Z2965,(R Z7520 u88 88),Z2965,Z2965⟩,Z3864⟩⟩,⟨⟨⟨Z139,Z4246,Z139,Z139⟩,⟨Z1190,(R (R Z5326 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2156,(R (R Z7052 u18 18) u82 82),Z2156,Z2156⟩,Z3214⟩,⟨⟨Z377,Z4648,Z377,Z377⟩,⟨(R u26 Z1405 26),Z5745,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2514 49),(R (R Z7186 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3432⟩,⟨⟨(R u79 Z659 79),Z4853,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R (R Z6195 u18 18) u82 82),Z1606,Z1606⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7274 u18 18) u82 82) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5082 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1959 102),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3035 63),(R Z7562 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4078 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z976,(R (R Z5195 u22 22) u86 86),Z976,Z976⟩,⟨Z2022,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2022,Z2022⟩,⟨Z3096,Z7696,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4302 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R (R Z5372 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u112 Z2274 112),Z7108,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z452 65),Z4730,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5854,Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨Z713,(R Z4918 u76 76),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2855,(R Z7311 u88 88),Z2855,Z2855⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5240 u106 106),Z1023,Z1023⟩,⟨Z2108,(R (R Z6952 u88 88) u104 104),Z2108,Z2108⟩,⟨(R u63 Z3128 63),Z7758,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4464,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1343,(R (R Z5415 u22 22) u86 86),Z1343,Z1343⟩,⟨(R Z2347 u111 111),Z7139,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z517 15),Z4769,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1500,(R (R Z6035 u18 18) u82 82),Z1500,Z1500⟩,⟨(R u113 Z2635 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1798 100),Z6595,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2921 49),(R Z7502 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4182,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,Z5300,Z1155,Z1155⟩,⟨Z2144,(R (R Z7040 u18 18) u82 82),Z2144,Z2144⟩,⟨Z3197,(R Z7846 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z346 79),Z4534,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5650,Z1392,Z1392⟩,⟨(R u112 Z2390 112),(R (R Z7173 u18 18) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3319⟩,⟨⟨(R u15 Z621 15),(R (R Z4796 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),(R Z6159 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2732 113),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨(R u15 Z764 15),(R (R Z5039 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),Z6719,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2984 26),(R Z7527 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3874⟩⟩,⟨⟨⟨Z158,(R (R Z4262 u22 22) u86 86),Z158,Z158⟩,⟨Z1200,(R (R Z5347 u22 22) u86 86),Z1200,Z1200⟩,⟨Z2212,(R Z7068 u88 88),Z2212,Z2212⟩,Z3220⟩,⟨⟨(R Z400 u88 88),(R Z4662 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1409 26),(R Z5818 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2527 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3439⟩,⟨⟨Z688,Z4877,Z688,Z688⟩,⟨Z1630,(R (R Z6203 u18 18) u82 82),Z1630,Z1630⟩,⟨(R u102 Z2793 102),(R (R Z7278 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩,⟨⟨Z940,(R (R Z5087 u22 22) u86 86),Z940,Z940⟩,⟨(R u102 Z1969 102),(R (R Z6762 u18 18) u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3050 127),Z7582,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4098 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z5201 u22 22) u86 86) u106 106),Z980,Z980⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6909 u18 18) u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3107,(R Z7717 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4308 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1292 26),(R (R Z5395 u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2300,Z7117,Z2300,Z2300⟩,(R u127 Z3249 127)⟩,⟨⟨Z472,(R (R (R Z4735 u22 22) u76 76) u86 86),Z472,Z472⟩,⟨Z1478,Z5955,Z1478,Z1478⟩,⟨(R u49 Z2549 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3551⟩,⟨⟨Z717,(R Z4926 u76 76),Z717,Z717⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6374 u88 88) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2875,(R (R Z7380 u104 104) u116 116),Z2875,Z2875⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z5261 u106 106),Z1063,Z1063⟩,⟨Z2128,Z6983,Z2128,Z2128⟩,⟨(R u127 Z3153 127),Z7804,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,(R Z4486 u106 106),Z300,Z300⟩,⟨Z1362,Z5440,Z1362,Z1362⟩,⟨Z2358,(R Z7152 u104 104),Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z550 79),(R Z4777 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),Z6071,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2668 u36 36),(R (R Z7237 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3616⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1846 100),Z6623,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2946 113),(R Z7510 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4190 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1174,Z5310,Z1174,Z1174⟩,⟨Z2148,(R (R Z7044 u18 18) u82 82),Z2148,Z2148⟩,Z3201⟩,⟨⟨Z359,(R Z4622 u106 106),Z359,Z359⟩,⟨(R u26 Z1396 26),Z5706,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7177 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3357⟩,⟨⟨(R u15 Z634 15),Z4802,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6170 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5057 u22 22) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u102 Z1905 102),(R (R Z6748 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3013 u90 90),(R (R Z7548 u88 88) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4270 u22 22) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1205 u22 22),(R (R Z5352 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2236 u111 111),(R Z7083 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3224⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4672 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1414,Z5823,Z1414,Z1414⟩,⟨(R u113 Z2531 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3454⟩,⟨⟨Z692,(R Z4886 u106 106),Z692,Z692⟩,⟨(R Z1653 u88 88),(R (R Z6211 u18 18) u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2814 63),(R (R Z7282 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3715⟩,⟨⟨Z950,Z5137,Z950,Z950⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6801 u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3061 127),Z7651,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4110 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z5206 u22 22) u86 86),Z990,Z990⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z6913 u18 18) u82 82),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3116,Z7737,Z3116,Z3116⟩⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨(R u26 Z1300 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2319,(R Z7121 u104 104),Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨(R u26 Z478 26),(R Z4748 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1482,Z5991,Z1482,Z1482⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z7220 u18 18) u82 82) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3572⟩,⟨⟨Z722,(R Z4934 u76 76),Z722,Z722⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6539,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2884,Z7412,Z2884,Z2884⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),Z5267,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2134 u106 106),(R Z7018 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7822 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4496,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7157 u104 104),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z4784 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),Z6095,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2673 u36 36),(R (R (R Z7245 u18 18) u82 82) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩,⟨⟨(R u79 Z752 79),(R Z4980 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6669,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7514 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4226 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R (R Z5316 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2152,(R (R Z7048 u18 18) u82 82),Z2152,Z2152⟩,Z3210⟩,⟨⟨Z368,Z4630,Z368,Z368⟩,⟨Z1400,(R Z5735 u106 106),Z1400,Z1400⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z7182 u18 18) u82 82),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3380⟩,⟨⟨(R u79 Z647 79),Z4811,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6182 u18 18) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2774 u38 38),(R (R (R Z7269 u18 18) u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5076 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1955 102),(R (R Z6752 u18 18) u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7556 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3885⟩⟩,⟨⟨⟨Z194,(R (R (R Z4286 u22 22) u86 86) u106 106),Z194,Z194⟩,⟨(R u26 Z1236 26),(R (R Z5361 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2241 u111 111),(R Z7087 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3228⟩,⟨⟨(R u65 Z434 65),Z4686,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1438,Z5829,Z1438,Z1438⟩,⟨(R u113 Z2535 113),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3462⟩,⟨⟨Z702,Z4891,Z702,Z702⟩,⟨(R Z1657 u88 88),(R (R Z6219 u18 18) u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2837 127),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3722⟩,⟨⟨Z961,(R Z5165 u106 106),Z961,Z961⟩,⟨Z1977,Z6877,Z1977,Z1977⟩,⟨Z3071,(R Z7672 u104 104),Z3071,Z3071⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5178,Z969,Z969⟩,⟨Z2003,(R Z6898 u116 116),Z2003,Z2003⟩,⟨Z3091,Z7684,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4294 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),(R (R Z5368 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2258,(R Z7093 u88 88),Z2258,Z2258⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),Z4722,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5844 u106 106),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3500⟩,⟨⟨Z709,(R Z4908 u76 76),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6231 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7293 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4125 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5220,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2084,(R Z6947 u88 88),Z2084,Z2084⟩,⟨(R Z3123 u116 116),(R Z7752 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u102 Z277 102),Z4446,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1311 26),(R (R Z5409 u22 22) u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2343 u111 111),Z7131,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4763,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1496,Z6023,Z1496,Z1496⟩,⟨(R u113 Z2632 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u15 Z733 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1789 u36 36),Z6571,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7489 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4172,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,(R Z5295 u106 106),Z1130,Z1130⟩,⟨Z2141,(R (R Z7037 u18 18) u82 82),Z2141,Z2141⟩,⟨Z3194,(R (R Z7831 u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),Z4522,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,Z5605,Z1388,Z1388⟩,⟨Z2384,(R Z7170 u116 116),Z2384,Z2384⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z590,(R (R (R Z4792 u22 22) u86 86) u106 106),Z590,Z590⟩,⟨Z1542,Z6139,Z1542,Z1542⟩,⟨(R u49 Z2719 49),(R (R Z7251 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨(R u15 Z760 15),(R (R Z5029 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z6695,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2977,(R Z7521 u88 88),Z2977,Z2977⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨Z1191,(R (R Z5341 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2159,Z7057,Z2159,Z2159⟩,Z3216⟩,⟨⟨Z378,(R Z4650 u106 106),Z378,Z378⟩,⟨(R u26 Z1406 26),Z5750,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2524 49),(R (R Z7187 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨(R u79 Z660 79),Z4854,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1617,(R (R Z6198 u18 18) u82 82),Z1617,Z1617⟩,⟨(R u102 Z2782 102),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3694⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5083 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1960 102),(R (R Z6758 u18 18) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3037 63),(R Z7563 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4090 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,(R (R Z5196 u22 22) u86 86),Z977,Z977⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6905 u18 18) u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3097,(R Z7714 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4303 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1287,Z1287⟩,⟨(R u100 Z2276 100),(R Z7111 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3242 63)⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨Z1465,Z5855,Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540⟩,⟨⟨Z714,(R Z4919 u76 76),Z714,Z714⟩,⟨Z1712,(R Z6359 u88 88),Z1712,Z1712⟩,⟨Z2859,(R Z7312 u88 88),Z2859,Z2859⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z5244,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,(R Z6955 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3140 63),Z7765,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4468,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1355,(R (R Z5416 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2348,Z7144,Z2348,Z2348⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z518 15),Z4771,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1501 26),(R Z6047 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2636 113),(R (R Z7233 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1799 100),Z6607,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2932 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5301,Z1167,Z1167⟩,⟨Z2145,(R (R Z7041 u18 18) u82 82),Z2145,Z2145⟩,⟨Z3198,(R Z7849 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z349,Z4542,Z349,Z349⟩,⟨Z1393,Z5660,Z1393,Z1393⟩,⟨(R u102 Z2394 102),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3320⟩,⟨⟨(R u15 Z622 15),(R (R Z4797 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),Z6163,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2733 113),(R (R Z7255 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩,⟨⟨(R u15 Z766 15),(R (R Z5040 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R (R Z6731 u18 18) u82 82),Z1897,Z1897⟩,⟨Z2992,(R Z7530 u88 88),Z2992,Z2992⟩,Z3875⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4264 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1201,(R (R Z5349 u22 22) u86 86),Z1201,Z1201⟩,⟨Z2214,Z7071,Z2214,Z2214⟩,Z3221⟩,⟨⟨(R Z401 u104 104),(R Z4666 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1410 26),(R Z5820 u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3445⟩,⟨⟨Z689,Z4878,Z689,Z689⟩,⟨Z1631,(R (R (R Z6206 u18 18) u82 82) u104 104),Z1631,Z1631⟩,⟨(R u102 Z2796 102),(R (R Z7279 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3707⟩,⟨⟨Z941,Z5125,Z941,Z941⟩,⟨(R u102 Z1970 102),(R (R Z6763 u18 18) u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3051 127),Z7584,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4100 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,(R (R Z5202 u22 22) u86 86),Z987,Z987⟩,⟨(R Z2029 u111 111),(R (R (R Z6910 u18 18) u82 82) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3109,Z7722,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4310 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1294 26),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2301,Z7118,Z2301,Z2301⟩,(R u127 Z3250 127)⟩,⟨⟨(R u26 Z473 26),(R Z4736 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1479,(R (R Z5962 u18 18) u82 82),Z1479,Z1479⟩,⟨(R u113 Z2572 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3563⟩,⟨⟨Z719,(R Z4929 u76 76),Z719,Z719⟩,⟨(R Z1736 u36 36),(R Z6383 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2876,(R Z7389 u116 116),Z2876,Z2876⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,Z5262,Z1064,Z1064⟩,⟨(R Z2130 u106 106),Z6984,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),Z7807,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4488 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z5457 u106 106),Z1364,Z1364⟩,⟨Z2367,(R Z7154 u104 104),Z2367,Z2367⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z551 79),Z4781,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),Z6079,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2670 u36 36),(R (R Z7238 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1848 100),Z6655,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2947 113),(R Z7511 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4192 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),Z5311,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,(R (R Z7045 u18 18) u82 82),Z2149,Z2149⟩,Z3203⟩,⟨⟨Z363,(R Z4624 u106 106),Z363,Z363⟩,⟨(R u26 Z1397 26),(R Z5725 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z7178 u18 18) u82 82),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3359⟩,⟨⟨Z643,(R Z4806 u106 106),Z643,Z643⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6174 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z7264 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R u79 Z792 79),(R Z5066 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),(R (R Z6749 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7551 u88 88) u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4272 u22 22) u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1206 u22 22),(R (R Z5355 u22 22) u86 86),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R Z2237 u111 111),(R Z7084 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3225⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4674,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1425,Z5825,Z1425,Z1425⟩,⟨(R u113 Z2532 113),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨Z694,(R Z4887 u106 106),Z694,Z694⟩,⟨(R Z1654 u88 88),(R (R Z6214 u18 18) u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2815 63),(R (R Z7283 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨Z951,Z5140,Z951,Z951⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6822 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z3062 127),(R Z7668 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4114 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R (R Z5207 u22 22) u86 86),Z1004,Z1004⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6914 u18 18) u82 82) u116 116),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3118 u116 116),Z7740,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4422,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1301 26),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2326,Z7123,Z2326,Z2326⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4749 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1490,Z5995,Z1490,Z1490⟩,⟨Z2594,(R (R Z7222 u18 18) u82 82),Z2594,Z2594⟩,Z3574⟩,⟨⟨Z723,(R Z4935 u76 76),Z723,Z723⟩,⟨Z1765,Z6547,Z1765,Z1765⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7450 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),(R Z5285 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2137,(R (R Z7019 u104 104) u116 116),Z2137,Z2137⟩,⟨(R u127 Z3165 127),(R (R Z7824 u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4502,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z5491 u106 106),Z1371,Z1371⟩,⟨(R u112 Z2377 112),Z7159,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z4786 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,(R (R Z6102 u18 18) u82 82),Z1516,Z1516⟩,⟨Z2700,(R (R Z7246 u18 18) u82 82),Z2700,Z2700⟩,Z3632⟩,⟨⟨(R u79 Z754 79),(R (R Z4984 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6675,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R (R Z7515 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4228 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1187,Z1187⟩,⟨Z2153,(R (R Z7049 u18 18) u82 82),Z2153,Z2153⟩,Z3211⟩,⟨⟨Z369,Z4632,Z369,Z369⟩,⟨Z1401,(R Z5736 u106 106),Z1401,Z1401⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z7183 u18 18) u82 82),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3392⟩,⟨⟨(R u79 Z648 79),Z4827,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6186 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7271 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5077 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z6753 u18 18) u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3018,(R Z7557 u88 88),Z3018,Z3018⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1239 26),(R (R Z5362 u22 22) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2242,(R Z7089 u88 88),Z2242,Z2242⟩,Z3229⟩,⟨⟨(R u65 Z437 65),Z4690,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5830,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2536 113),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3463⟩,⟨⟨Z703,Z4896,Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R (R Z7289 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3724⟩,⟨⟨Z964,Z5166,Z964,Z964⟩,⟨Z1978,(R (R Z6884 u18 18) u82 82),Z1978,Z1978⟩,⟨Z3074,Z7674,Z3074,Z3074⟩,(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4074 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,Z5191,Z970,Z970⟩,⟨Z2015,Z6900,Z2015,Z2015⟩,⟨Z3093,(R Z7685 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4296 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),(R (R Z5370 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z7094 u88 88),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z449 65),Z4726,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5850 u106 106),Z1447,Z1447⟩,⟨Z2541,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2541,Z2541⟩,Z3505⟩,⟨⟨Z710,(R Z4910 u76 76),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6331,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7308 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5236,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2086,(R Z6948 u88 88),Z2086,Z2086⟩,⟨Z3124,(R Z7753 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u102 Z282 102),Z4458,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5410 u22 22) u86 86),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R Z2344 u111 111),Z7133,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4767,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1497,Z6031,Z1497,Z1497⟩,⟨(R u113 Z2633 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),Z6583,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7490 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3811⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4178,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1153,(R Z5296 u106 106),Z1153,Z1153⟩,⟨Z2142,(R (R Z7038 u18 18) u82 82),Z2142,Z2142⟩,⟨Z3195,Z7839,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),(R Z4526 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,Z5606,Z1389,Z1389⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z7171 u116 116),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3317⟩,⟨⟨Z591,(R (R Z4793 u22 22) u86 86),Z591,Z591⟩,⟨(R (R Z1547 u86 86) u90 90),Z6151,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2727 113),(R (R Z7252 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩,⟨⟨(R u15 Z761 15),(R Z5030 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R Z6703 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u26 Z2978 26),(R Z7525 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3868⟩⟩,⟨⟨⟨Z146,(R (R Z4254 u22 22) u86 86),Z146,Z146⟩,⟨Z1192,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1192,Z1192⟩,⟨Z2189,(R Z7065 u116 116),Z2189,Z2189⟩,Z3218⟩,⟨⟨Z380,(R Z4652 u106 106),Z380,Z380⟩,⟨(R u26 Z1407 26),Z5751,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2525 113),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨Z669,Z4856,Z669,Z669⟩,⟨Z1627,(R (R Z6199 u18 18) u82 82),Z1627,Z1627⟩,⟨(R u102 Z2787 102),(R (R (R Z7276 u18 18) u82 82) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3697⟩,⟨⟨Z917,(R (R Z5085 u22 22) u86 86),Z917,Z917⟩,⟨(R u102 Z1967 102),(R (R Z6760 u18 18) u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3045 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R (R Z5197 u22 22) u86 86),Z978,Z978⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6906 u18 18) u82 82),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3100,(R (R Z7715 u104 104) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4304 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1289 26),(R (R Z5391 u22 22) u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z7113,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,(R u63 Z3247 63)⟩,⟨⟨Z459,(R Z4733 u76 76),Z459,Z459⟩,⟨Z1469,Z5856,Z1469,Z1469⟩,⟨(R u49 Z2546 49),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542⟩,⟨⟨Z715,(R (R (R Z4921 u22 22) u76 76) u86 86),Z715,Z715⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6363 u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2871,Z7321,Z2871,Z2871⟩,Z3746⟩⟩,⟨⟨⟨Z35,Z4140,Z35,Z35⟩,⟨(R Z1046 u22 22),Z5245,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R Z6975 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3151 127),(R Z7766 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4470,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1356,(R (R Z5417 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2354,Z7146,Z2354,Z2354⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z519 15),Z4773,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,Z6063,Z1503,Z1503⟩,⟨(R Z2645 u116 116),(R (R (R Z7235 u18 18) u82 82) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3614⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1800 100),Z6611,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2940 113),(R Z7507 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5302,Z1168,Z1168⟩,⟨Z2146,(R (R Z7042 u18 18) u82 82),Z2146,Z2146⟩,Z3199⟩,⟨⟨Z353,Z4546,Z353,Z353⟩,⟨Z1394,Z5662,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7175 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3321⟩,⟨⟨(R u15 Z630 15),(R (R Z4798 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6165,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2738 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩,⟨⟨(R u79 Z786 79),(R Z5042 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z6736,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3002,(R Z7538 u88 88),Z3002,Z3002⟩,Z3878⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4266 u22 22) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1202,(R (R Z5350 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2217,(R Z7079 u116 116),Z2217,Z2217⟩,Z3222⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4668 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,(R Z5821 u106 106),Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨Z690,Z4880,Z690,Z690⟩,⟨Z1644,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1644,Z1644⟩,⟨(R Z2801 u86 86),(R (R (R Z7280 u18 18) u82 82) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3708⟩,⟨⟨Z948,Z5127,Z948,Z948⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6794 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3056 127),Z7646,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4102 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,(R (R Z5203 u22 22) u86 86),Z988,Z988⟩,⟨Z2040,(R (R Z6911 u18 18) u82 82),Z2040,Z2040⟩,⟨Z3110,Z7726,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4312 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1295 26),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2316,Z7119,Z2316,Z2316⟩,(R u127 Z3252 127)⟩,⟨⟨Z474,(R Z4740 u76 76),Z474,Z474⟩,⟨Z1480,(R (R Z5963 u18 18) u82 82),Z1480,Z1480⟩,⟨(R u113 Z2573 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3564⟩,⟨⟨Z720,(R (R Z4930 u76 76) u106 106),Z720,Z720⟩,⟨(R Z1737 u38 38),(R Z6395 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2878,(R Z7395 u116 116),Z2878,Z2878⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4158,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z5265,Z1065,Z1065⟩,⟨(R Z2131 u106 106),(R Z6985 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),Z7814,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4490,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z5458,Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7155 u104 104) u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u79 Z555 79),Z4782,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6083,Z1510,Z1510⟩,⟨(R Z2671 u36 36),(R (R Z7240 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R Z4955 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1853 100),Z6659,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2952 113),(R Z7512 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),Z5312,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2150,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2150,Z2150⟩,Z3208⟩,⟨⟨Z365,Z4626,Z365,Z365⟩,⟨(R u26 Z1398 26),Z5726,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z7180 u18 18) u82 82),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3372⟩,⟨⟨(R u79 Z645 79),Z4807,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6178 u18 18) u82 82) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5073 u22 22) u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1917,(R (R (R Z6750 u18 18) u82 82) u88 88),Z1917,Z1917⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7552 u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3882⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4282 u22 22) u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1208 u22 22),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2238 u111 111),(R Z7085 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3226⟩,⟨⟨(R u1 Z411 1),Z4676,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1427,Z5826,Z1427,Z1427⟩,⟨(R u113 Z2533 113),(R (R Z7200 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨Z695,(R Z4888 u106 106),Z695,Z695⟩,⟨Z1655,(R (R Z6215 u18 18) u82 82),Z1655,Z1655⟩,⟨(R u63 Z2826 63),(R (R (R Z7284 u18 18) u82 82) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3718⟩,⟨⟨Z952,Z5145,Z952,Z952⟩,⟨(R u102 Z1975 102),Z6835,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3063 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4118 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5211,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z6915 u18 18) u82 82),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z3119 u116 116),Z7744,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4438,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1304 26),(R (R Z5405 u22 22) u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2327,Z7127,Z2327,Z2327⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4752 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,Z5999,Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨(R u15 Z727 15),(R Z4936 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z6551,Z1783,Z1783⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7471 u104 104) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4166,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),Z5286,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2138,(R Z7021 u104 104),Z2138,Z2138⟩,⟨(R u127 Z3166 127),(R Z7825 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4506,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z5496,Z1375,Z1375⟩,⟨(R u112 Z2378 112),Z7162,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3297 127)⟩,⟨⟨Z586,(R (R Z4787 u22 22) u86 86),Z586,Z586⟩,⟨(R u26 Z1519 26),Z6121,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2701 49),(R (R Z7247 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3633⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4989 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6679 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2958 113),(R Z7518 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1188,(R (R Z5324 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2154,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2154,Z2154⟩,Z3212⟩,⟨⟨Z372,Z4642,Z372,Z372⟩,⟨Z1402,Z5738,Z1402,Z1402⟩,⟨(R u49 Z2509 49),(R (R Z7184 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3394⟩,⟨⟨(R u79 Z656 79),Z4835,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6190 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7272 u18 18) u82 82) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5080 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1957 102),(R (R Z6755 u18 18) u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3024 63),(R (R Z7558 u88 88) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R (R Z5365 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2245,(R Z7090 u88 88),Z2245,Z2245⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5831,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨Z705,Z4897,Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3725⟩,⟨⟨Z965,Z5167,Z965,Z965⟩,⟨Z1980,(R Z6887 u88 88),Z1980,Z1980⟩,⟨Z3085,Z7677,Z3085,Z3085⟩,(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4076 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z975,(R (R Z5193 u22 22) u86 86),Z975,Z975⟩,⟨Z2016,(R (R Z6901 u18 18) u82 82),Z2016,Z2016⟩,⟨Z3094,Z7692,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4301 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),(R (R Z5371 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z7107,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z450 65),Z4728,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5851 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R (R Z7210 u18 18) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨Z711,(R Z4913 u76 76),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6335,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2852 127),(R Z7309 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4127 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5239,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2104,(R Z6949 u88 88),Z2104,Z2104⟩,⟨(R u63 Z3127 63),Z7755,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z284,Z4462,Z284,Z284⟩,⟨Z1341,(R (R Z5411 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z7136,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨Z512,(R (R Z4768 u22 22) u86 86),Z512,Z512⟩,⟨Z1499,(R (R Z6034 u18 18) u82 82),Z1499,Z1499⟩,⟨(R u113 Z2634 113),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1797 100),Z6587,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2920 49),(R Z7501 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨Z1154,(R Z5297 u106 106),Z1154,Z1154⟩,⟨Z2143,(R (R (R Z7039 u18 18) u82 82) u88 88),Z2143,Z2143⟩,⟨Z3196,(R Z7840 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z344 79),Z4530,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,Z5640,Z1390,Z1390⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7172,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3318⟩,⟨⟨Z618,(R (R Z4794 u22 22) u86 86),Z618,Z618⟩,⟨(R (R Z1548 u86 86) u90 90),Z6155,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2731 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨(R u15 Z763 15),(R Z5031 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),(R (R Z6714 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u26 Z2981 26),(R Z7526 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3873⟩⟩,⟨⟨⟨Z152,(R (R Z4256 u22 22) u86 86),Z152,Z152⟩,⟨Z1199,(R (R Z5346 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2191,Z7067,Z2191,Z2191⟩,Z3219⟩,⟨⟨Z390,(R Z4656 u106 106),Z390,Z390⟩,⟨(R u26 Z1408 26),(R Z5817 u106 106),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2526 113),(R (R Z7189 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨Z671,Z4857,Z671,Z671⟩,⟨Z1629,(R (R Z6202 u18 18) u82 82),Z1629,Z1629⟩,⟨(R u102 Z2791 102),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3701⟩,⟨⟨Z922,(R (R Z5086 u22 22) u86 86),Z922,Z922⟩,⟨(R u102 Z1968 102),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3049 127),(R Z7566 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4096 u76 76) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R (R Z5200 u22 22) u86 86),Z979,Z979⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6907 u18 18) u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3101,(R Z7716 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4306 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1291 26),(R (R Z5394 u22 22) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,Z7114,Z2295,Z2295⟩,(R u127 Z3248 127)⟩,⟨⟨(R u26 Z471 26),(R Z4734 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1470,Z5860,Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3545⟩,⟨⟨Z716,(R Z4922 u76 76),Z716,Z716⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6367 u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2872,(R Z7359 u116 116),Z2872,Z2872⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),Z5260,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,Z6978,Z2125,Z2125⟩,⟨(R u127 Z3152 127),Z7786,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4484,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1361,Z5432,Z1361,Z1361⟩,⟨Z2355,Z7151,Z2355,Z2355⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z531 15),Z4776,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z6067,Z1504,Z1504⟩,⟨Z2665,(R (R Z7236 u18 18) u82 82),Z2665,Z2665⟩,Z3615⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z6615,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4188,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,Z5306,Z1171,Z1171⟩,⟨Z2147,(R (R Z7043 u18 18) u82 82),Z2147,Z2147⟩,Z3200⟩,⟨⟨Z356,Z4550,Z356,Z356⟩,⟨(R u26 Z1395 26),Z5693,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7176 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R u15 Z632 15),Z4800,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6167,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2739 113),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨(R u79 Z787 79),(R Z5044 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),Z6747,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3012 u106 106),(R Z7545 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4268 u22 22) u86 86),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1204 u22 22),(R (R Z5351 u22 22) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2230,Z7081,Z2230,Z2230⟩,Z3223⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4670 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1413,(R Z5822 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2530 113),(R (R Z7197 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨Z691,(R Z4884 u106 106),Z691,Z691⟩,⟨Z1645,(R (R Z6210 u18 18) u82 82),Z1645,Z1645⟩,⟨Z2806,(R (R Z7281 u18 18) u82 82),Z2806,Z2806⟩,Z3710⟩,⟨⟨Z949,Z5135,Z949,Z949⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6795 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3057 127),Z7648,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z5205 u22 22) u86 86),Z989,Z989⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z6912 u18 18) u82 82),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3113,(R Z7730 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z244,(R Z4344 u106 106),Z244,Z244⟩,⟨(R u26 Z1298 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2318,Z7120,Z2318,Z2318⟩,(R u127 Z3253 127)⟩,⟨⟨(R u26 Z475 26),(R (R Z4744 u76 76) u106 106),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1481,(R Z5975 u88 88),Z1481,Z1481⟩,⟨(R u113 Z2575 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨Z721,(R Z4931 u76 76),Z721,Z721⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6535,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2883,(R Z7400 u88 88),Z2883,Z2883⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),Z5266,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2133 u106 106),Z6988,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7818 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4494,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5461,Z1369,Z1369⟩,⟨(R Z2373 u38 38),(R Z7156 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z556 79),Z4783,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z6087,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2672 u36 36),(R (R (R Z7241 u18 18) u82 82) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3619⟩,⟨⟨(R u79 Z751 79),(R Z4963 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1859 100),Z6667,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2953 113),(R Z7513 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R (R Z5314 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,(R (R Z7047 u18 18) u82 82),Z2151,Z2151⟩,Z3209⟩,⟨⟨Z366,Z4628,Z366,Z366⟩,⟨Z1399,Z5727,Z1399,Z1399⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3378⟩,⟨⟨(R u79 Z646 79),Z4810,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R (R Z7267 u18 18) u82 82),Z2753,Z2753⟩,Z3680⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5075 u22 22) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1923,(R (R Z6751 u18 18) u82 82),Z1923,Z1923⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7553 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3883⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4285 u22 22) u86 86) u106 106),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,(R (R Z5360 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2240 u111 111),(R Z7086 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3227⟩,⟨⟨(R u1 Z426 1),Z4682,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1429,Z5827,Z1429,Z1429⟩,⟨(R u113 Z2534 113),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨Z697,Z4889,Z697,Z697⟩,⟨(R Z1656 u88 88),(R (R Z6218 u18 18) u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2834 127),(R (R Z7285 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩,⟨⟨Z960,Z5147,Z960,Z960⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6868 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z3068,(R Z7671 u104 104),Z3068,Z3068⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5216,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z6916 u18 18) u82 82),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R Z3121 u116 116),Z7747,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4440,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1307 26),(R (R Z5406 u22 22) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2329,Z7128,Z2329,Z2329⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4757,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1494,Z6011,Z1494,Z1494⟩,⟨(R u49 Z2598 49),(R (R Z7225 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3577⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),Z6555,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7480 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4168,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5290,Z1075,Z1075⟩,⟨Z2139,(R Z7028 u116 116),Z2139,Z2139⟩,⟨Z3175,(R Z7826 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z335 79),Z4510,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,Z5506,Z1376,Z1376⟩,⟨(R u102 Z2382 102),Z7166,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z588,(R (R Z4788 u22 22) u86 86),Z588,Z588⟩,⟨Z1529,Z6123,Z1529,Z1529⟩,⟨(R u49 Z2706 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩,⟨⟨Z758,(R Z5009 u76 76),Z758,Z758⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6683,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2961,(R (R Z7519 u88 88) u116 116),Z2961,Z2961⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4242,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1189,(R (R Z5325 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2155,(R (R Z7051 u18 18) u82 82),Z2155,Z2155⟩,Z3213⟩,⟨⟨Z373,Z4646,Z373,Z373⟩,⟨Z1404,Z5740,Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R u79 Z657 79),(R Z4852 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6194 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7273 u18 18) u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1958 102),(R (R Z6756 u18 18) u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3025 63),(R Z7560 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4290 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1274,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1274,Z1274⟩,⟨Z2246,(R Z7091 u88 88),Z2246,Z2246⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z441 65),Z4698,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5838 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2538 113),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨Z707,Z4901,Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6226 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3726⟩,⟨⟨Z966,Z5170,Z966,Z966⟩,⟨Z2001,Z6889,Z2001,Z2001⟩,⟨Z3086,(R Z7679 u116 116),Z3086,Z3086⟩,(R Z4054 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26058 ok26058)
