import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s23318 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864770299735310352) (lf 90117) (lf 90117)) (node (lf 63225878454323) (lf 105014769303564) (lf 63225878454323) (lf 63225878454323)) (node (lf 925793) (lf 972888576092618764) (lf 925793) (lf 925793)) (lf 66527500640313)) (node (node (lf 1171471) (lf 864790088797028392) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 1004403883382341674) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407790235) (lf 7969822193439333613606) (lf 138003407790235) (lf 138003407790235)) (lf 2105595)) (node (node (lf 3959660571) (lf 113263388508236) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1044957722384859206) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 8560262128882793775160) (lf 7315726437) (lf 7315726437)) (lf 3375413)) (node (node (lf 10773348927598900822020) (lf 963882476215369804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 7305712368694143107080) (lf 58829979639883) (lf 58829979639883)) (lf 16040943823) (lf 927831143100301328))) (node (node (node (lf 1597579) (lf 1080943082922999824) (lf 1597579) (lf 1597579)) (node (lf 8929061901273685835922) (lf 122610311200780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369477) (lf 91266713174052) (lf 48933972369477) (lf 48933972369477)) (lf 136905641238713)) (node (node (lf 87970662170760) (lf 1117004865827602472) (lf 87970662170760) (lf 87970662170760)) (node (lf 1531963) (lf 972882534818578482) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 8560280133385698639910) (lf 53332555767885) (lf 53332555767885)) (lf 8658067569)) (node (node (lf 10478164998020239958042) (lf 14362083414) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526433) (lf 990910678095855704) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 909830486070214716) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 31338833174565) (lf 1117005965339295822) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996997) (lf 7453331357280361742344) (lf 5167996997) (lf 5167996997)) (lf 16846332147) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460787) (lf 107764957872164) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415303) (lf 990893079265738788) (lf 135804250415303) (lf 135804250415303)) (lf 16980599019)) (node (node (lf 1482909) (lf 102266661453876) (lf 1482909) (lf 1482909)) (node (lf 7010609527555859234970) (lf 1044957721445335096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 9002857882564526833714) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 1826977) (lf 918833286473154612) (lf 1826977) (lf 1826977)) (node (lf 112163408068740) (lf 882780298318807048) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584161833) (lf 9002983993249698086980) (lf 7584161833) (lf 7584161833)) (lf 3318163)) (node (node (lf 129205167055019) (lf 131948912312404) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 8117513223126915891208) (lf 59929625468997) (lf 59929625468997)) (lf 112434676557187076642734132) (lf 1135009371618508858))) (node (node (node (lf 1138699) (lf 9298140883638609985564) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 1004403883113906214) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769429) (lf 1044956066809085988) (lf 66526963769429) (lf 66526963769429)) (lf 114852675792889672658288700)) (node (node (lf 1777815) (lf 138550679928886) (lf 1777815) (lf 1777815)) (node (lf 106115557187765) (lf 909834889686761540) (lf 106115557187765) (lf 106115557187765)) (node (lf 106994141370981130044981282) (lf 7305793459875714990136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 10805813393) (lf 1116992771199860790) (lf 10805813393) (lf 10805813393)) (node (lf 860231) (lf 6272640657369000624136) (lf 860231) (lf 860231)) (lf 16846250187) (lf 3252619)) (node (node (lf 16040452263) (lf 860288693024784392) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 882806686598234124) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147447) (lf 927820693310341136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918813495263854608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031319406406334308386) (lf 122607894986764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618231379) (lf 118754504278028) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445145505848)) (node (node (lf 11745239183) (lf 98962489376808) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023593) (lf 972882534281707562) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 9002839861568947552294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105535)) (node (node (lf 10537361555) (lf 13690994764) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 972888583004946506) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 990893080339775544) (lf 7852630117) (lf 7852630117)) (lf 3522871)) (node (node (lf 30239724199943) (lf 963882476886474828) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509478091) (lf 6936804508817045258248) (lf 129206509478091) (lf 129206509478091)) (lf 16040714415) (lf 837759151358033948))) (node (node (node (lf 2483101701) (lf 9150548910053085855760) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864371) (lf 14966161420) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1044928579017981988) (lf 64327135158341) (lf 64327135158341)) (lf 136904835801273)) (node (node (lf 1237139) (lf 117654187327528) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 122607492759602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 6936804527508742930474) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753)) (node (node (lf 12684894365) (lf 136354072559706) (lf 12684894365) (lf 12684894365)) (node (lf 581699) (lf 118760074477656) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 9003002003250161090620) (lf 16577798375) (lf 16577798375)) (lf 3244363)) (node (node (lf 57728185999399) (lf 9150548944137946316878) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 8560136001704948105224) (lf 51132458688581) (lf 51132458688581)) (lf 16577880243) (lf 13825761358))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (node (lf 16443187381) (lf 122609640030244) (lf 16443187381) (lf 16443187381)) (node (lf 8191327264458147414166) (lf 972880879511109668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846315707)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1004410481660166204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 8560262125584258891826) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 1826971) (lf 981883680853753908) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 747672307484622856) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 8560262136579375169606) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3514795)) (node (node (lf 1053937981793255562) (lf 1080983764853325914) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 8560280116893024223240) (lf 121509793849541) (lf 121509793849541)) (lf 139104933028069) (lf 112163273048140))) (node (node (node (lf 5033517067) (lf 12214255656) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 909832139229970470) (lf 135801968418983) (lf 135801968418983)) (node (lf 16644776150) (lf 134148204101668) (lf 16644776150) (lf 16644776150)) (lf 139105067049149)) (node (node (lf 1319049) (lf 119859250413626) (lf 1319049) (lf 1319049)) (node (lf 139100906021045) (lf 972885284470063172) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876163) (lf 8560172056890246201400) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 12953329809) (lf 927847082797678656) (lf 12953329809) (lf 12953329809)) (node (lf 7047012361) (lf 7969741112153366380552) (lf 7047012361) (lf 7047012361)) (lf 68727060930637) (lf 3506553)) (node (node (lf 12953444497) (lf 1004411577682149384) (lf 12953444497) (lf 12953444497)) (node (lf 5302231057) (lf 101162317971468) (lf 5302231057) (lf 5302231057)) (lf 16712130775) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 7896134284241535614992) (lf 1335429) (lf 1335429)) (node (lf 100617462112403) (lf 122608700391436) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438002440724053245970) (lf 765703198936973348) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905775554745)) (node (node (lf 11745222791) (lf 1116992771199516712) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 1099000916034355242) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817037) (lf 7969840207837843128358) (lf 53332555817037) (lf 53332555817037)) (lf 2056383)) (node (node (lf 12550627475) (lf 13825212494) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 122609103372362) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 7305793462074738245692) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 100617059360903) (lf 1080976068271931468) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206375243915) (lf 7748461248061741924360) (lf 129206375243915) (lf 129206375243915)) (lf 16175194345) (lf 102265520603176))) (node (node (node (lf 4630814725) (lf 1116971880478933008) (lf 4630814725) (lf 4630814725)) (node (lf 33538930286629) (lf 122606686879780) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045637) (lf 882803388063301668) (lf 64327672045637) (lf 64327672045637)) (lf 9187586568371679461560)) (node (node (lf 12013723795) (lf 98967723868206) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 882810542673657912) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 8117414162626811232298) (lf 121510733389981) (lf 121510733389981)) (lf 17249050865)) (node (node (lf 270363) (lf 16912449632) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 1044957723861254236) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8560181070686570725444) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 57727112224777) (lf 1117005965339394126) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688525) (lf 7969876220142187741192) (lf 51132458688525) (lf 51132458688525)) (lf 2007157) (lf 1335392))) (node (node (node (lf 13356032135) (lf 918820091528314908) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 127556167467044) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 891820483057057828) (lf 1777753) (lf 1777753)) (lf 9298289549712696230074)) (node (node (lf 1499287) (lf 138550545711156) (lf 1499287) (lf 1499287)) (node (lf 68723839311931) (lf 972882535489667132) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321697) (lf 7231970454783723536440) (lf 6510321697) (lf 6510321697)) (lf 3326221)) (node (node (lf 1564815) (lf 1080962874132398132) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 846751500763168776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 8560280153176907939914) (lf 136355549880550) (lf 136355549880550)) (lf 3178861)) (node (node (lf 25841409253391) (lf 105012487356424) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960038027460) (lf 101158828146700) (lf 120960038027460) (lf 120960038027460)) (lf 1135043461982863588) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 13825065000) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 1004423674323501094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 9002776811174164250662) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664395965)) (node (node (lf 1777801) (lf 112163071557696) (lf 1777801) (lf 1777801)) (node (lf 139101174472861) (lf 107764958199876) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 8560181064089500958776) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 417827) (lf 9150548936441364922432) (lf 417827) (lf 417827)) (node (lf 7047159877) (lf 9002758780282980319240) (lf 7047159877) (lf 7047159877)) (lf 13429788193594314358860) (lf 3391869)) (node (node (lf 12886327440) (lf 1004423672310235144) (lf 12886327440) (lf 12886327440)) (node (lf 7584096335) (lf 1044938474622779404) (lf 7584096335) (lf 7584096335)) (lf 16577781975) (lf 113259361976336)))) (node (node (node (node (lf 1335431) (lf 9150512881256066826256) (lf 1335431) (lf 1335431)) (node (lf 6863008549520194945170) (lf 122609640030220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 882796790993436708) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956283625)) (node (node (lf 1187857) (lf 918839882200645672) (lf 1187857) (lf 1187857)) (node (lf 136902151184565) (lf 1004410480989077554) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605909) (lf 9002857875967457067046) (lf 68725718605909) (lf 68725718605909)) (lf 1958111)) (node (node (lf 14698373275) (lf 14630469716) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1004423677276291154) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 882808888305942588) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 1035927981531652258) (lf 963883575726997582) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 828737105475076104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852679251) (lf 136350381572136))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (node (lf 11363716799950966136882) (lf 105015708942372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215052822) (lf 1098976173398310948) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8389615707)) (node (node (lf 14161436819) (lf 112161863598126) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 1004418177973239864) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510666272924) (lf 7969822200036403380274) (lf 121510666272924) (lf 121510666272924)) (lf 17248952513)) (node (node (lf 1319067) (lf 837768492375031860) (lf 1319067) (lf 1319067)) (node (lf 5704884293) (lf 1099005867393450088) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266164902) (lf 8117513256112264724548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490135)) (node (node (lf 58827831894059) (lf 119853210615892) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167947789) (lf 7969885227341442498568) (lf 5167947789) (lf 5167947789)) (lf 68727329169461) (lf 16644595832))) (node (node (node (lf 9740061023700435124228) (lf 981870486714220572) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855638) (lf 134155384815652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 1044943972181000228) (lf 6510288983) (lf 6510288983)) (lf 68727329366109)) (node (node (lf 14429642887) (lf 113261912113206) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 105015977803836) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 8117414170323392626744) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 6509830173) (lf 9150449851752004452406) (lf 6509830173) (lf 6509830173)) (node (lf 5973270597) (lf 990866690986508296) (lf 5973270597) (lf 5973270597)) (node (lf 7315742763) (lf 9003002018643323879512) (lf 7315742763) (lf 7315742763)) (lf 3342701)) (node (node (lf 11745452199) (lf 860278797419986952) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 846767993437601804) (lf 113813078204559) (lf 113813078204559)) (lf 1135041812513980596) (lf 9297861653864642740240))) (node (node (node (lf 9887797105876965343236) (lf 786472) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772813353) (lf 122606687453222) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 9002812839971183280166) (lf 138003542139083) (lf 138003542139083)) (lf 1139548161054572732)) (node (node (lf 14564139169) (lf 119859653066816) (lf 14564139169) (lf 14564139169)) (node (lf 9298023808194401697948) (lf 1004413780866187334) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1925283) (lf 7969939296925250109496) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 10773132748219717271556) (lf 927853679062138956) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 729097) (lf 8560054936911655288840) (lf 729097) (lf 729097)) (lf 16175194347) (lf 3383707)) (node (node (lf 16107700368) (lf 1099000913752653832) (lf 16107700368) (lf 16107700368)) (node (lf 925773) (lf 990899676335603724) (lf 925773) (lf 925773)) (lf 2039929) (lf 7084360451406527102992))))) (node (node (node (node (node (lf 90119) (lf 9298023783451228373008) (lf 90119) (lf 90119)) (node (lf 32439284424723) (lf 105015306240012) (lf 32439284424723) (lf 32439284424723)) (node (lf 794641) (lf 990902974870536204) (lf 794641) (lf 794641)) (lf 113643749955258445950943320)) (node (node (lf 5301985295) (lf 918833285130780712) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 1004406082405629994) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675210) (lf 8117396146029278461990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 6107144219) (lf 13690896460) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 122608834936902) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 972878681830260792) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 1368103) (lf 981896874993287244) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7969795155348894924808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040943791) (lf 89619862126608))) (node (node (node (lf 1335443) (lf 1116971880478834704) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 127556167467020) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 1098969576328445988) (lf 64327403610195) (lf 64327403610195)) (lf 136905641107641)) (node (node (lf 1204243) (lf 963883575726948392) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 1004421476105519154) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 9003001991155533185062) (lf 68725987057749) (lf 68725987057749)) (lf 8658067553)) (node (node (lf 85837127663781805736280076) (lf 136353804124246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 1004423677678944344) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 8560262131081817030716) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 22542605918217) (lf 1135020364117213262) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241755211) (lf 7748479262460251439112) (lf 6241755211) (lf 6241755211)) (lf 16443662547) (lf 12483584058))) (node (node (node (lf 10134560903) (lf 119857237147676) (lf 10134560903) (lf 10134560903)) (node (lf 16443154611) (lf 122608700391460) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164807) (lf 1044936275599491108) (lf 135804116164807) (lf 135804116164807)) (lf 16980599003)) (node (node (lf 1482885) (lf 105565196386356) (lf 1482885) (lf 1482885)) (node (lf 9224227824150620029098) (lf 122607895412792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 9002893911361545863218) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 1269911) (lf 927840485727911988) (lf 1269911) (lf 1269911)) (node (lf 125357547602052) (lf 972852292208394248) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121032745) (lf 990899677409542212) (lf 8121032745) (lf 8121032745)) (lf 3375457)) (node (node (lf 129205167022219) (lf 136347495694420) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458639373) (lf 8560262102494514708488) (lf 51132458639373) (lf 51132458639373)) (lf 139104933028083) (lf 1135012670153392192))) (node (node (node (lf 2885787659) (lf 1134992876326617116) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 860290894061338662) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 1098999263142838308) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672121417788)) (node (node (lf 12416376969) (lf 105565599039546) (lf 12416376969) (lf 12416376969)) (node (lf 106115557187741) (lf 1004413780731969604) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 7748515317645549535288) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 12953329821) (lf 7600977398250670227520) (lf 12953329821) (lf 12953329821)) (node (lf 581641) (lf 6789149491433807593480) (lf 581641) (lf 581641)) (lf 16846250155) (lf 3375481)) (node (node (lf 131403384971407) (lf 1004403881100640264) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 972878680487821324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986667575) (lf 79171279978512)))) (node (node (node (node (lf 1106053) (lf 8855355968876922372112) (lf 1106053) (lf 1106053)) (node (lf 92487031301390908245950482) (lf 105015977410572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026216531) (lf 1044956066809085964) (lf 63228026216531) (lf 63228026216531)) (lf 113643749955257345633878072)) (node (node (lf 13892722831) (lf 864791188308672552) (lf 13892722831) (lf 13892722831)) (node (lf 106115288719541) (lf 1004423674591936554) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956382669815962) (lf 7231970444888118886438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 10537361547) (lf 136353133035596) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1004421477716131914) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 9003002001051137835064) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 56628540203047) (lf 8855401037858544992332) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455051) (lf 7231952413996934955016) (lf 113813212455051) (lf 113813212455051)) (lf 8855513644349823500462) (lf 864780749122306076))) (node (node (node (lf 4630585349) (lf 981863890047156240) (lf 4630585349) (lf 4630585349)) (node (lf 33538661834789) (lf 134153237331980) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076869) (lf 1098971775351734308) (lf 51133264076869) (lf 51133264076869)) (lf 9445854497302812360920)) (node (node (lf 1269907) (lf 1117010363385823272) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 1099000916571226162) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 7231952432688632627242) (lf 51132995575837) (lf 51132995575837)) (lf 8657969217)) (node (node (lf 14832378013) (lf 138553095848026) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 122610042896472) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1044938474891575356) (lf 15638257863) (lf 15638257863)) (lf 3162451)) (node (node (lf 57727112241161) (lf 981897974907617358) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 846751503984590856) (lf 59928551710789) (lf 59928551710789)) (lf 16846315731) (lf 1335380))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (node (lf 16443220149) (lf 118760074313764) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571222) (lf 990895278289027108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250203)) (node (node (lf 5838921751) (lf 119858847760436) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1004411581171810364) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 9002983983354093436978) (lf 1827031) (lf 1827031)) (lf 3178765)) (node (node (lf 1237135) (lf 1135006070466052148) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 765686706262540296) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 9002983994349209714758) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539297)) (node (node (lf 1053944578863022218) (lf 1135026961187078234) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 9003001974662858768392) (lf 120960038027460) (lf 120960038027460)) (lf 139104933028021) (lf 1080976073842098252))) (node (node (node (lf 11476787339) (lf 12482723880) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 1004413778718703654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 6789167522324991524902) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 1515681) (lf 12483035194) (lf 1515681) (lf 1515681)) (node (lf 139100906021021) (lf 1004421477313478724) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 882806689282687032) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 303139) (lf 8855365002464456196160) (lf 303139) (lf 303139)) (node (lf 729157) (lf 8117315064743311228936) (lf 729157) (lf 729157)) (lf 13429734148749317144652) (lf 3539321)) (node (node (lf 16174817455) (lf 1004413776705437704) (lf 16174817455) (lf 16174817455)) (node (lf 794703) (lf 882808885621522444) (lf 794703) (lf 794703)) (lf 16712130743) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 8043708236831480463376) (lf 1597573) (lf 1597573)) (node (lf 133602945179827) (lf 108864469516300) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020455122562727954) (lf 801731996492808228) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905775456473)) (node (node (lf 13892706439) (lf 102260219002920) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 1004403883919212594) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 8117414160427787976742) (lf 68725987057755) (lf 68725987057755)) (lf 2023663)) (node (node (lf 14698111123) (lf 131955220676686) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 1099000918181838922) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 7453367414664683094076) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 127005875364007) (lf 1117004865827766348) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 7969822176946659196936) (lf 129207314800843) (lf 129207314800843)) (lf 17248952553) (lf 105564055535656))) (node (node (node (lf 1122437) (lf 10469310492) (lf 1122437) (lf 1122437)) (node (lf 64325524332597) (lf 105014769303588) (lf 64325524332597) (lf 64325524332597)) (node (lf 12544308438262711230546) (lf 972875381952888868) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445854497302006923448)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1004410481391730744) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 8560136020396645777450) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817)) (node (node (lf 270359) (lf 138555109113976) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 122610311331932) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 8117477227315245695044) (lf 16577781959) (lf 16577781959)) (lf 3424597)) (node (node (lf 57728185999369) (lf 9150666037728258162766) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 8117450172732132589576) (lf 59928551710733) (lf 59928551710733)) (lf 68727597867093) (lf 1597536))) (node (node (node (lf 7305658333200028598407) (lf 8043699236229295472668) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796951) (lf 127558314950692) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 972885277557686308) (lf 53332287348821) (lf 53332287348821)) (lf 2072701)) (node (node (lf 1761431) (lf 102266795671606) (lf 1761431) (lf 1761431)) (node (lf 33539064504349) (lf 1004421476776607804) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 7305757431078695960632) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3424531)) (node (node (lf 1826959) (lf 1135006070466150452) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 882780298319003656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 8117540285406610391122) (lf 136355549880548) (lf 136355549880548)) (lf 3244397)) (node (node (lf 61026049810471) (lf 122604673400840) (lf 61026049810471) (lf 61026049810471)) (node (lf 14765629636) (lf 107756703219724) (lf 14765629636) (lf 14765629636)) (lf 9298276040563618513076) (lf 6641530507245635469328))) (node (node (node (lf 13624500363) (lf 688168) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 1044940128051331110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 6789203551122010554406) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975708)) (node (node (lf 1777849) (lf 113262583201856) (lf 1777849) (lf 1777849)) (node (lf 139100905971869) (lf 122608700719172) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892515) (lf 891813888537444408) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 1368227) (lf 1080969471202164800) (lf 1368227) (lf 1368227)) (node (lf 5973254153) (lf 6789167505832317108232) (lf 5973254153) (lf 5973254153)) (lf 7584210991) (lf 3416479)) (node (node (lf 16107700398) (lf 1044940126038065160) (lf 16107700398) (lf 16107700398)) (node (lf 6510206993) (lf 103361341259788) (lf 6510206993) (lf 6510206993)) (lf 16577781943) (lf 9664462864)))) (node (node (node (node (lf 1597575) (lf 963849490866536464) (lf 1597575) (lf 1597575)) (node (lf 8929061901273753084066) (lf 118760074313740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 972868784883023908) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956283609)) (node (node (lf 1140957193) (lf 105559559241768) (lf 1140957193) (lf 1140957193)) (node (lf 16711622837) (lf 1004411580500721714) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 7305793449980110340134) (lf 51133398294557) (lf 51133398294557)) (lf 1958079)) (node (node (lf 8043618171440365453450) (lf 786516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559225) (lf 1044957723190165586) (lf 12953559225) (lf 12953559225)) (node (lf 134155989721284) (lf 7969885255928744820796) (lf 134155989721284) (lf 134155989721284)) (lf 3547567)) (node (node (lf 1035923583015338118) (lf 981897974504915022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 9002839845076273135624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7852679219) (lf 11678277678))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (node (lf 12416622771) (lf 122607894986788) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748167) (lf 846777889042399268) (lf 119311441748167) (lf 119311441748167)) (lf 8389615675)) (node (node (lf 1286291) (lf 11677630510) (lf 1286291) (lf 1286291)) (node (lf 138001260109995) (lf 972882535221231672) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 9002839868166017318962) (lf 138553297944732) (lf 138553297944732)) (lf 3162371)) (node (node (lf 1319063) (lf 7527136372163099492404) (lf 1319063) (lf 1319063)) (node (lf 6778626117) (lf 134155384815724) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 9002956971651933814852) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 10994736874783047434250) (lf 1080983764853276756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315628109) (lf 8560181037701221892104) (lf 7315628109) (lf 7315628109)) (lf 112434676557187077582389300) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 85768350105628) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407757334) (lf 860280998456541222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 1044953867785797668) (lf 66526963769431) (lf 66526963769431)) (lf 68727329366077)) (node (node (lf 14429905047) (lf 12214501430) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 122608163848252) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 8560136028093227171896) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 4362346513) (lf 9150503894947532996662) (lf 4362346513) (lf 4362346513)) (node (lf 7047012421) (lf 1044909887320260616) (lf 7047012421) (lf 7047012421)) (node (lf 7181262891) (lf 1044953868054364248) (lf 7181262891) (lf 7181262891)) (lf 3285391)) (node (node (lf 11745452175) (lf 1004393985495842824) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 1098969576328445964) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135043461982748852) (lf 9664004112))) (node (node (node (lf 9887797112474236461066) (lf 16107044904) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 66524279136309) (lf 1098983323579875366) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 6936804525309719674918) (lf 121510733373595) (lf 121510733373595)) (lf 1153060609204125884)) (node (node (lf 14564139145) (lf 12885688384) (lf 14564139145) (lf 14564139145)) (node (lf 1135012671898730652) (lf 1004418178912763974) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 8117513249515194957880) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 10773348927599102173218) (lf 927853679867445324) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 860169) (lf 6789203534629336137736) (lf 860169) (lf 860169)) (lf 16175194343) (lf 3408255)) (node (node (lf 1466419) (lf 12818087948) (lf 1466419) (lf 1466419)) (node (lf 630801) (lf 1044942872669356044) (lf 630801) (lf 630801)) (lf 66528306077785) (lf 7527082309176361648144))))) (node (node (node (node (node (lf 155655) (lf 7600977371862391160848) (lf 155655) (lf 155655)) (node (lf 63225878470707) (lf 122607492284428) (lf 63225878470707) (lf 63225878470707)) (node (lf 925713) (lf 111057922768908) (lf 925713) (lf 925713)) (lf 113643749955258445950812216)) (node (node (lf 9731956875) (lf 98961684070440) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 882810541734133802) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191345281055680184474) (lf 8560118003799113007142) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 3959644179) (lf 117661435084876) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 1099000917913403462) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 9002983986652628320312) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 30239724216359) (lf 112156629172300) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233316286277107722) (lf 8560090965708674318344) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040911055) (lf 89620666974236))) (node (node (node (lf 7158066364012550996100) (lf 1134986279256752144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286643) (lf 127558314950668) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 828755793682972708) (lf 51132995625029) (lf 51132995625029)) (lf 141303956185305)) (node (node (lf 5570453523) (lf 113256140750888) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 1004423675128807474) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 1044926380263669798) (lf 53332555767837) (lf 53332555767837)) (lf 8658067521)) (node (node (lf 12684861595) (lf 138552827412566) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595545760) (lf 1044953873624399960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 9002983988851651575868) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 57727112241189) (lf 963883576398102606) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315497035) (lf 7969840191345168711688) (lf 7315497035) (lf 7315497035)) (lf 16443662515) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 10469769244) (lf 11208302727) (lf 11208302727)) (node (lf 12685090997) (lf 122608834625572) (lf 12685090997) (lf 12685090997)) (node (lf 118211661586583) (lf 101162317971492) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971)) (node (node (lf 98966516678788) (lf 112162266251316) (lf 98966516678788) (lf 98966516678788)) (node (lf 9224227824150620029082) (lf 1099000916973879352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 7969885250431186681906) (lf 778331) (lf 778331)) (lf 3293443)) (node (node (lf 1269903) (lf 8855364995867386429492) (lf 1269903) (lf 1269903)) (node (lf 1026932878448541828) (lf 1044909887320064008) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 9003002007648207601732) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 837765199679471754) (lf 138546787385428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 972852293551194120) (lf 59928551661581) (lf 59928551661581)) (lf 136905641320629) (lf 927853686511222860))) (node (node (node (lf 5033271307) (lf 11677319208) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 882810541465698342) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 127550597431332) (lf 8120967257) (lf 8120967257)) (lf 139105067245789)) (node (node (lf 14563860617) (lf 112162668904506) (lf 14563860617) (lf 14563860617)) (node (lf 139101174472891) (lf 945863686705791044) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 7969876246530466807864) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 1319057) (lf 918839883542921280) (lf 1319057) (lf 1319057)) (node (lf 7047159879) (lf 6936723444023752441864) (lf 7047159879) (lf 7047159879)) (lf 15772246187) (lf 3424633)) (node (node (lf 131403384938639) (lf 1004406080123928584) (lf 131403384938639) (lf 131403384938639)) (node (lf 647245) (lf 990893079265738764) (lf 647245) (lf 647245)) (lf 16712130803) (lf 1080943082922639376)))) (node (node (node (node (lf 1138821) (lf 9150503874056812068880) (lf 1138821) (lf 1138821)) (node (lf 92487031319405306755432466) (lf 122608163454988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618214931) (lf 120953527566348) (lf 50033618214931) (lf 50033618214931)) (lf 136905775554793)) (node (node (lf 11745222795) (lf 918834384642424872) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 1044957720505810986) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 7305757421183091310630) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 12550643867) (lf 138552156323916) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 1004423676739420234) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1044936275868319800) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 56628003266567) (lf 981896875395989580) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314784459) (lf 7305739390291907379208) (lf 129207314784459) (lf 129207314784459)) (lf 1974385) (lf 1134996726765027356))) (node (node (node (lf 2483134469) (lf 9298140877041540218896) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299827) (lf 134155384815628) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 828760191729549348) (lf 64327672078421) (lf 64327672078421)) (lf 9445854497302812360888)) (node (node (lf 1466515) (lf 131948912312360) (lf 1466515) (lf 1466515)) (node (lf 103916399648939) (lf 860290895269298232) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 7969822195638356869162) (lf 68725718556701) (lf 68725718556701)) (lf 8657838145)) (node (node (lf 14832607389) (lf 16107044960) (lf 14832607389) (lf 14832607389)) (node (lf 680003) (lf 1098997069152944216) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 9003056046445689634876) (lf 15638257831) (lf 15638257831)) (lf 3227987)) (node (node (lf 31338833158153) (lf 9298140911126400680014) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 9002857859474782650376) (lf 42336231399437) (lf 42336231399437)) (lf 16846315699) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 810733701276532764) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675520925874) (lf 122610042732580) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061472918) (lf 1044938474622779428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846250171)) (node (node (lf 1237139) (lf 12080382004) (lf 1237139) (lf 1237139)) (node (lf 35738222026805) (lf 1004413780195098684) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 9003001997752602951730) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 1564823) (lf 963869282746941492) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 801715503818375176) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 9003056051943247773766) (lf 131957033582820) (lf 131957033582820)) (lf 3162467)) (node (node (lf 8633913991695749628042) (lf 1117024657037197408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758972100) (lf 1044909887589253128) (lf 13758972100) (lf 13758972100)) (lf 136905641205941) (lf 113260637192270))) (node (node (node (lf 13624270987) (lf 12885426216) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 972882534013272102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 6936741474914936373286) (lf 51133398278219) (lf 51133398278219)) (lf 141304224719037)) (node (node (lf 1777825) (lf 136351925076026) (lf 1777825) (lf 1777825)) (node (lf 106115557138589) (lf 1004423676336767044) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925351) (lf 9002893914660080746552) (lf 1925351) (lf 1925351)) (lf 3424553)) (node (node (lf 319523) (lf 963875879145603136) (lf 319523) (lf 319523)) (node (lf 860229) (lf 8560036922513145774088) (lf 860229) (lf 860229)) (lf 13429788193594314408012) (lf 3187075)) (node (node (lf 16174669969) (lf 1004418174752014344) (lf 16174669969) (lf 16174669969)) (node (lf 925775) (lf 909830483788398604) (lf 925775) (lf 925775)) (lf 16577880279) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 927820694518611984) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 111063492804620) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 828753594659684388) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905775456441)) (node (node (lf 13892968591) (lf 102261024309288) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 1004406082942500914) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 8560136018197622521894) (lf 53332555816989) (lf 53332555816989)) (lf 2023647)) (node (node (lf 12550627467) (lf 136353267253326) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 972892981051457618) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 7969876248729490063420) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 127005338427527) (lf 9150666036628746534988) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478226456770) (lf 8117396129536604045320) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140753663541480) (lf 10939433000))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864357) (lf 122606955348004) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 990889780730806308) (lf 48934106587207) (lf 48934106587207)) (lf 9445854496202495295672)) (node (node (lf 12013756563) (lf 102266258800686) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1004411580903374904) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053652125) (lf 8560262121186212380714) (lf 139103053652125) (lf 139103053652125)) (lf 17249018097)) (node (node (lf 221207) (lf 810743596075876398) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 1099000919389798492) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 909834884116725828) (lf 16577781927) (lf 16577781927)) (lf 3408215)) (node (node (lf 10920940896786378440712) (lf 981902372551442516) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6241755205) (lf 8560172030501967134728) (lf 6241755205) (lf 6241755205)) (lf 68727597867061) (lf 16107462768))) (node (node (node (lf 1122313) (lf 918820092333621276) (lf 1122313) (lf 1122313)) (node (lf 65424767508531) (lf 12818677796) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973401685) (lf 1044942872669356068) (lf 5973401685) (lf 5973401685)) (lf 68727732084845)) (node (node (lf 12282159251) (lf 105565330604086) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 1004423675799896124) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 7748479288848530505784) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 8191210140627507527822) (lf 837769591886659638) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 891787497707962376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 9002984000946279481426) (lf 1925227) (lf 1925227)) (lf 3260781)) (node (node (lf 11142328850567594852366) (lf 105012487553032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 134148203511820) (lf 1695823) (lf 1695823)) (lf 1135043461982863540) (lf 7084252365015470014480))) (node (node (node (lf 42333143965709) (lf 14362001448) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 1044957720237375526) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 6936777503711955402790) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975676)) (node (node (lf 12416458889) (lf 12885590080) (lf 12416458889) (lf 12416458889)) (node (lf 864795044787683484) (lf 1098986074036666436) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990891) (lf 7969903268128231079992) (lf 1990891) (lf 1990891)) (lf 3408175)) (node (node (lf 1400995) (lf 1116998268757999680) (lf 1400995) (lf 1400995)) (node (lf 7046995977) (lf 6936741458422261956616) (lf 7046995977) (lf 7046995977)) (lf 7449927727) (lf 3506557)) (node (node (lf 16107552912) (lf 1044957718224109576) (lf 16107552912) (lf 16107552912)) (node (lf 7583948817) (lf 909834881834975244) (lf 7583948817) (lf 7583948817)) (lf 16577650871) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 981863889644453904) (lf 1204363) (lf 1204363)) (node (lf 8929043885775664726162) (lf 122610042732556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 990883183660941348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141303956283577)) (node (node (lf 9731956873) (lf 1116998268757737512) (lf 9731956873) (lf 9731956873)) (node (lf 16711688377) (lf 1004413779524010034) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 8560172046994641551398) (lf 51133398229021) (lf 51133398229021)) (lf 1827007)) (node (node (lf 1286173) (lf 16643981396) (lf 1286173) (lf 1286173)) (node (lf 12953559201) (lf 122609640243282) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 8560181066288524214332) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 1035927981061849222) (lf 113256140800078) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 7231970428395444469768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7718199347) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 112160655638556) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 105015977410596) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 882806686598234148) (lf 135804250415315) (lf 135804250415315)) (lf 8255135803)) (node (node (lf 1482899) (lf 11677728814) (lf 1482899) (lf 1482899)) (node (lf 138001260109979) (lf 1004421476508172344) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763637916) (lf 7969840214434912895026) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3187075)) (node (node (lf 1319055) (lf 864790090139303988) (lf 1319055) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 828737101985054728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121098345) (lf 8117540277710028996676) (lf 8121098345) (lf 8121098345)) (lf 3440987)) (node (node (lf 10994736881380117200906) (lf 1117012562409111636) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241755149) (lf 9002902895471056437256) (lf 6241755149) (lf 6241755149)) (lf 112434528969722038816768052) (lf 100066497658934))) (node (node (node (lf 9731907717) (lf 1134992876326518812) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957927) (lf 860285396503117862) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 118754504278052) (lf 8120901719) (lf 8120901719)) (lf 68727329235005)) (node (node (lf 1237129) (lf 12214599734) (lf 1237129) (lf 1237129)) (node (lf 68723839311901) (lf 1099000917242314812) (lf 68723839311901) (lf 68723839311901)) (node (lf 942147) (lf 846777892263657528) (lf 942147) (lf 942147)) (lf 3178789)) (node (node (lf 6510092321) (lf 1116992771199762486) (lf 6510092321) (lf 6510092321)) (node (lf 4765294601) (lf 74774038741000) (lf 4765294601) (lf 4765294601)) (node (lf 16040943819) (lf 9003056061838852423768) (lf 16040943819) (lf 16040943819)) (lf 3277173)) (node (node (lf 16040452267) (lf 1004396184519131144) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 828755793682972684) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023543) (lf 819734300642836496))) (node (node (node (lf 9887797112474035109892) (lf 16643981352) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558569) (lf 1099000915765919782) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 7231952430489609371686) (lf 138003407855819) (lf 138003407855819)) (lf 1056887)) (node (node (lf 972878685320429704) (lf 136352327729216) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1135011022429913244) (lf 1004421477447696454) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8929278100447367282850) (lf 9002956965054864048184) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 10773348921001831055364) (lf 8855365009061525962828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159817) (lf 6936777487219280986120) (lf 7047159817) (lf 7047159817)) (lf 16175194319) (lf 3539327)) (node (node (lf 32439284441139) (lf 14965571596) (lf 32439284441139) (lf 32439284441139)) (node (lf 7584096333) (lf 107759387836428) (lf 7584096333) (lf 7584096333)) (lf 66528306077753) (lf 9297969740255699828752))))) (node (node (node (node (node (lf 155659) (lf 918813494458548240) (lf 155659) (lf 155659)) (node (lf 92484965266054652776169490) (lf 105015708942348) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7584096273) (lf 1044953867785797644) (lf 7584096273) (lf 7584096273)) (lf 113643491687329514818043960)) (node (node (lf 9731956871) (lf 963869282075574312) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119913) (lf 1004410480452206634) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 828753598149492774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105567)) (node (node (lf 6107389979) (lf 119860458373196) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1004418179181199434) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 8560280143281303289912) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 56628003282983) (lf 1080976068271833164) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 9002812823478508863496) (lf 120410416455883) (lf 120410416455883)) (lf 16040911023) (lf 10940022812))) (node (node (node (lf 872488965) (lf 963849491537641488) (lf 872488965) (lf 872488965)) (node (lf 31339638579237) (lf 12818677772) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045651) (lf 846770192460890148) (lf 64327672045651) (lf 64327672045651)) (lf 141303956185273)) (node (node (lf 10109185075051814371347) (lf 1080977167783411752) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 67623924949035) (lf 1044957721042681906) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 9003056034351061729318) (lf 53332555702301) (lf 53332555702301)) (lf 8658034785)) (node (node (lf 14832345243) (lf 14630518874) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 1044957723592818776) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 990895279363031100) (lf 16040927463) (lf 16040927463)) (lf 3162443)) (node (node (lf 31338833174537) (lf 8855401038958056620110) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 8117414143935113560072) (lf 5167996941) (lf 5167996941)) (lf 16577880275) (lf 13691543628))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 122609103093796) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 1098979471933243428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846315739)) (node (node (lf 1237015) (lf 12080283700) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 882810542942093372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 8560181060790966075442) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 1564827) (lf 963869282075836468) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 1098953083653816328) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1098986069003436100) (lf 136905372803301) (lf 136905372803301)) (lf 3490145)) (node (node (lf 1053944579064422562) (lf 1080981565830070358) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 9002983960264349253640) (lf 59929625468941) (lf 59929625468941)) (lf 139104664576181) (lf 112155823800355))) (node (node (node (lf 2885902347) (lf 12080021544) (lf 2885902347) (lf 2885902347)) (node (lf 100617327796375) (lf 1004410480183771174) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 1099005860212703268) (lf 16711885015) (lf 16711885015)) (lf 139105067245757)) (node (node (lf 14564139159) (lf 12482936890) (lf 14564139159) (lf 14564139159)) (node (lf 103916399665309) (lf 1004418178778546244) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990885) (lf 8117450199120411656248) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 1581217) (lf 9150503900445091135552) (lf 1581217) (lf 1581217)) (node (lf 5973270537) (lf 7231871349203642138632) (lf 5973270537) (lf 5973270537)) (lf 1126030764498567338) (lf 3449251)) (node (node (lf 8781505959233624260750) (lf 1004410478170505224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510207053) (lf 1044936275599491084) (lf 6510207053) (lf 6510207053)) (lf 16712130791) (lf 1116971880478474256)))) (node (node (node (node (lf 1204357) (lf 927820693713305616) (lf 1204357) (lf 1204357)) (node (lf 102816619602099) (lf 107764957872140) (lf 102816619602099) (lf 102816619602099)) (node (lf 63227757748243) (lf 134148204101644) (lf 63227757748243) (lf 63227757748243)) (lf 136905775554777)) (node (node (lf 13892706443) (lf 100062001020968) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297269) (lf 122606955888682) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817045) (lf 7748479278952925855782) (lf 53332555817045) (lf 53332555817045)) (lf 2056415)) (node (node (lf 14698127515) (lf 119860592590926) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 1044957722653294666) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1098979471933669432) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 8855419052257054507084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221707) (lf 7453313342881852227592) (lf 120410282221707) (lf 120410282221707)) (lf 7584194665) (lf 1335336))) (node (node (node (lf 4630618117) (lf 1080943082923098128) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412517) (lf 105014500835364) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 846774590507466788) (lf 64327403610181) (lf 64327403610181)) (lf 9445854497302812229816)) (node (node (lf 1728659) (lf 136347495694376) (lf 1728659) (lf 1728659)) (node (lf 103916399648923) (lf 1004406083345154104) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 8560118005998136262698) (lf 139103053766861) (lf 139103053766861)) (lf 17249050873)) (node (node (lf 990895282853224602) (lf 16643981408) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1614019) (lf 1099000919121363032) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 7969885260326791331908) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 57728185999397) (lf 1080977167783559246) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625469003) (lf 7305793433487435923464) (lf 59929625469003) (lf 59929625469003)) (lf 16309182643) (lf 14631067738))) (node (node (node (lf 13355901063) (lf 864776896805077020) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 122610311200804) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1098981670956531748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099)) (node (node (lf 1237127) (lf 136351522422836) (lf 1237127) (lf 1237127)) (node (lf 35738222026781) (lf 1004418178241675324) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321753) (lf 9003056040948131495986) (lf 6510321753) (lf 6510321753)) (lf 3293453)) (node (node (lf 1826967) (lf 9298140896832749518900) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 828737101985251336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 972888577434910794) (lf 136355080093924) (lf 136355080093924)) (lf 3342691)) (node (node (lf 1433647) (lf 122610311200831) (lf 1433647) (lf 1433647)) (node (lf 14765629642) (lf 9003056017858387312648) (lf 14765629642) (lf 14765629642)) (lf 139104664461493) (lf 113262784675918))) (node (node (node (lf 11476885643) (lf 13690830888) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 990896932522786854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 8560054953404329705510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224522429)) (node (node (lf 1515657) (lf 138550948364346) (lf 1515657) (lf 1515657)) (node (lf 139101174472885) (lf 1044957722250641476) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 7969885253729721565240) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 352291) (lf 1116998268757901376) (lf 352291) (lf 352291)) (node (lf 565257) (lf 747672312182259720) (lf 565257) (lf 565257)) (lf 13429788191944845590604) (lf 3219847)) (node (node (lf 16174817425) (lf 1004421473286946824) (lf 16174817425) (lf 16174817425)) (node (lf 647185) (lf 990895278289027084) (lf 647185) (lf 647185)) (lf 16577880247) (lf 112159850332176)))) (node (node (node (node (lf 1204359) (lf 8855364976076177129488) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 115461539381260) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 846767993437601828) (lf 981902380672499858) (lf 981902380672499858)) (lf 136905775325369)) (node (node (lf 7600842263877932630150) (lf 1135009369000722472) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526453) (lf 882810542271004722) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294605) (lf 846767996659007526) (lf 51133398294605) (lf 51133398294605)) (lf 2023615)) (node (node (lf 14698111115) (lf 14362001492) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 1004421478253002834) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 8560172059089269456956) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 819750800901554310) (lf 9298239989218691383372) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 8560117987306438590472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1990771) (lf 10939531304))) (node (node (node (lf 1613957) (lf 100066027552796) (lf 1613957) (lf 1613957)) (node (lf 64325524299813) (lf 122607492284452) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151126) (lf 1044932977064558628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056315)) (node (node (lf 14161240211) (lf 105564793733166) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393243) (lf 1004413779926663224) (lf 138001394393243) (lf 138001394393243)) (node (lf 138553297944780) (lf 6936804531906789441586) (lf 138553297944780) (lf 138553297944780)) (lf 17249018049)) (node (node (lf 86441664369572614215221262) (lf 819754093865517108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 127558314983528) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 7969939303522319876164) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 32438747488267) (lf 117654187327572) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315497029) (lf 7748524298456525225992) (lf 7315497029) (lf 7315497029)) (lf 66528305913909) (lf 16644333688))) (node (node (node (lf 2751602697) (lf 8855355975473992138780) (lf 2751602697) (lf 2751602697)) (node (lf 93696104730989123407855654) (lf 14966161444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 972886377069330468) (lf 66526426882133) (lf 66526426882133)) (lf 70926889558125)) (node (node (lf 12282159239) (lf 112162400469046) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 1044957721713770556) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 7969840217733447778360) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 4362346525) (lf 7527136373262611120182) (lf 4362346525) (lf 4362346525)) (node (lf 581701) (lf 972852292208590856) (lf 581701) (lf 581701)) (node (lf 7315742795) (lf 9003002015344788996178) (lf 7315742795) (lf 7315742795)) (lf 3309933)) (node (node (lf 11142328850567594819598) (lf 122604673597448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302214727) (lf 828753594659684364) (lf 5302214727) (lf 5302214727)) (lf 1117027414004498612) (lf 7526974222785304559632))) (node (node (node (lf 9887580933094851559428) (lf 14630469672) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558581) (lf 105014501408806) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439131) (lf 7231925408891845099558) (lf 121510733439131) (lf 121510733439131)) (lf 1153060609606779068)) (node (node (lf 14563942537) (lf 117660629778496) (lf 14563942537) (lf 14563942537)) (node (lf 1135012671898730676) (lf 1099000917779185732) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1925315) (lf 8560199078488010473528) (lf 1925315) (lf 1925315)) (lf 3440943)) (node (node (lf 1466531) (lf 1135012667535917120) (lf 1466531) (lf 1466531)) (node (lf 860249) (lf 7969759126551875895304) (lf 860249) (lf 860249)) (lf 7449731119) (lf 3359103)) (node (node (lf 131954281660560) (lf 122604674187272) (lf 131954281660560) (lf 131954281660560)) (node (lf 794701) (lf 972885277557686284) (lf 794701) (lf 794701)) (lf 9150697582724241866934) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 79171280338960) (lf 1335435) (lf 1335435)) (node (lf 8929061900174174208146) (lf 120959097602060) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076883) (lf 1044926379994693668) (lf 51133264076883) (lf 51133264076883)) (lf 136905641238745)) (node (node (lf 10805715081) (lf 1080976068271767592) (lf 10805715081) (lf 10805715081)) (node (lf 1116998273120780468) (lf 1004418177570586674) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605853) (lf 8560262118987189125158) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 51131384569869) (lf 16912449620) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 1099000918718709842) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 8560199080687033729084) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 8486322024707295297670) (lf 1080977167783460942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 7305757404690416893960) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 12080144436))) (node (node (node (lf 4765048839) (lf 10469670940) (lf 4765048839) (lf 4765048839)) (node (lf 12685058227) (lf 122608163455012) (lf 12685058227) (lf 12685058227)) (node (lf 119311441748119) (lf 972878680487821348) (lf 119311441748119) (lf 119311441748119)) (lf 16980599027)) (node (node (lf 1286277) (lf 100067638165556) (lf 1286277) (lf 1286277)) (node (lf 138001260044443) (lf 1044940129259290680) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553297830044) (lf 8117414167024857743410) (lf 138553297830044) (lf 138553297830044)) (lf 3227907)) (node (node (lf 1564833) (lf 864790090944610356) (lf 1564833) (lf 1564833)) (node (lf 125358017388738) (lf 846751500762972168) (lf 125358017388738) (lf 125358017388738)) (node (lf 66528037642281) (lf 8560262135479863541828) (lf 66528037642281) (lf 66528037642281)) (lf 3490139)) (node (node (lf 102816082649227) (lf 1135026961187029076) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315496973) (lf 909801898767892488) (lf 7315496973) (lf 7315496973)) (lf 112434676543674628493180980) (lf 864793393975787578))) (node (node (node (lf 79174032212100) (lf 981870487116922908) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 860288695038050342) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1098997064119549988) (lf 6510288981) (lf 6510288981)) (lf 68726792364093)) (node (node (lf 1515671) (lf 136351656640566) (lf 1515671) (lf 1515671)) (node (lf 68723570810909) (lf 1004411581708681284) (lf 68723570810909) (lf 68723570810909)) (node (lf 942115) (lf 9002857885863061717048) (lf 942115) (lf 942115)) (lf 3195173)) (node (node (lf 1319069) (lf 963870382258569270) (lf 1319069) (lf 1319069)) (node (lf 729159) (lf 1098953083654012936) (lf 729159) (lf 729159)) (node (lf 16040943787) (lf 1044956067077619804) (lf 16040943787) (lf 16040943787)) (lf 3342709)) (node (node (lf 11745419407) (lf 1004400582565707784) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 846777889042399244) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147479) (lf 864770297587630096))) (node (node (node (lf 9887797112474236461060) (lf 16912449576) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524816023607) (lf 1004400584847409194) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855771) (lf 7453313359374526644262) (lf 138003407855771) (lf 138003407855771)) (lf 115457138689183988937637950)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681500) (lf 1004423676470984774) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876069) (lf 8117540271112959230008) (lf 1876069) (lf 1876069)) (lf 3309875)) (node (node (lf 88255274414891845003001860) (lf 9150512914241415659596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 7231925392399170682888) (lf 1663051) (lf 1663051)) (lf 16175194287) (lf 10939924496)) (node (node (lf 32439150206995) (lf 105014500835340) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510190609) (lf 1098986069003108364) (lf 6510190609) (lf 6510190609)) (lf 66528305946681) (lf 7600923328666862616592))))))
set_option maxRecDepth 524288 in
private def p23318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda469743af86ea0d746a443a998060ea45fc83ab18190ea660183af07522ff21d7c3af1807301460183c117e934ce1de83b9074e34ca6f6c55902de018c6ea81bd1bd736243654de98d161a043194de78d4219826f2c0d30895378e18585a10b4a0b226f0c02f1bbd01a60b780690379377e285833c87ab0f142858559064e05bc031802f037a0f5419e47238e821c8a6eec139028603f26edc5930b221a7a5e0c6710ba92ece5e08bcb08522eca6ecc4ed09de194244ec53711390656348868d032a079a6ebc46109a5375603182669ba714342ac816f00c61d4c0dd8dd19b121b726e7cdb90d5e1a7a6e6c331099a132c1aa4dcb8c2a189c34f46fd8eda1bf26e4c1651b8f022c0504dc59b8a06b40d38c189b8b31f40d18c3c9b8702e420e4259860a096267ac30119e9066e0b9805103c2066a6e0c7110de71de43794dbf827e054405046d58ee61b526dec1671b77034c07e4db98c8218fc27e4db7892a241a6dac55d0b15369e0b9819a913b05cc44e4d818c8612cc33b4cff820611c21efc4cd012a0f7a67cc7170e8f1d243a34cf582ba0c6265cc0d102ce0a4407e476f8c7a041c154472786161934377c5790d3d1ba6264830b0c9e1a7a364c5af01720872363c4e119fe15ba361c16501411b0636f876f0d911af60b58635846e060226fc4df19c900860108d010a2e339428a8d030d8e2f8a318c6450d3d148631a86830c61146e3588672804300841bd8b9289ff36ac37044df876e340a26ec1b102f9111637086c10d9a099a1a0c659078e15ba133c027077e093e04d807880431c9c68284eb09d2139c2718abb0d86005400e80610042136426d84df0b32166c67c8cb90682339461f8d0309ba33d40398cad17c600b413386dd0d7a1ba437781bd0a420a846408221034a093c0c7803f19de0d4c222844304e113763618d030e4e3414010859919f2137426d8061003a13fc27484e7083611ac1d2858f070a36042b54341866e1c9c29d851a8043340c61f86c30e4e14ec28d8021068136962708cff8ea21db43a640218aae0e9401043418a761c9c28d8d0509fe33d45f1802d0682320429086ef0d7a1b741338753045e32e2290c6c319ea01cc656855902d6018400a84eb09c606ec0e7819a86831b0c5f1802d00e632b42ac853b0e4e146c0b58015001a13fc27484e30a4206940be86dd0d7a1d34270832919de0d441c583408d87369c27584e90e4e341461f8db506da339401a8025014605ac27f84e5015a32e42cd8da50dba1af437e820d054236dc65681cd0d86076464046c38e4e34146d38c3f1b6a13ac274836d19ca00d401280ad1972028c0b5859b09fe340c6d286dd0d7a02bc67c86c3084e33fc3a6832d0a4213842ab8cf507920d026dbcc3f02d61c9c6828da709d613a46da836d19ca00d401280ad1972166c05184ff1a06369436e86bd0dfa082c12780af19f21d3419684e30ab21384290819d190136965f1875382d600b40c046c3865a1b7437086e30d7a1b04361872b0ea61d7420985bf1b4a11ac329865919ae33fc09684bd073e0f2467a858f0aae15aa6dac4eb09d208bc65c8033015a00926d9c5590ad536c632d84d49b5f0acc0aa4dad8e3e36ae3b087529b5316340fa4da7808e0d846774da5846e196c2df43d587aa1bba393c51906da3392133c5171a0205ac27f84eb09d2139c2718abb157a05f40c081b1034a088c11b8037015a2e4c640821f043a335c022826703360abc012808d01d20552363cc3f005a34140b584ff09d6139c1938337078a146c3638da5030232e41118237015a087c66b82a1055a32b40318559037a1bbc35e871d0ea20cf42dc856e8d8f0f1419384ff09d2139c36e86e50d7a1b1c3938723067a10c42148cff19f202bc20d846b08e633d40328557070936960b884ff0a2a30fc682822f0301368e2fa80db04dd36861b68d0087ab1db438e40219a06145c68084ff09c60184195858f004215ac6c083828043008400a83d507ae0d446774d9f802a003402f4d9d81d203740aa4d9b8bea036c22545718c1a186434f456d8c26189434f44d58ae213542b64d9981d6365e06f81549b2b155c1d7856e8157193416140a9815602a40aa43df8b120f7a6c9c4cd0b120f8a33dc32f068119e633c86810cf535c60bb82431ae1364626683de9b1f16342a64d8d8eda1c9a6c5c32f068935fe1978d7e9b131db43774d8781a60552397c6c30e5d361619783429b0715bc6c0c7270eda1d42375c76f0dd535fe28c83449afb02b40624d7b8eda1ba26bcc0af018935de06b80d5004935d606780cd00492566321810f090d2276028819c912313241c383de862f0c0418b45db847602b410e45d58bb6139c2ea488b91160a1413b82831121222e445895904f22272445c27b050e222a474cd75059a23a4475848f11cd35d647a88f9091e23ea6b9c823103e116c40d4d71815a169410e4d6f82be034407e4d6d8216043c1cd4d13878a344a6b5c6890d0e35a6093812b02a933f609e8145025d3306218842519f932ee1ad837506e22ee261cc3771a2d05f60b5817c985b30b465d8d69189e089c6604c2d985a08cc1128231187135a61148235185d32ee6b48c2d997608b411b8c2c9977311c1158cba9ad330ec65b822f19bd359e20083ed12f535961fb83fb07ca20526b1c049009a05526b0c15d0629) (q (ReplayFast.packedGroup 6 0x126c090438f871e046473182c68aa7051471a82c68aa3154427185529d2f158c0e54e95815a0862749c0db08993a46069844c8e131c2433f4e8f8bc609621c7c38f022e1222745c3871d153a3608981549d171a043428489028a3642744c6b10afa05846e386790b2a0f4c01985151b093a1e019804300493a1601a867a9cc707240e285651cc53a0e35886769d0314542eb4e7f862e048c36b87169cfb034c2274e7b8212042c0124df3821a37ca73cc6830d1619da73bc07d1ceb15bc739c6d10eb139c62f6869e9cdf16a434f41d58aee0752736c1631be1390672083d09caf0b7472b46d985ae1b62735c5191b09361e2658d868cc70c5c331874f8e9e1c4a730c0bf1cc139a637387249ccf193c24546d9820212a436c4e6581a209ba731c1190911398605d80249cbf14b472ec0451b4d396e2bf85949cb314b46d34e578d4a0c5a72ac53706a5394e0a280a09ca318e42384e4f8a1a38fe72684ff0add38c61c383de8d571aac18b4e218d5a0c5a70ac08b1c9137f628a854e9bc3010c02f446f820618e4204846e9bbf15dc0eb4dd78a5a383a6b0c5170a56153a39bc7450e6e10da67fc14b01f91df61e983cd0ef70e1c25d477980d601cc6c840438082010c0aa47778afa0f823b9c57d0b291dc635184a909a51db605c85af043d1d9e00580170189079618781e48ec30c346fe475d82e638523adc1731c7d1d262308dd6868314241a044c5899238c2083c4c5020d1d061e28de08ddf1904377473f82e638821a2c33306890c661938dde840f131467f417182e2081a0bcc16b02f10c06180831883ab0c1c0ea41bd82de06f20ddc16f0375096e182825a831f05b40c741d7860e075a1c1c32b0705095e182825682ff05ac0bf417b82d605ea0c0c16b030108360b8820c841305c4104471b8602358218ac30106290c4e180831286230c04188433d864e0cf2208c32d082111c626284708e331c6c38c47098e361c2237dc71b0df504de3a481368daf1d2436b470f8e921cfa373c70f0dcd1b4638786d080131d0400446cf8e821b3a398c7410e61029e3b380a68e671d9c39947378ece1cda3a7c7730ee11cee3b9873a8e1b1dcc38646d38ef21b4a385c7790e151c0e3bc87028e9b1d6c3ae47298ec21ca2366c7610d9913863b684e08d771db435d472b8eda1caa33fc77d0cfd1b6e3bd867e8da71ddc33f44e18e9a1382362c74f09c104de36d8136814f1b4c05340098d8a002235fc6bf00111aee35d80089c830f4c1cd463582d6142431a42a986060aa2155c303055511be262846e886f131c21b4439898e10e26b3c3f91acd0e16195838488270cb420944d38986134a71ac1751c8138be0ae8e349c2f0c2c7174343865e0d0a701c3091c0538463468e109c1f05cc7074de589963792702c30b1c0937de19a8e1699eb0a5c6fb455b8d5a33d2034c55b00d1065604881949b8716bc6e14e4d8a1a1d4a3b7c3030edd392e28b8d8481570c2c0554959896625620f3c30f03cd0f8e26683e2838b05d40e241c982ea07220e3c175038d120e2648482867f0cbc19f439d86660e721cbc333072d0e5619983948bb705dc2ed43dd899a0f721edc4cd07b50f8626683e084db0c341364271861a09c2139c30d04e5105619a841485930c2c16442c386160b0a160c30b058106760b9819c833305cc0cc419f82e6067a0e5c175039508660bb8218843b05dc10e441d866a107220bc335082d065e0b9819686a70cc41a9444f8996113a226c4cb0899112e265844a84d70c34135426f861a09ba110c1770441086e0bb821a843f05dc10f41cd82ea07321aac33106a90d461988350869b0cc41a6434f86620d3a1ccc33307310e6e199839a88370cd420d44478996111a224c4cb08910c9618483249c9315f4448448b8992122a243c4c9090d12162648484891313242444d6d866635b271dc3311c7538de14a8e369c1b0cd47064def82ea37ba6cdc4cb1b351b260bb86c89b470c346d14d7f806e35fa0cdc5370335391e28a854b1c8b13bc2e946ed8ece1bb2721c7070e731d2439c47058ece1c12720c1db00d6072271fc0491c72369a71ec5350a5a18b20f2c69f03ca055271dc0510a6e0d5271cc091011a009271bc30d0bd603441374e3589861ab42694e33859e38ca20cc335083138ce2528e1a9c63045c04281548e971a9c23084a51c461b660ac874b02421c6c36c4e1b82ba386a083c1070c7a10242374e2f8c8a0b0a1a1c035068538b626584689c5714b42a74e298af615e427e4e27861a03441354dd782b2129426186a71bae180c712c7450ecb1d9c3b24e238986056425284d29c4307640e34e1f83c216440f94e1d8d061a2c33944198b5e106270cce191091106605c84189c37130c35684d319f20c5a70cc8fd059e23b2162c30b05890d161e483449c2f02bc20d4e159c16383a709ca4f1492107c5264e118d0a19da707c0450339383626484cb0829382e29a85310d3d082e0b8820a9c13248c20489289c0f0cd405784189c0b191416246ef8d621bba701c6b30649380619a84189ad31a5c34a8d689bff059407e4dfd81a209c26fdc3310a560d426fcc1730a5a06626fbc30902ce0bbc1924df582c20bac25a8df0858f0c2c1634df3861619141634df1821a04ba6f7c56500e6072a2c3c5870b0613f2601c16f00c606f21d7c3af1a7e) (ReplayFast.packedGroup 6 0x27461df858f0ad525560ec8da692931b443ac8934927301941d98078926f03e40738154926b155c2c78a2e870701942ab8382912f191433a438387660e0a375c0d308911b7e345868309b7173c33a44d98bea3aaa26bc0310301083603285570766360c1c141b7805a00a45a0418f814a08ac1068935030105c61218e9880d3094c1868309034a068c14f80ef0c4227ca001c5130062280c001822b044e282c503800501e6287c50d842b00d205c4289803102f901a612981a300d105c637287231dc501a607789d08007000c5058005143e092c289803104a601a45008171142e168c0db842b143603cc44b8a07142609440d08525007e05fc0c786eb0dbd06de185830d126e24e410181b682e3109405281b680d3287c348814706fe12247638a17084a2522002c24b06160c240968ef080072554001824901e6286c2318371119e188451140038062144c0c086dd1b121bf44aa8069140236346bd8253140e09440d080050416136c26c85970b3a063c50b800302e100161298007000a02940c78a1709ae168c0b8cdf708d6289c1c2406984a60a8c0348a1502e2094450380f3143610ac2108a1f142e168c104c4731bed05c6104817109b6001c0de49558062144c0c086dd0dca1c8c193825306160c3477982a31dde25541248251140d3bce0188513067a2804513c3ab144d24d637e86dc836f094c185830d061e24dc49c81b7126939fe0ab8e7e93ff188414f41b7836e144c018832702da06140c489fe882702942094ef18ce20be2209c59d08253bbe129816d06160c341878937127224d41028edc8d8b094c0b6830b061e062c0c486c50d76155403081cc9ddb0b444614eeb8e321daa774c8d3116b22d40c2886a9dcf0b74477494988da2522772c11d05e93b8e1da833c9dc3139427a85d0945727ec51585130a1a2bc276fc4ef09ce153a76dc33d1b5a15aa515cedb1456283a76ec18b03721382515c30d06163a5411d822304a600c4515875f0dce05fc0d08a0694570c341858e95044629cc273859709de35c47648a23142e28ac21485bd0bf2153a76dc36d141d3b662ac8340910313fc2b542538d361a241298880888b018c2224a019402298c50a4ed78332138c0cb8ed580163612769ca5f0de21b3c7214a7b8c3e152253bc06300ca2a145318ae094e70c2c1868a6f815a0882534c30b061a0c3c0cb8017044213bc0cc4a6580c601e2531c30b061e296e2b28073039928be1d2856a932f15642704253932e094a4ffc6bb0dba05fa360c6c102f9002600486e493b314dc028819e932f0c341878df884a729a45378253077629da129c9d914ca27fc01b8d8b13b229944ff8d7f14d21a4434d86890a2e29cc2ca8a770ce6163c129899693ff29dc1cf8a2f13fd094e5348a6f04a619645314a2f94b628bc2868a6914de094c1118e4d0dc236ac2b7834114c7197c5314a6994d227645324a6394c6092c53d4a6994d23b4601b867a94d328bc1298223073e276453283c914ee29a44ff850d14b600b4726806514db1b7437286e11b1a1b3c6d5838300f20fd42b549d986d60dbc53680f113b13b3e02383529d9b0b5c4714881861e0c244404ecb8a2e0cfa764c30b061a3b1605c85af0441381e01a8d8a94b715647038a5a9d8324f403c4e4380c601f2703c30b061e15542ab81cd00e629a252fc2a314bb1564601493d8d9a1b8244bc43b1c0d224e21d88898a560d4a208c59d014a1042129c2531d8a2972443c5bd08731d343714253945e0c3c1848253044e297c0778dbf03e1094e18688bf04a603bc21c48858a320d0a440c59503e510e621c8a6d06f2276221cc25304ea28bc44b889308a218a407d846714e627640d88369110e178c0658eaf1c8610e2129c8970d121a5c760862d04a6299439bc51704ab00dc6c242538612224c52f88970d121a5c760862f110a119c2288a7b145e0c2c186842908623a540788a5d13b2094c12a81ad1102221c39b8888910b221413e893c9d87145c1a14ec194be28bc44b889306123b0413e81af14e6187c536893f08be24f2760c8931d823b0c4444ec78b4637da761ca6d1126117c4424ec1912e187c0788a7306f6276239bc7371c5d225e449830d0612233c14f8a5f04fe0a0444048959d8e18b2449cec11d8a2974185830d061228bc113822f0456297c53d8a63053e188c07789d91d86224c536830b112e19c453784cf1129225e1858309112e0be40968a6f09462252763c0f30c553b16185830d1d293b0e0d8822f14e6188453d4ec186160c340fe8e9514b93afe186830f1d7b01140cb4303860618ec3694ebb9cd205f2408cebb08060fac4084ebb904e0fbc4d24e6f8b5a39ba301c5df08ba180a75cc06d07993ade0b0812e9d6b046432784869d67021404380248213042c0848eb180ba016c0124eaf8bc6032c12d41238952048a4d9c40113653ab6421892b092a212a421c4930952210a27bcdef02ea122c0378113039613dc0124eab81b6113a754c5df0c0902ce05b80b302a93a9e11f8e6490333a9c41883e710313a9e1ff83e913613a96185810d02a9268608682c6904726841f9882293670fac4d94ea38b1202541f04e8f81963a3a750c2231d2a30b274fc3170e1a1c4a6f9c2eb1be538860ae8e209d3b3a7441883ef13613a7620183eb10313a6e0868e049d3316942eb4e638206))) (q (ReplayFast.packedGroup 6 0xf5c26e8979938a29124a4c34900ee047c2808027110e01941d984c9097604744a4807c8e5f132437286e10d9e25e225bc11f00ee221c2ab83b3096e28941e644b7936a140426484b9096e0474329872f0eb215ba443c02700ee291c443811f06f627ac1b6888515c5221e08f888706f627aa443ce99160e047c28080ef1626166408f868709961a542648ab70c5a06bc2fe823502fa382444349799b5601f42b78503823a3bd2133c0650a0224d4739826689bb140426589eb13da01942ab858f126a1d443ab8d8d0d9e0e0c1c2893907e6270420489c6804f00b4013898f023d01de03b802d14ad028e28384dc80ef26f44fb8b110a06047c52b81b10a0e27cc4bc8065065605ac28386bb02fa028c37286cf00ee00dc1ba8af280ef031408e807707f601f24dec0f1165626ee1bb811e8a0701941958e99163a047c11185030476295c554816b005a29ac05286dd0d7625e407789f692f3132c266803d00762c0c71d8a788a07088c74c8b1d023e053c34a8ac30a06092c1218adb14ae09bc554816b0a0e00b453580a50b3a063c36e86bb05461bf401c8a8f041609444bc8a788a072b0c1118e99163a047c2648b3b0a0616642fe8a5714d61b8c3a685bb0ca626de06084ba936b04b42648efa931f275c4e283611489262e0798a3a930f0c6c12282fe930703cc569498184de065a3e3c25114cd1cbe01685070da21b9c03e817d14d601940d781a51375102e5188e3b14890ec60ae86ad060233e4717434986920ec439787c708162256343869514a5102e74c86870d2a1324315840b112a11b420f89bc912b2c7c21684cf1385102e2648b2f162e109c20547c787620d243978e99112a132c2648981165e2c7c20f87c69303047c2fd8b17084e26da44ac5f91c591cbe08f8b13112a1cbc2fe85fb156e03cc58548958d0e1a5444a472f96263a64583842702a60504266872f1616270c07880a110451cbe74c84510e5d25e60ec81968f8f11b44dc845b1369141626584cd14fa38ec582440b88da26f21e5c0ad043d0ec658683cf1d322c6408f86990d0e132c2648b33076616542c7898f131610244c3438194e238ec57f4349823e29d454683b115da0f2c1d6802f023e141472a8b1900ca0cac26584c9099a2a9c4c0898312f21f1c19e840b081a0e0438e86bb09c200e41a489f4954f0eb472a8b1909961324483840912090ec654683cb06da0ec472a84c915ce11b44834a8d9caa2c1c5868ae3084a0f0c1e8890294eb0f3c6bf49b788da054c0a084c9099a266c4dc84cf07ae0fcc57e8a8d10391cbe0a984cb02822c1c5858b0d083e133c4db843515f22714050872f13d529ae283875293eb14746e68afe937f16940568243043d26ee566822b14d62adc54e825d1ae1135e28984d68e5f026c40f472d89a6389430447298756155c396872f0e521c841c280010631047e08f8aef137627d44df80f1164d26ee08f836f15dd047e34c86870b2a3a6458d8eab1376102408f8b0f02a605042668a75133a27041eb83f516022a3440f4a758d321a1c2ca8e9916363aac4dd8409023e2c3c0a9814114ea0f5c1f883f316022084546c9c5014129d62668401133d26ee74c8b1b144a2ce434386951376108c5938a5381e618b471649bb899a13244cd89b90d321a1c2ca89ba944b146412a49c5899613346d249bf9de60d6458049bb87e226ea4d3c33d1cd2135a08fc4cb0992047c58d84cd134e0e7400e8416934f047c58d84f51c19047e08f8a2490bb132442e89bf092a271208fcf05151a018c59b85590d1e05242648a530a1a00b453a82c7023e2a9c4d384b907923bdc57749a78ca62cdc08e84b5134e39da553cb37023e2b5c01684c9096e12ec1cf811d018202ec7698f011dfe2a9a08fcad7166e1a3c343814102922cc433b812f0cbe047c4254f0195ae2cdc3478687167219d411b8ef98cb6234253acb37099229d41cf83c716622b0609684b894eb00b459b850d1e0a2a3403185591d56132c2668ef9023a0304096807d16621b4436787590dca15bc1a0817d0ca62ce42ea8ac10c4603bc59389f5086a29d2560c6870d2a2b0431981ad01e227d277ccb370a1a3c1454685591df21b2c36886cf1b121d643728a5d0ade39341508f009e0b13242668f0380e615941ce4ef9805a299477c809b13e93be675580f11df13c06111865305f20c6c5608235044e2ce455380ad1dff169410f4ef786ae3bda77ec3c91de13bee33884ba9df32c9c21a8ef79dc62c0277ac65309753bce26584cd06e60d3c02389f4934f2cdc4d38aef1de22c3c1d98a249de313242668397072a00342728d8a9ddf132c2648dc29dc7132c26484cd069a0d3c276801507393aee0188ebb06793b6e1e1833c848f19dc123867283ab020c0ea4811899a132c4084eab9d561d3a53acb01034638ec53a4eab8d321a1c2ca49a7944a0f1459b474f899613343a789a507da271a3a7c401099613341f589a68cc31d3c3304e99899613240574e558b463832057c0af082d370e19a8dc29ca704b425d4da5808e0d3a6c1c49310b135ee3278119058d198e35286390cc529b62858eda945f014472a4a2785d23812511c6b50c6518c63588630943f04e47294a178db61c341544a1580ca155c5364a1389ea072a505c3d7101d281e35a862b14071a4c2ca4a019b4a27424f9c6dd02f9) (q (ReplayFast.packedGroup 6 0x24f649e817c89b71a3434284da960f01340ce4b03987a0dbc5a74b01853a154257cc4af0ce52bbe577837906d62d4a577cb5706de314a56dc119059125ce0288da692d725ac1f5897295af0c5456aceeb0c112b365e18cbb17612b2608c810f05f92afe157821e956f040c3a547198e322adc5a9835916a92ade1b3837318a11dae07d80e308991c665ab8c5306ba315a099c7630ed61c0c38c825b02660c52554c2b303952a9e056821c951f38bc67c871a80ff231c48f85b5123901ee2f08608800301fc000807a951b011c6fd4a8395060b6c16688ee9507238c16a88fe94ff2fb41d58bea94f30edc1df8bd2875b0eb45f94a758b7216dc4994a6b808e0d42530c0150391294e03781c880b300a402c418f8b3a063a50ac3a5142928c625a8e88800728ac001412382b2048a4dec28d1d4d0e3e327838e8ebb3afc3ae499f816a26f24c7c159133d2566289898e8f8700b40be4631861618c2034c24900d11f060178eda88df126c23740a38052028a0dbc031036d1efe0ab8e568e830c9c3a0471b8d5a1c6a3bbc08b0eed1e363598cf48f1713244ac47898f161e243e082cf0f191e2616882dd0f111e2e3df87c305ae1e2a500c7a907d61ec24fbc2f705fe043416449f580c615640dd49f388e60e6a4f6c0a9018927ae1c5808f07b927762fa8e9293b7149c294869e92ab14b44aa49ab8a2e381a415c5e104b1204e409840307de26aa409c82b07d6204a417c04f069d205e40b836f06c634ba40bcbb906ae2ec240ac817102a0fbc20289ae902b205c40a83ed105d25ee2ae839c902f100c20083eb102d202e29783509013012c0aa48059aca201440483ef12f5201620183eb10090fe61fc840308020fdc40543f993b620bc1fc880893b710141fd899093a30fbc4b449c993a2276c4e483611769276e4ed89d186de27424edc9c9175d27461bd83631a6127261b6835717751b0612981a503422afa02cc1a30d820162001c003141d270e7058d63033926f60a48147135b39bc10f49a7899a022c0aa499f892a134a49ac45b126908e60fe82389337160427e499780e211ec1cd498f8062269a4c0c6850d1a19ca315c6af0c5513160b284c51d621324746497982c2371a4a4c163064924e60ac8120926b1a9c75449138b36082a208c435082120864cf89c107e62082443c4cb0992383420b84e7001e3612421c31b053d1cae0ec82c6896f0d8425b440b8996133420544b78e5612da397ced5069d1cae39586990d0e14ec2ca84cd125a0fac489472b938a163c58144dd88522bea25bc37b096d133e26584cd069912de26584cd13d238ec4ed434181de275a133c267044e08c454a4267955e08ac549420d9336128c4d6407782de14044cb4061843a0b22013c20d00c2009c08f86990d0e0d045278e9900ee293470985950b1e133c4e04077823e3c1451a8341149e099c52185590a0227443ab86cf1baa01da133c3c70ab2018c2808327005e099c52c8e99149210943a083d50e3a1c9438f82a10e561b446d589bf00fa15bc51b849f08250d2624f84a913710d0677e836d1485099e19384311db236b43a0420d94ae0186013811f00c23b8c1b08b0280c30184013820d099213341ca84ed072e005408f85590a0e099c3708dab13a1099e2ac802d0a0e05f405181af034a274403187511b1206ec0e78da713b603bc530420d80c21564016811f0a0e0e7c106811d04cd08361cf80610ab200b408f8507041a099e72186d10eb22742106c02700c2099c1cf855900c600b408f850706820d241e4872f02fa028c0d7836d04190d262ac850713a21564031802d0a0e1a3c0a786870d2a1d443ac8d890dce29740dd817d1c9a028c15081cf035e069411182f505fa0c6c3398a6113c626fc022898086831a3c34384c9069219dc56a834112621254495434987920db456443418992127c421892684cf047c34c86870b2a099c2c7884684cf156428389d10ea21d646c486e714ba0b4c7264061804e3c140168a8f023e0d041a484b71516018428386990d0e16542c784dd09aa1d64373826689bb132424f84a9139112de08f8f05096e132425c434989920e7c1e384b91515018601685071e0a13242668061005a141c133c17d035e099c5404341805a141c78284c9099a04741a4812d06822a2c54083c7035e05f4030c6e50dc21b3c6d5807d00c20e742aa89d0869304740168f050d1e05040a4812f058e2a0c1a486e51c9a18d41158a91137e29fa1a4cf050d9e0d2425bc3c906da2a1a1a4cf05099213341cb839500c2139403e833f078a2a1a1a0c11d005a141c78284c9099a04b41228a8b078e099c37286e10d9e36ac03e8061073a155427284f50ade0d0432985d91521099e01680a301de2772106c9e701de2aca03bc9d7110a2252013c20d069201dc44383b30aae01941958027023e140474c872f04ce05f40d781a5096e24e449a84dd01de2ae249ac5010a0a24d41eb87511b1a0e0a26ec16b0b32137249cc51f138a03bc55a44dd8a02280225bc0a302d6140474c84cb099213344f689f913b6166431a8e3b13ca27a4096851f0976194c36342678692221c01380771d320ecc08f85010d321a1c2ca893504ce13743a88d8d07060f5c4bc420d869201dc44383b30aae009c08f85011d321a6434384b71292194c106856f0eae1b3c49c85950136) (ReplayFast.packedGroup 6 0x12bc1e6807112f508f614d868d0d0a19d416585c70afe08f4123848d0af609242be81ef04ea194c04c869b0d321a4c07d876b1bb625f41cf860b1e6619f42a18b0f1ab525f62e387938afa240233ec92f151e23f22e3c793048e092433e85cf0b8e1e341a181f312fa0f9233ec2491016091c34686850d2619d416582ef01f60a6c748848d17e619f441548bb91b6061445d4b0f9e3e301c62d8cb5005a39d24c8c8f1177220f21d0c3a1074e0ee469a43a197fa0e84602497d895e0f34199897b003e161a1f2c9911ace0f941f5897c9373348c1b68d149017011c40549919ace0f944c849af86ae0db468e43e59ace0fdc1f289ae8f0b01145b1449d893a129c4dc4335961e21ea124c335136237fc346868504923a3219acf290b2203cc7558f310afe15f42bd869302ca03040508f01010e3c1c3ca8b63066a2d243c28ebe9e4f23ec787c3eb11e5258613e828912c12dae5b58f2b0362068c65045318a6206626f5cc91174a068c6244c45854637b25f9c96b1c362fcc4964c2191e209f446b4b6f90da21f413f8868911b228444c827f11192d765b78c4518422d725b7cdeb184206845b74deb9732068c6434c21835a069c6104ca597862da40d28b56847b1a34342823c97eb0f1473a423d8abe3bcc174823d13652c3e5878870874b0e941df83b717e930061df83a5180131966ea8deb13e92f367878ca518ca068c5e64f0f9e1e2d740d28b6e9e1f06c47934f0d936237fa4e6c9cd11f5226e7878f0c911f226c447827f115d0cf6218833c9e6b23d441f82cf11cd3cce43683b110f12dae5b58b59034a2f22794c78d1e513cc60b482ef1c053cbe0d681a319113cb60d38c229e533ca40f94f2b98c206ac60e4f2981121b0a793cc210356319260fc289050223525a4cc1f0e522d6c5a481a9169d1ca639481af03422db2394c729172d307e79381b3034e06b460f4f27977e30540d58c42977f06c40d18c8496f30e841db8bbe96c714c46d34729834a2d8a209c729082516fe2cd85be96c32de40d28b609e4b1d34791c5990b7d38ce7198ba916a206945b24e339c6631340d58c169c67068c0d88c94932b172c2a74059807601623cccb93187e068c64047959cfa11a23c9c58913291e4620087b489b71a34342867509b6171c71447858f2a1e5c3cc84610f2a1e5c3c987851c661e42455c8ab08ba11944544c6f90f2386c4364c29804605dc70b811a932b1e340f945418a8615044ca4c11985206ac0d88c10985330a40d18c6e9e433c845d4836d17393c861bd836f1a2d3c7e286850118b534ce34286931a6535d66ba80fc9e3b155c71f4f1b805e39d211ec23d0ce902e62d780b89ceb15640318e7500f1091e3468685048d3afe0b28ebf01413c0634680a1143e021478082e9058d3c661b6836119c12ee616788e490071aa4401830095af177c56b40d98d2614bc06c896c92d725ac2008bb8939b27344224eab8d0a1a4c702c5cb0c5934ce2e5862e939b0b3c47549b39c2e3aac70249b18276052c050482b936627341f689b0855320ac09ac13505510ea669983a890073bac30347f990060b7c3fc4ea98eda13624b2ceeb1d5102e605c841a8ffb083c4b282c48fb3178413f8ad68fa71f6416d82dd0fa51f663ec82d90ff927460ab8f18900327444004f1985b22b5a78bcb5706c6315a3e7c7cf07d60fdc3e24b3982ae2b5a55fc69b0d321a4c1398155157e1a6c34c80b116713c562eb86729e27169410e4f1181160f7256bc6a915ad3c3e787837106fa2e72787cd1706e62ea2786cd231a2a0dd45d2496d8a5e0d322c5c4e30b1511564b6845d08a9162e272858a8f9f1f241f287ce9def1a6c34686990d0a3bda6d7c69b0d323bcc7068dae9e17002c00680969e13002c06247e18fc60fac3f04f0780960d42780c55f03913a3e0fe8e8e915722bc22c88aa8ed729ac3b54efb80de055222ac45512dd25b64b8846312d93bde705819e92d302f40124965828609ba4b1c96507ee0fac4b1496592d20f944b24ef586ea2d0a063c0c704e53bce2af81c69dc71a3434286749cc70b647314eaf830a3aba76dc2cd10d53b66293854c9dab100c3f84ed380320d4275fc0bd01863aca491c28d124509b627784f50b15035e137826d01ae369a529c2c314a60b12755c115039134863468693042e34841394e2592f60f32690c143059134660b9817704d91b6e712860688df131c23786390e761b6a4cdc58513350eb669083ad1a313a4e16f883a9d1b091433a40d98896111c06c83508f731edc3dc84fc8f671ec43d984fc9d1309fc03d4e5781a20a546ff49238426399233ec46508ba2482305c60b08ba115448e460b922e118c49146078c1619f43034e2f8a86219a709c4a1094624323f8c3eb0fe1383603581c89c1316e44674901920224441f2890892030fdc1f589009c0f0b744224dcd803a005c04b4d65841e368a67cc0db04e510de06584368e130a4c3164305860a178c3848eae970b2d6c1178b848d471a8c25184d299eb12a416e8a8e997716d46964bf387da2442513c20f144d2fb60a1827284b71c1412d4acd906e0b7447043af875e2b325e9c03106792ee61f68968967302d40aa4b378cbe196c6854b318232044420d4b2781b609c258ec4010fe52c6e018817e962702d455f4b0f87e221e249ec02d127a2992000c02d0002)))) (q (q (ReplayFast.packedGroup 6 0x38fc36e86e705a21b1445b417984461034520825302da0c2c186830f06123b145158ae5005a0cb411d823f14e6090c5588ac70b2e13d457a81a1038e14440bc8a850dba1b8c3a6840f083a3b7445b441d85a209fc2dd440f861a0c2446a82cf018220da206c40d04a60c2c18788b4881b0c3418588d287031434440876a85530c2c6f78ae10766283a127c30b061a08ec10c416b87720ed460640c98c3e37f2053c03313da049c6ce406781a20c3434f876104e60a3415e899e807f15642b740398072293a01ece731c8500ee26584cd022d00e6381803b13e200f425b89ab079e00ec4f88a21005a00f425b89ab073e00d42668a8d15fe0ca40b584c906fe3c145458b3300c614342ac80671c9a00fc2c68db30ea21d5c6c486cf037a01e403e80990202204402f8813007218f435d847103fe032420680a70e7900fe7828a8b166615642868a2100c600ec4f8802d007a12dc4d5839f0a2e13345468aff065205ac26584c90a9a205427684ef0a3a14b404c839d14e201e400e803f0d9610743a786bb09c2103c58c406780c6133437286e10d9e36ac03c8db30132163440a403d944200f45768737004d00f601d89f1144200b4289817d0dca1c8c01e8695099a019c59a8e55163210840138b23151a187c3ca406788521c0201ec741166500ee51086bf166a144401e8b0d007600b40be86e50d9e3c145458dd5166500ee7828a8b00c60aa4288803b005a05ac4e784cb0982133425b81a314e238ec57f832901360e041cf824f00f22ccc36585591cea11146f68c6500ce138432d86570caa39340ff85750a46285a1c0c52d1e0a2a2c26484cd072e2ccc00a8da7039e319201ec37f00aa054c0a084cd01420f3c402403b8996133401d803d07011afe5528a2515d9093e016816b0d7e1b3412747038e062bb2552c4cb099a0dd41ae811f022e2bfa381c4cd06da0d5c1b7811f15fe2a344f847019d322c6225bc11f034a12da154c59b0b322a947778b18847309ec0fe863b0b6a0aa4380823885531c0c38582a88e77149c04a8536820f126408347358e761cd214cc2991dd9045e295834c8227045c08943d987b60f646c84f159e2a0f82798c1190c9e0b12795c29d02ce0c92794c52b1d9d3c8e27584fb0ba13c7e28c8d85002213f278dc5150ba1167e2d085a30b3e053422541138226009278cc57d1db10f660a283d909153c560a5844e9e0305142454a15942a3932733c1191ccd3bb617783248c8f191c32584fc9da715f46c84ebf8a22109c32e82371e453aae04583e09d3707642934e978d6a1652746c57d132938261ec8f069bbf073c0fa45ed880a36ca2cec03500bd04161e48ed080cf362403381bd020a1aea105c59d0415105e23b841b082e17b47484dd180b637fa6b3c5570709358e2338c049abb0c342f5869e8a6f014429b4d5b8a8e151427e4d4b8bd218b269acd63033d14de29b83509a6737440c04d15856a3a5a679c4ed09ca153a65acb8317020d645bf4c1d8b6638222d3c5ab0b4e1a7a5fac5ed0d3e16ac22749658a5a06722d0c5a10b3e1a7a0adc15b0d5225941804abd8c8a0b2255dc0831bbd1c4e55e8abb02a91b5636a871306212ba62f385e509f927ee35b829913f528ce14a876093f70bb44a448bb8d5e19ca001c6b10afa25e400184b50b2a1ece76183d2800715f43588595011607b43bb8979066215f46c884cd0d6202642958ecf0006367408484f91ad9000e4d586530d22298c3d980030ce604b433a400394c6053434b86530a2a153c30f85c308963b1c1c9800309f91ece51989fb148229541df850b1e35000e0018ae904a60c343d9878f08be22ea574c02d16522ba4544850d17e918ae2e1862a964b094c52581a5164930162f4844c92db0d344b68bf38a661a7a5dcc4e509ea2ee25f4c0bf01760c3c71c8155021639825dcc6411e292c9e0b981e6961f138c6c24ad592c20f6a4dec4f31da5265602f8041008e0f824b9c34d12c30d4c0258d9092bb230477688d08e1b011c02f46f595aa0c0212cc2ed052e252209ac7150e221c14385813504b11a3634686810b291aae2a385451b710aae00a839a82631bd4379870d0e220aac09886aa92b712dc08f49578a561532004c00902f1248e6ae83691a95223678c8ce906ae33c23b5c50d0f851d762f789228d3317d459345278a6e25ca22ac2eb1d35092634686850a4e265433a423d847a1a6c34686990d262c3c69982491bb61542124c4550d1a09243428699047a2c3c4ad875d1a663cc4349888d10163a441a1860b12ba008222ac68d04921a1434c823d161e256c3ae8d331e6202643498957111a0e7c1e983cd101612bc748897b00e61dac22a895d874a2dba3b5c6530ed5256e34686850d2639944de82430ce9255e11e8f31111a240222ac8ab08aa258413e828908be2572446c5890afa07ca3c9c88d0f26255c4b3479384fa0a244ad476b8ed61e4a587c0f10491255e14089568ed73c643b549958b9e26524becd01187e0694640496b90560a244b543a5874a06bc0d48c1a874b316c0d08c9e87430e941d0476b99d2142c3b5479399e634341ad8cea8ed72f9c6578f1b19d119f633e83b7077e2f8233ecceb07722fa2269c6a709a5171e0d481af1839091e6418d07034a310211ec2470b8e09242be869b0d3208f42e7834302ca038c04e879302aa) (q (ReplayFast.packedGroup 6 0x7e221bc35717190cce5c6835b172d0cc61ae837519e10cbe2f1843680372ef42148bb680271f3c00d801306620ccc197805f1e221f12197c4e90f9e13c42a6832f066227223e7c8b310b21f3a519c54d0c651f16197833307420f343e24a2b8d5e3812510ce9f0edd252635b86b503ed10ce20484328f970b8c4a4415b8b6e0a140ad47c989460ec239ac5e104fe1812083c4370e6a041a3e2c7c90f961f1221bc409086d1f2e1f887ca94370a2467a4a1784f23aba50ac3771a61283e0a4869e93ff144c58d47559e4a1d524f8c10d0581273e1ab836d1a9126ae2898eba92a30d5c62b494f80521434440817c9297327c0d18c5a922706c40d58c1a91a71a2c340862e916b1a2c33a48b386620ccc408489f82720c9244bc16305e2380a42cc32f06660f32409cd531a7a10a46ac48118afa0f6a3efc0951b2504c610781308fbb08dc61947c182be37c22d5c5ab08291e7e0af8ea48ed715243b68e3688fb1a7c23e832a8eaf173429042b795920adc6ec474f84e2129e29985f51d9d12861488e268923124425384a110b11cf6038839c8e2714cc2f48ece8e070fac4a847018afa202a37ec23504623492366c6af0c6511ce23984ba8d971abc2ec45a38b46106a362c06b00da159a35fc6930d0a18ca35ec5c30b9213f225bc6b7096d0236187808d00e20552359c6b3112d07160e481c50d77158c162465b8bd2112a32bc7df04fe1f7232ac08b1da5152606985e908ce112a244c52d08d9121e25a83d288db034458344138bea33e21d5c47b02350d2e2a38ae8867f01cc2b281c88657169c20d42f989de139c2a441ff873e3b420ddc5190bb1063e2f58a32831b115c304418b841e38da0c3c57d06960f820bdc6b71e5505467548da280f3139427a85d8800b286c59480051512018c525818b005a01e437286cf077e01f203cca4b165201e4129814d02a204fc0a3830d061205ec3b58b2d03422c944ff8712800b2ca4525802d0a1a061c0c5800515a201e4185830f0612296c58482f700ca0ecc3298e7683170014568807906160c24772417b82f639320c3c30b061e15642ab8a8914b62c220bdc07906160c3432a400594960c2c03c830d1d2a2a840028009006e05ec28c8d7f073e061c59083451652286c584850d005a062a0c3c005001205ec28c830b00f20c3474a8aa104561a440a3848d031a061c32f8b28831b0b2c34886890ced061e24685d91296254c2d1848f090e253a0bdcb2d061601e41868e95154208ac16586910d122ca433a8ef880f3094c0a68151027e051c111807915423b2458a818716420634568823b0486292c3898b2d03423afc288875f0dce05ea0c6c079047e2a820c3c0791542061c11f8ad0830f286c5948187165a01e45508223000a002432d8509006e29cc52584e7067e0d141cf8f1d1611061e03c8aa104460014004830b061a14642d28a1b0442292c007834516520e0c58440799496088c185830f00f22a2452d8187165101e603c8ad104a60c2c186830f05463ba203cc253029a054409f814714960914186871304a20caa002c0051651001e21887c0800b0c2c0038b2d000a26fc5504005800a2a242ac850b064e094c50d83c5005e018c5258079023a390c36586cf1b121b9452e89f5031a060203cc0051512286c525818f15a2018c01783c50ab2142c19382530376362452e89f5031a393437286e10d9e36ac03c84050ad506360b6820103fe13840c686ba83770c2c18486dd0ea2060401f82230ca60be20c7ca5f0456362436e8e4c800b00140178a1a800b0014568830f0616296c58483ab000e2cb42858a1b1496062e03285570456393471f86dd0dca3634367838500fa11ac16b8ec7031e2c52002c30f0616296c5848007165a1a440a3800509122c847638b1508da1094209400786160c3c32b8429162a3b2455086bd1496001c5448a5b030f2c241c18a1a800f292c018865708522c547648aa10d7a166c285832704a605b42ac81810dba362437e84e10316244c00381bb030e0c34434418b84a6062c4fa8a1a8d7b08bc5254657876e292c185830d12b2088c32ac22f1d2a2a8231cc1fd196d16ee2658e708aeb39bc110456f83be369a2aac5110d7915063528103093e39fa29ec4e309de1762291c199032e13b4530423985aa08e2260c1c500d63bea25bc2930bd618ca1c1c50d070511162228c0f076e2ffa238c0b909b1082e1de83bb17f90296052820a888b0ee41df8d46883b1a4c3c28270881f345c1b08d10881b3c8c126416b876e05aa1d3c541114214f444f4383805a2852154cc0118120e9c6a7420589e613ac2a5420389da13942a4418982ea2c9a0bcc9dd0a4e1a62098c5eb04dd01a6108826a80132904507802d14ee04c4206825306160c3474a8a9702f2002445f822f044e2bd4558806910d100260b6820303fa06140c4879f001105e6186830f116207f44594131941e088c52081311c9a2bc2098ca7706120c3410288d5061e22cc111840d14820c2c36e86e11b1a36ac0bc8a851bde071c5708af10aaa0aa428683831c7e359c2b581d505a218e40984179861a08140bc8a97081a290412982a3158e0914558832b834221a2102c179152e088c1298251156208141228ac6840b1034102820314820c2c187830905462a146f781c715c22bc4507855506560aa42868e4d005a) (ReplayFast.packedGroup 6 0x93e088885882630a3c09841878126061a0ebc02d0aa9001e287800683ab033c6e840d58d6e0a62034c0d500d1074e2f2862a83a302b412741b58026073c0c48e3882d3157c6d74161850a2742065c4c70609031e0d68bbe811712ac24e408382ae398a040c6a91d1101d63d8816100ea004416580810f76022c7108082811706240bb817308261e840c282530e2e1c4438786f315761ea4045865506fe0fdc3d38e151b0e1ebc07f84931ca102060408011059606243d687a1030a032c2f180831c4209f412d871481030204041c1ef0f49020603a80110596388438b874702d205743dd86a30f5501d600882cb031213ec0bb8023003e13e40b982f1018e000c3d287b10f5215dc0418075030a1e8420981691c3612341f380810f4d05a60bb817308261eb43d884fb09d613e4279845b0dd9020604083ce818f004417883028103031c1ce4011836a020400881d100061dfc3d8816907fe1e9a0e8c16905861e9a0b4c16903731dfc20187b082d306d404086b10022360425a801f09f2000c1ce83ce818f38043c540818cc22a8404080c7031205dc0b9878f030a31d40fe840d0f39031e0b487a7002206d43d880c7140228c43c84169802206d43d880c707fa0f9c3da80030f5104de1cf812f1ada0ea46bf86788203022c6c840c783120b543c78011036a1e24358808102f62a840c4818509f605dc275817304b21e740fe8c13046e175c63c4081836a05dc0ba8e170f4501d67108dc103ad0046008817702ea06d470b87cd14b61e343d240118f621e1c0ac817702ea06d470b87a302020754008817702ea06d470b87a3185e0a9c0c48173182e07440e980750f42020425087a48103130c0c4830702ee05cc3568e210e2e1c4409b80c70da501d62a0818880231ec43c3815902ee05d40da8e170f4607540c4801f02e601d40dc8c75054e12540f781690f6a15cc3c08c930cc61be40eb8081002230a43d7825309f6008c0b987ab0836323c2048d870f5900460da84eb02e6004425787a71b162f6464b83c51915198e36b815902ee05d40da8e170f46040409044958f0e06240b987a51c421c5c388870f0de62aec3d4808b0cc219541bf82070f5e39243d38bd9077e325a103c495040d06e60c487b902ee05cc20987ad0372128433041b983de1e943c781a1034a198c3db845b15ad01d60bb8175036a385c3d181d5031206e403a81890f2e1ee62a087a08f2f06240e784a103e101d63bf878702ee05d40da8e170f46194c0c481cf02e631d45ec8075192e143471f81f103fa2a823c4cddf031107560ea87b90f1e07bc3cb817702ea06d470b87888f731e3c0ea817702ea06d470b818902e610343e68c6d150a06143d0479782ea00640088a8b00be2dd20eac17702ea06d470b8189039e05cc3d287b10f1e07c40f98a5b0d5a31b43cb81850e221e84379841303aa24e43bb87a88f131e343e64639859a09dc31c46ed831e1ee2181c18905ab073c0f842c38f520f9c3d841b58f120b0c16a8189039e05dc0b987a50f761e3c3c387a30f621a941688e210e2a1c4437686f30cc207c40b0830304a631d455d87a90eee022c49c84130f4209f40fe8c7b0f3a361c14d81b50a861eda49cc01909e60d4a181c6f3031205dc00c817309e606143d08413060607543d483530eed0c0e0bb8173031206143d087b10986074c18185dd0f7b034413940c78bba031a3cbc17702e60c4c71082750f7a1e5a3c4c2c305aa04743c487bb0f4a1e8c3d887bf020212a438b86d71271198e0c48173030a063c3d046618312073c0f942c38f7605dc0ba82c1021a0b0c3c34637805e390a161c2d505860b743d242c383122a5c1618541830a1e3a161c173182e05dc63a817518da0b0408682c30c6e122c15082d50f4a1e3c3d7878704fa127c0ab85410cc2198c016822f0a2234cc52e42d582ee05d43c782d505861a0454442d583122a843c7818502ee05cc3d1840d05aa1e740fe8c74952f2a5c3d04aa189421e82542c4eb02e613cc0ba8c6d184e06940d08cb3150a32a254bc17702e605d416182c10d162fb209dc13b064912860bb817309412a2e0b9817518da068c613440d82f61032544c18909f605dc27581730f76059c0bd840d064a1edc2e9879d052216d43d0818518f232641158c22950b0a4c2a54a77839e36a2539c1671c051ef613e8e270f790e961d2897c94bf069c60d440d82ee0a5c3c6840c8f9b1e743d182d30f0d0b563ce87bb05aa1e8a3cdc28d02ee05cc713478381a6358a3c0c4a50f5506263cd8a5f03da06243e6878307d61e023e6c79b0312100c1f787cc94e32af417a4a618d62165252fc7b50f3606243d483f10f61296e3c382cf0f45293e5eb8bd103462cf22b4c5690f75062604a85890311041e2f18106949734a4625822f197d290664c8c4f03462eb2245c1190915160e2c181e69397004c0b280bf1d660282269c1590952134a459c0130d56376a44fc68b0d060b8444f82c490b3085416441b5943e01540da48178c1e186c34f45e7945e129c3b045398bce14e2330c6a50cc20c4a3e7c81706d61f3a326c0130c9219346ad47cf86f20d7c5d7442b885e108c69c441f885a10ac20f8d3a8f8b126c25684a51395122e0bb81750c9e0b22242c48b090a190c25f435b86b62e741b48d1686b70d741ad8ba889e30da467044e9853a))) (q (q (ReplayFast.packedGroup 6 0x60c138816d044604d401c868709923a6411286d70e1618b401d87370e1e08d41188b1f15562c1457b8add065a02b474a85250a2604b410e82ad097612e459d85971522194c1cf85590d8d1c3e11286d71d32088c5248a59146e290c1198e95085228fc15082ad13fa28d41ea8a568e1738b413a8695029e060c13882250dae04d401c822302821c3c52c8a37046602b43858a3e8e3700cc062470f84ea088c09a8039029e050411a823115562b74056870b825a099e062803301f9089613a8135007235c44da8267146e089451f46fb965e08d452646f9869e27a2052cab3029e1a541378a991bae1f1c0524355899613341aa46ed846a28da36bc229044e29621aac52b06a91af635e89ef06ba2baa369c35f06c627ba331c66315ba08ac55546c193f208bc4ef46bd86ce0d644f346ab8816275c350c35d148510b61bd8361085a27ba33fc02713f9198e11782371529124e24988ca8c7b0d5c1b189e68927233424988d08b7f144411785be8b9b2b8c7828a86885b271457e43d793fe144c7348bd2874717344ce4135826a28941d143c7953a0f5c54d43a3874612341e9434986ea047a09ac135091a1a3c3438672826b04d41e3834910b90f1e26487c5078e123c24c8862878f13243e288610946217a1a4c13509920d246c1885a869313241a4420d86da047a0fec61f1c5904d60fe81350c7a0f1c24c820d05e624c2106c63d026a07f474c866305e2083446688fb1432009c2168ab9050621e2216c4cb124219fc49786210c522c7c2168b168cff115c0798b168cc704d41e384990c7a24c21e3c3c70c7b04d424784c9099a0fac487413589922464331891f03fa0b2c17888f50996245c17988c712361ab417588e70c7a057409a88db029e1a5433f826f03f6288233fc4cb122e231c356863d02ba04d446d82750e361c5438887650e161dbc14a891d08b624d4117859a8cc7124c48d4661953e10d454d45e3945a08bc5024409923e124c48c43158946123c495420d8996132449089270812246a0fec1fd091a052475b820d078e0c5448d43c78992249a18ac49912610836266820d091e124c4d183f31049083626484cd062a0fcc1064315903a128c41641fd891a1a3c3438676826b178c13b81fd026a0c521d1c3a3078e24222cdc98b14990f1e26483a31206123c48343c39b6e214c2478850877716642cd8ae71dde2a621d1c3c307760e8c58843c39de20f0c57983c714210f0e1e083c31451191e2308e228c770a542f5818f0c6614b472e8da71ade1d9a161c5c50c5d0a2e36082c282770a2c44f87fd04de1a0409d45cd87e60fd44e045c58b9a1714065462b8232193c6bd82c5067e1b24733459f8c862be22c3c5e90c5d15de3108e808ae7007c3c745698a2a1762027c04f1011155608c864f1d6a10641624541899a228c1f588a88a7f087c616452f8306382c296895a89fb024c01244fb8a8e193424a811a89f3190c33a44db8d52020413f85e10265131e0a885370d31131634986850c59130e05d89ca894314bc5f9401380261af21a5c013069512760098f1e892b004c32341138026044a245c0131cf511be00986aa8857004c574440d80262fa21ffc0131ab50ff60098d7486ff004c26d4311802625a2183c01313350bbe00984c485db004c758410980260422173c0131d650a960098e60840f004c2c3420580263a1a091c0130eb504860098e288207004c6e74101802636e206ac0131aed009600980248197004c27e40758cb2135200fc1b907fe103421582530022062418381030f4601d413a828104fa1edc3d281650182035418f81ef0f0e1eec3da863b0ae61a8400f80230f5a131c2f186d30cfe1d0c37d8abb0f52048406587b10d260ff43d383870201048622887ab1c461ec2065c4eb09e628ca011c5e908ce092c317401f8f761ed435081890ae61e1c0b284fb0046007c27c87af0ca2046c06587ad099617a4069878308ce1a7c6ff89a71015032e0c483070bc611bc3d5407588560ffc008817300ea0bbc18d82ed0f761e1c06587af093e12ec64140cb80ea07bc10283ff00220bbc3dd87b50d42103421581030f4618ec0c4857301961eb40b9831b190e15a43d3817518d605dc63982a505da1e1c18f8223059613ac27987b1095204843ba8de70b6215346a541218dae05cc60a80110596048c1f883830f520e1c63f407588560ffc08187a300220b2c0c481cf03e61e9403a878702ae0c4438b87110e1e1bcc55d87a90caa048470a87a707ee1ec2090c37f0f5e18f410387b08207004416582e705d2122c17087870f761ebc3d281570f7e127c08187170dae04821ffc40d00220b2c0c481cf0f3a09e41ff81f303e21e9403a82f50f0e122c0ab87af0622125438b43ff881a1e7413c842b002213ec0bb84eb02e60c6c1ff8c7303fa08bc3d18c8905ca1762206c17702e61e84206849c840b1edc2158189039e00440b987b503e6081429f831b190910ae2158189030a05dc0b987a1093b389c3ce8011059606240e7827506360a540f981f10f4a1edc03a86a905ea1e1c189848b0e2e1ebc24ac6d701061eaa215c189030a10363cd87a087ff06240b9818504f23052182c4eb09e61532181cc1116c22d2a16ac23d14c10b0e1298a51035228e2153c147141d0a666c289c8851f10b4215425b8996167a063c0c70e51) (ReplayFast.packedGroup 6 0x376a102c0010c6107f60008e6e83f7000475240b3800202ca0f2c0010409010e000804282ff00040f2416f80021bba0b6c0011b95040e000810282ab00042b8415380021c9a0a7c0011b3105260008d9681530004054414180021a7a09ac00102a9020e0ab82d90daa020a08fc28908c20ec2014c42b0c5d0006000820d000200a42668a8d06ae0dac0788afc8073163c6d94027903225fc40683f3132500060138001026a00e408f83c90282099c5264141800200a476189ba804f000401380290d0e132c34a84691d8603ec316411f80023a140144001823e2b8c579800114220e0c521411f94222bcc1df802715ee14247828a87099a047c04c88150b1a36cc0a08750823f284408f8af30002029452141419e0a2a1c5798559004e2bdc284816f142200a44e28adf02a60eec6c484e113ea147429281cf1cba299a052ce4d005a3b0201dc4ef09ce1532013c03b1422395401d8ae7005200040a784cb0d2a13340a08aeb004e2a3428a8adf086a05240b880ef014a09bc54c8ab30dfe375c3988a670822094422f895e829300ec5758e5515ce13340148a8d15be10d400084cb0292253422f8946829304d401c84c90b9626da0a0c1fd004d047e03280630b9900ee44280298052132c01d832708d2289430f820d13cd00ee0b68275029e050407e816d04ea1a1c34a803b0292221c3ca87370c5900ee014889500760ca2014c327023e05b41e381ad005209d4000868709961a5423485f90c5a00ec74c8737044a14440bf86e30e9a07ec2de834106ba13720fdc3bb0b320d7457d411f83f608c451281fd023e0d241a342678002099c59543c793ae0f1c08f803b0e6e1a8452243c78a7619fa1aac8c3151e23320b6c32701e605b21a3c37b13cd0d0631e8ade865318f44f4432783f608c2133ca1d07062c2a118c231085a047a118c03b0da62bf20fdc379137600ec1af89e882db278c2f1803b0e6e2ad41ae8ab282a70c9c1948ade800308c407980008293132c26684cf09c61cba000c001026a00e40a9812d02da088c1338341029202b4062800b03f6132c26683730df107ee5088adf06aa009a0a4c16d02a605240fd8a370d820dcc54c4341800204d401c812d03f6088c01b80c5015a281454d803b004d099e00081350072054c096816d1d3205240fd8223099613341a386bd1dfa00dc06280ad15562a7c33083c7084626620b6c153000207ec111813500722a8c09680ad018a28740058037004e0d5435e8afc82a703bc1184149800204d44da8038800308c40778001046207ec111814913be16944e98577004d05260a481530462009c0798a1c82a705241be811e829300041ea8230800308c40fd822302a6296455580ad02da2cbc1338a2d01de27e40a48341018a04741b98af71d962cec1cf850d013600021a0c00b006e0d54112414982a6296413381fb155608c4111868f0292068c2cd8a7c84cf009c516416d81e608c20a9c23102da260c11880ef04ce108c0b6850502a6132c0a089e500762b2c50680a1086a026c40d416d84ce08dc0b68a430a8208c41b983408b3709746fc872b1d2905b611b823102da27f4077859b004e108c35542679d32292458f8237159d08c60b68267158a08c45578237147508c60b682230d2a07ec549814f0cc609c41188e948cc705b433181fb1526088c3638231854205b434e8a8103f62a4c1338ac50cc613242658dc315721cdc5598ac304622822363c0ad026a00e4096852d0d8e0f2c17a84e703d61532363cf091b4d1a760b681fb1526088c0a78695055a3a541e5827109ea1cfa331c16d0bc7009c504440b803a072a133c16d03f62a4c0a7869504ce256c0c182711ae1099e28a816d03f62a4c2d28177044604d401c869d0d1e053c34381490d2a26d46b889bf04ce09c20fdc16d03f608ac51d80f30cfe293407789d700760d9c52241fb83f6102c0b68663147604d401c89b50bc6198c52c85411d32292421180ef13ae1aac1b98a428d57275c4fe81350072054c0a084cd1d960f2401d80a1148e291404d8a0a8cc708bc09a8039136a05b456281fb01de1b0409a8039136a03cc1bc8b2e8bc7009c09a8039136a07ec2f1867e8a8305b42cd440b8816198c51f440b881614160138a0c881705b455783d58446188476f8e80846310a41ea422593f22bdc1ae8b0482db05b4112811f0352256a112c2310a2a09d4111813500721a74347814f0d0e052434a8225136a346413782710b4a26fc133c1710a5e032c163861f038218ea118c16d050e0a0c13a82230d0e1a542a080ad046200cc07886fb0c5e04d401c868709960504062812d064a25bc4b8845312e908c62a080ad02da088c09a8039046229644eb8233034e28fc0968504846308d40d689f882db088c09a803902da102c2a080ad046229641198a3f025a099c0788505818a00dc3554267881604d401c823114b208cc51f812d0a8202b413a822304cd08c62058541015a04d401c816d04ea088c11a82310a0a2b7409686c704cf053c0a082668d8f04d401c812d01e203144fc803706ba2bda2a0c6d70dda2aaa205c16d12b607f40b68e55099615045268a49081610d443a45418996133413a8695029e08941388e3b04de169411182310d8e04d401c8e55099619c45698acb159e10d42a046c78d0e1a542ea85690c6505b613a8695029e)) (q (ReplayFast.packedGroup 6 0x23ec59c88448e932a3c47a874910751e9e22e84a70f4e020e47d8845124e020c48d47a788c2116c48b44a791fa212448e80831251038e068830b02ca027402d805d01c604d408a87a6849f03442b981ef05ea19140b286b103da16543b98169049e1ee42538111814204441e944a7895e031400680371c490aa60f78573125624440e98245053e0bd4322830b0d6207b44a1820d044a17d41308cf30a9e182c28a8673091a22ac46480d10ae6027425382ef05521ddc1ca494392561ac43b989008f7302743c287b892732474232891a926f0b5449541d38d620a6c17a88e703a6165450385c9024124d625a8900925724444c34921951e3c3a48ccdc9120124462b980ef0985243e2508000920f16543b9897a91cf1ad42c886150c79236e38085949167287c45983ce9193287c15488b3867e0b2224cc499124d22ae4848e1b11e11fde70687f6915331ec0d28cda914f168436348a5802204bc019848a8ae3287c36b4221857a02d41104113822615c2451c011021204bc07780f101ba35a4319489f972a225668381b11881222e17f82fb0937083c3c34491878626344c2849b10a90f0e24883c2910f11446dd88aa90c3369c50f804c90bb0e2c32a435f86be273c69783611a7d0d7e1b5835f142921661b58da090a731f461e81a519d10ee60d481af18310ed61da83b917c921462bf8784905b20342924825885618f240ec30b02691a6e00880130ce91a26344869b0b29206640c837b06de33a240dc683140520665c5881786da2e5a407c8850c59044601b82e681c705d402d80e3026a108c0378110901b016c084880b8b420bea404cb0f1cb9174627184ef0ba11ffe1ce847b07a51ff6038811307391fde0e4806f0d8d03562a286b51bf2396406a8019064d1fc65cf835f17490e46012839106960ffc1a4862e804b02a401247ed86d600223f5cf1706f20d7c5aa479f8f3e0d7c1b58c508fc32f140d68c5c8f8f1f1c53f47cd82ea037c0548037026a014c03780248f8f0ecc68947c5897213e425f47bf98b606cc5ab447f8286113c23f841a8f772d24145852f03311ee66908abe8f6f1ac433a47b585ce07ea3d8c5ad04991ebe6c885368eb71d6c13745d38eb639922dec6b9061203242e986670b79024609e814b012203f4019805e8f5b01bc55447a382ce0c2465c8ddd0f45159e2b380ca8f5701bc0e547a98656113a3d3ce59004a1e4412747a58a8a18f408182fa8baf0d242eb45d38a2a0d242e947498b6e1d223d1c52d06810c4606183108f431a4c342862e8e531ca45cc479f92a2314a397c72f0845071e2b181c68f3b02c410e464f8c9e2b6a15ac78f064d071e15a81c68f370eec700404f8d6e013a000c00106a5025e00e80968f2f01340cb47918d160ac4139466f8cd219ba3c7c68b056209ba3c4c2fb047a0bd21a7c001069d1e1e1468e648f0714bc0ce45bb8b7617c40654781802613123bfc16704cd0fc640783f1103d1dd60598e008cdf19bc0a04473897e11cc1e6476f89420d423adc5f30bde032a3aac56102811d0e308861d02810dd65ab8c5b06ea314a39fc1fd0bb51cc615982f48e5f0acc09a472b8e562e7c1ab8b9c8e570d8c1b78d108e530dbc67547278022040437c46ff97120dbc668460196e60dbc65545ff80d6025a2fec6ff0bfa34b42ff8d228bfb17f43008d248e1f0db4668440f935e103a385c70f0e162ea2387c70b06c63472385c36106f62e7a384ccdb06f62e2236bc0e101da04d21adc35b0dae3442381cc071dea2fda37fccdf19b617ec66b46fb8df21a2c5154485890a12e206ac18304a604d406a83408df3172c35786748ddf33cc0e546ed90020fac3ff46e38d161a0431646d79a3a0dd45cf46d5815a0872369c42b02051b1e07280f702691b0624581348d7b02b401246ab892a1982350c88b117e230c13f88ce8d3b1fb43f5827f0fed0fbe1f7869c8d3f3a4430543ef9daa0fbc488469d8fe21fca34ac8790d1f0fac43844ff89fe01d2343c6970d1218ba22ec45d119d19fe14684fa843b07f410e44fb8ec2063c294854e8033005c00c80150a8a13ea1f6c67f07da1c0a33fc9450802250a331c5911db119862b0839c80cf063c292854f0a52019a32fc65f09a915b62b687e88a13142432c875500e9073615f81cc8c97190c08d463d861619340a040a580ca0292318c8d1106a230c4668a1b10cd1176232845d1299178e14e86b70c5d173608a80248b7b0c2435c82248b4f081417f45a1822a044608880248b3718bc2f2821c8b33233422c88c88aef1f841f78403114915d61cf89008ae301c41cd456d880623322a0c2e70141149618680d10269147605e80c3036914160b28089026913861b78dc487c70f8c20083ed0fc63aac45243e3915a1f941f58eab114d0e4e1c9864b1e020f8a09dc20f05c204ea26ec51317a5133e0ec833e809b01340248134899b01bc09a404f8bd61c22000c001009d128600084a08997000445944c98002205a046c001011911f6000847c8657000419544c180021e7a21ac0010ad910b60008936884700042604411800215d2033c00100cd029e00080a6881b00045fa43d5800226b21e3c00108190eee00085a6869300042d04347800225b21a0c0011a690ca60008de0864f00046ae4267800227b2128c0011b3908c600089c2844b00044ed420d8002) (ReplayFast.packedGroup 6 0x27c0c78869022604440b0800507ee21bc0e1857482c3117c439411390da09dc43c8e210e2a1c14228846718de21cc43a84a3094a3a3c43f883305d621aa088c6b50d7e165204fc1ed0c2e2192011c009010615cc0f781ed0b1a008c145809f02ca05841cf811105fe0bd432982a1136202846ff808708a21cdc72c83d316ba123426a84b90ea2362408982870512230a089cb5d149e297439b811282c3020c004828b013e0e4429d80230ae607bc0f6833b01a237fc39b84510ae2021404382a51cb22d743b085dd02c219f453c83b7077e06b45a04161918a23c4485816110790cee04180090516027c29d802303de07b46fc86a116ba26c45278dff077e114445c88f1121614bc46b411383da0f3419f8600813f0a2c29d80230012020c0f781ed013e02747618e5f00ba3b7c222841d0f66123408984b505ea0c2c133411383de020c04f809d03da397c76f84450d42017402d857305ee0cec1858d87022511162928b131c4d107635084da85170024041841d16920a2c0b2857303de07b42e0886101a2138c27684ef0af617cc261875b0b4e0f2a20ec0230012020c2b981ef03da027402d805d051610743508ebd0e9e29843498701088a1a7c3c4875f12f91a7e0848250888b114434f441d813a05942b981ef03da0344222841d14c11d3e0f68ebd03de1a84145805d00b602740b2857305ee0cec3af8d870c1625f20b4ca7105fd008e041802302d20e4448c85758a8e164435a857303de04443d286131e1904460b2812d017604421c8c2530e9e069c0d089d482d3008c004808303de05a42ba81c38b2215cc0e1846f086a0e420b4c1ef004600240b4830b05ee0bd4001890082d315142a385910ae6070c081871302d1070e0f68e5f031e017402d809d013e151c2c886b50ae607bc40682f7026a193441280250f3a070c4fb457586160bdc17a84b50f65008e35a8009010607b414581650aea2d2401185eb1c6e18b42d28b13009a03922bac05d013a1ad42b981ef1036165431686330af215ec36380131019008e0f6802281cb2d8c2ca40238d6a1a343dd400981ca1cdc00480830046039429d887d03de21b42b980690f261ee413f857510d11ee635483130e2a1d9430480810bba3a9c434479382ca221a30bc1830a4e2aec3bb887080d321f40f7886d0ae607b404f809d1cbe185c13f886900d21ee41d083cd10dd185e0f68e5f013a027c2b9867d10de1ecc1e687d903de21b443e86a906261c543b2853b10d2185c228807a8013039439b80088c470d8c6284009801215cc311400980120394041857303da027c04e8e5f079a1e4c3ecc0690f73149403882ec8f27008c0f787930f4f307c47e827d11bd1e4e01180e500121ecc1e680f10c2d1d7e18588a68c2f123476f85730226034c05e820905da112442e8a8c822707b40f7853b1e52182c3bb89210c2d00260728023010615cc0f781ed0012044c2bac30d01a237fc06180bd05ce15c2089cdf902261e4c19ccb5d09c20edc099cb6703422d4a089cdf90a761d245ae83b7117223c448588d706d61aa42f08185026601ea004c02301ca020c0f68e5f001208fc713400980ba016c0f68e5f013a0594679853b0ae607bc26d87930742044c07885751b0e00140048339127115d679487770ae9136e33e88b911e2242c46b818518fa0dac26d474f84a627840d18a388e9337145c546878a4e1d3a073cc3f1a0206c45c940e581ce0392222c05d1059039e16a81ef1036030444540e58ae6039c07284450c47059406180bd0a8111162b981ef013a00d422240e58046020c0f781ed01ca188c5a485271391188e436887d10d209fc40c45c196920a2c50f8796897323f470d892e888b0b54406844481cb039c34480e500ba016c04e809f0ae607bc09a88a7101a04243c48a60888b1a24363433b8916202a179c87907ee21ba073c2d501063c3404e857303de1a2402e880d04a1008e0738591010615cc011846f05e60cec21a80f11b7d0cee2e58f0d0d0e0e42179c0230b96039c2b9846f1176123432985910bf2088c04181ef05e6114421a8ecb001222ac222833b067217043af86e709ae29e452a42f38b9615cc23788bb05e61a1c786809d01ba0bbc25c402383de039c35a85910ae6008c309863d09a3030417d402381ce020c0f7802301820bec1858f0d07233b0c0ea81650b221ad42b9809d00ba0e441e641d3835a06845b4402381ce151435a808303aa008c1a981698eee2402073c57301061ad42ca85790af6171426240e38bea11a2041c911125607bc0e986230106164407182f5053e17d410240e3810614ec07181d308a209d40f781ed051a039c30b84d11241039e07180fb1b91020e071862303a6039c07d816508a2244449586b104ea07bc0f6893705ea0a7c2fa85950ee6054c2bd8169010626044808a1f1bc612741e94083891a19c41aa80831201129e75a84190c9d020e2cf8083094e2a3c47a883b156e23e2311c1d308d2038a30bc8fb117a21e446e892f0a5f061426d44d189a20fac47989150fb22362154c1830332093e129852e83a7038c228891112561ac413a81ef0536185c31182f5040a15f44c0848d06aa2484041859f1201038e488892b04ea15cc0f781ed03a6091417a829f06161914154824f0a7608342ee85f504c2038c459848d095e1e9c1aa84a70e92))))) (q (q (q (ReplayFast.packedGroup 6 0x23543158a1711f21c1c39c832e82c30024165800503de23ec0408157118623fc16f883b0d6a18c4541810d061607b40b2863b0f2e0c4a0abc009059615cc0f7815711fe1a8c11e85de82af07bc2b98009018220ec14d86b505ae238c18581610b221514326863d086a17a40ea815682c307bc0aec6b507d61dcc479415786a60fac207408183de001447d845f11e9001600482cb03de07b400282150a7616442c9818b02ae0b4404081610c8a0c5c0ae800305150c5e46682cd11d5058616882cb0cee1edc24683b1117a0584180c3491d01055e0c582150b26164429d8005001207bc0f68cf301020304165815702ba1e9c1448e19041e26ca0aec15d076212342d34215800a00241658081031608541688301000a0854168818b0102002416580030ac2185a0abc9cd108a24bc102815705121aa42a185dd0de90c062b08554842b0b54040418b800a1352040c005001207bc18b818b071e0d8c12d821502ba1074144830107621c543b285430102181c304865d0bba212c4708787059e19521c7c005001207bc0f680c1071e0b461418289119d062e002800903160d8c232821590920b74499418d859e3b9a0c5c6530011001600482cb0ae606342c8800508de177c3db81550e6e1fb2002c18d0b2200242b981ef042a0d8c12d82d10d1e059414d818b04fa0ec425c8ead08ce034c6dd8005013a0bba168c6b508b2117c19d85e90c7a3cd210ac18d0b221ad4004857303de07b432980c1071e0a0c34f88d10bd60b4431e88c0831b15cc0c6821504ea15d210ac009042a0b2c0c686a30aaa15842f9852f0be60b6422f883e8d470a6c37d469f850609f445f4617919a0b344758df5120108562b9800905961ad431884c2831b1ad4004857303de07b410a83630c2e096c0c68467097209f40c5868f91a21a1e16e88348317062c42588e1059e38dc32ac20f11dd062e16e82d11072062c41b44b982ba12e20c6c18d04ea09f431985eb159906361b1815d0d5a0e3c1d8855b05361c5c31987470bd2063230bc00906c61ad42288459067617a4319829b0c2d08560b2865301820e3c141827d11a222fc1688e3701a2230410a80bf0f690e3e16586551262247c46883b11c262a0c246838f0629195616d88cd0f92231a329c0c10c2d18c60b2809d1145185e2f982db1262117c48f45f3919a117c46345df88de1edc30f800502a9170632287b68b4f0b2c33b86790c8a16c44018e1885170ec424689010f660a2a2b0c561076115d635a881b0c5a15c62e185c9024216522b0c48d09b71ac426d4555919a14be16c884489b71a3433b44b98d5a156c1d887170e8e0632207c77711e50d8e70389308677210416e8924862f1aa4352893286273294489894a8517287c75b425b85b60b64425418d891a0b2c75685551e6a388c351884a82c30c34129818511b904462ef86a906263bac0c640d58c8e21ca004c0d510f2002406a83eb1b9221c2034cba506f6348a004c1ef01aa21b400481ed013203bc088816110fa3b0c679811300d2219c1428aad17be337461d867d19ae1fdc286893d195105860f681111cbe03540f7886d0012151c2a2818f10f221a4710815d0e2e1d1c0b0827710ce1c9c439887f08be1a8a0b0c11101de0024761852e8223035407781ef10da0024088887d02261aa426d828504fe219c43480c101a220cc0ab83170e221bcc04f881b04e1044606a887902c21ddc34740d5801207b406a825b022213ec29387370e55044608880d506c5096e19d80d581aa044400481ef03da096c72f8ec3081e1e9c068868701e20a2a207c25b1d860444004852e84b7017406a8111001207bc0f6825b0f4e0344343840f101206a212dc111001207b466d836d19a206a472e84e30685035608880090ae607b435a84b90b22096c0b283910ac213ec6fc8e590bd638dc0058015002e021c31e83d50182035227dc4fb035a069c60b456184b604441b1c00903da30ec5c481a318f6149c1b18cd289f72d440d08b6484b712e476181ed0972044472f8547013a15142c880090ae614bc2b0825b0eee0a2c48084350d8e0f3403886aa84b7002408884b903da07bc72f854709f614bc2c88573151a3ca4389865508ce096a2b0c253034228f2145c79f0342324464683591915096e35a862f04b60ffc2b0838902aa30841458ad88a5f33441b584db81e2335a25cc33b0d6a044400481ed03521e142ca4445888a12e462681ad175112e60d781b316a1111666d8c3b03622e220d4c4451876305c0d48c4c888b22a40d781a119290446088800903da03bc25c8445022203bc07980091bd6135649c846308be24ba25cc0ef001207b40e180ef001238ca222c5271c56145c395441d8c62233a145c3b7077e2faa059c0b30835044600481ed022218a407d828a82230024077833b022215140b28dc91e0e028219dc00903da0a2e71981c38a4e1c2a0b0c6b511b504463f8837906c6346a041c8c311a233d441a402388a236ec3054009810607bc004802310da219c088887d0d520a1418987150e221d94379809f0226058429d807b0c1221a42ee876082c3020c011811110fa044c0f7886d0012219c14286a906261c44379809f02c221a440d876082c307bc43682850d520c4c38a87650e6a16dc439411388ca21e2088c0090046219c0f7886d010621e471087110de6) (q (ReplayFast.packedGroup 6 0x1e34188824b05c201cc46984f7121e12ec3ef83d11009074e3d085151db1008e01184d501cd008e2a8802303e2073c0e98e2b03b2145428b84d500421f8457781ad178e2ddc5a182351ba5074e26a81d28047059c0f5837f0046074a040c2d10102230a2dac96503a50a1e143827911bd16ce43c883310fe21ac0acc6d902b116be43c840110f514ce1f080931cb10d3611280ca83a7074c3cc42718d320d34417853304e1169e2c48574894312845e1836d176112861bd836f1a7d039e07387bf035e12822c1cb5706d2315a2c0c0030ee615da2bac09503cd109612a83cc838307c40e084248a4707642914567802a046c02641a7834e0d9c1b98c9a8ac307c40fc808903cd157606b8df88ab7157c2b181548aab07ac29344a1835a2f0a0e9c1d3094114e65a78b9b045e1b545bd45359e5e311a269c6190c1a134a297c1250099112651784479b36227422384490a6a2c1a282c74909b70dcc1ac8b8c89a7040c1a4856883e70c240f944c381b21faa246c6b7091912e65ca86591731128652f8b56891b1ad40fc42338dfa31241198c5e88f330fc66b82371a090c3e058821e860f0c1c1ed41f3861e07c60f981f0832717ac0c9440f8c3a0d2420744659bde0f7a0c9c207032510ce1e983cd08f219821f5c3eb06a5082e4dc836b187105ae0b5820b1a860efc5fc4425836a160a045c08b10b510762768e0f0b05064e0c98102882f07c472d81f8881f19443a141f3800607ca1f5cdd909410f9e48383cc84b7138c72240b18162096a1e3c4e309de1b2a0c9c1930a710b3616684d884373c4c2d280b50162207410d43bd844a36d21dac6af0c5909b61368348876715743aa43b1864e1e0a1cbc4ed09ca15321c9c4251aa90e3e18383e086ff397c3d143638d6a18f201cc5010071056e22b815a8697057c1e3403f8a1a00fa0acc1590ee10cee2c08392844316b4110424f8306093a197c535028102de05b8416862f00441bf42dd867623da0c5c0030372062a16dc28d0ec10b563ff83cc859f0b3c16a82db05ba213216cc237045a30d216bc2d705b20a1416888a085b32264143896685af220c168893a85ab24fc16f884e859f218c4bb82d912a50b362d78b310ed90b2e1b38ce083db0ed40f683bd17c10b0e3878cda84b702d409a42578a8a1ad41a582c2822b00441734061803a0454030420f8d6a18b20f7cb8b078a2e620f6c3b519cd062e0908566814b0ecc052418588de1eda0bcc5bb0281020e089808282bb11bc0b6415791a21a1c461413195062572089c25b1d2623fa041c083119903562368165009a14146d3409f8afe14c2040c28705a223f203dc071072d00260268da6800b061445f400383de0024165800510da000c03d80d110fe1ac40408833059e0b6443588670c8a083c5138131051a389c08c887d0226359404f88770f6e19dc43a86f70b621234399843310e502062b980c102f2219c0868eda8007001443c8005001207bc436807b10fe21a4165800310660b3c16c886b10ce191437c887d04fe1ab42ad87170e8e0352001c005001207bc436807b10fe000c43880c110ce0b344358df507ce21ba03dc2db05ba219c0608832800b002416581ef03da00140ab807b11860574358818b04ae0c3404082d510760b4c4718645044a03243db42d58ae60b5a040c1ed03de0024002808102ae23ec47e807b02ba230c14382d51076150c14588f485ab07bc00482cb000623cc1f388f1096a136a12bc1ed03de0024002808102ae23ec47e86a700f605744618287116e0b2c46a818504ae1bdc3a28abb11e6000c41d82d3131e238c31588f884af1784382876504ae08b4302418b83da07bc00480050102055c47d88fd0d4e01ec0ae86b111860a1c165857303160b5429d859105ae20ec0ac82d311c6191410286770bba123439642d782f2042450f42d583da07bc002808102ae01ec0c588fd11860a1c00485431a0203bc62d831304560974664428b8d4e16dc36d8646831723f44618287116e235414f818503aa065c640415d918605942b988ff15060b7c185883b021a05740bcc1650a4a058604e84c282bb23f446188ff0b6a0a1c45b88d5053e1e5c0c285d5191101ee0f7800502ae020447d8009059607b40ae88ff0d6208f40b0828b00f60c34068828d08d217d46d1869902f2083203dc1610a7600140f7815d11fe23ec0ab88fd0d4e02040f688b711aa01ec0c287690ec61d1c379818b157620ec00188f2851714ec47e86a7018220ec0c587450eca01ec14681d51cb21d8436f867e83171a9c71188f482f3084429386430f51058600281ef02ba0b5447f415d83de00140ab80810012057447d816102f20a34060883b08d20b5c6b288e282f323f42a186a700f61da41f5874711e6134c4bc883a82c315cc04e805b00ba03043af8ecd107505760f7800511f6055c47e86a7010207b4060883b02b21dc43a287650a86057447b807b051a05e203dc8fd0f4e01ec46a415d91fa150c30185b311e9055e0408009059615cc0ab815d0b22177a0aec00503de057447d415783de001447d808102ae230c35a8009059615cc0f68a8311ea05842c8864d0c7a0c9c2f4818b11ed05860f780050ae6002416588fb0102055c46188ff05be20ec47a8a83021a0c2c0b281ed02c2119c47b818b031e14940268215810a0a920c5c8c3116e) (ReplayFast.packedGroup 6 0x33a073c4e309da13bc1e585d2819f060c1298199032e1e5c1278015002e192a015c1ad0366318200dc02b00361ad400f8467068d020e170817a80e7158c15d840b082100ae00d8545000606e42a3801f0c2607cc1068495099616441b1846708a2063c083801b031e00ac00f80830c26000c0dc859106c607cc265820d0c3e01cc06780c105ed033e126813109f501ce00181b9003e184c0f984cb041a16441b1861f0926093403940838036007c2338613061208342a280030372151c24a85ab0c9a059c265817b0c3e1144015818f020e0ce40418001024a0d72041c0e7026500ae40c801b003e184c23384510a8a03242a386b5031e000c0dc858d03e600ac2c88363086a040c24a83f30106030417b8ea106a9020e17d84bb049a3a840f6808305a100ae00d801f0a8e000c0f9861308ce11442a280c90d6a063c0dc858d02f607ac2c884cb041a0d8c067849500560fcc083874919820dbc7298bb28927000c0dc859109960d8c17d4441836a07c2142c469003d008e3588e5a80371104142801b10361d8422980030045114e35c85808883006c5a4440d83e61b5a1c8c6b109fd0b3e5a48576850b006c40c428181a6103213fc86d10fa0a14433425991f624bc13f88dc8203040433a41878a5603220adc8c512161fbc48288f102b6240a099c1330a0a256414040e7850208d409981ad092500ae39486010ab2114c0154073859e13ea00dc07304b2006c00180e7030e11a434c86a10cfa0a2a0c3c01b04b2039c2c884690722000c0dc83ef030e1de4188423180d61332039c2590036164c2c88073018202fc05d83d3079a039c09684b501c211a434c86a10dfe04c418581fb043a06d419f89f080e7006c03982590b22000c07384690d321a842c981f103e633cc18083ef0aea0254220823080e7164400d80730721039e0738ddd1b7600043e74073879a000c0dc8a6300e60cfc2b281db003e11a418886d7030e0b52220c7ad0dad0e460f8851d03cd0a1e1fb83fb0fe500ae33e8b030e520e0401542818502188c5a9428186ae0dbc5aa425981da007a118c01f08a2000c11887b70c8a37bc1ef83ee8463020c37f401b803e0e4400d80d5003604f42c9878d04b20b8400f8451000616cc19c83ef0efa08c206ac0d5050e233c14088be8037007c00d83918d3211a200dc01b0cfa000c145c7ef0806242200dcedf003e114409e83090b26164429d839f0a121e3417885bd0b3e11a46fb83d30cde0a2c220874909c2006c1c845099dbe07ac09e8509079a0f4c19f812d05fa12ec553864e8a13164c0018259079a0f4c25d838707dd118605683d4868f1a343b98689068e2722199c70306662d141b88b4086670dcc1be8bfa8663118419883328a0b1384099801b86ae006a1aec54506a6006400042cb85962e4c1ae8ce4820f21a443f886b10e621dc083887489ff000c20b44f789ee0812264c667099113de00181b90af215ec3c044f18d6a000c0dc857089b72cdc687865d1a11075615d81d488b31ad400181b906c60f52167c45908060b3a249c35717790d56098849306a909363d8824c88f3156420a445f878a117a1aec35d19dd11663e987f90fa900ae59e8be117ba00ac22c41ef83de2cf2230cce909e22e2a22fc02f14d911662ac8a6c87231d241c884e106ae2d3c5c689590a561162229c74909c20edc22944598192088c29c445388a629b2099cdc50265114e0188b4e851721f4433887910e60a2c41944158a1a22040c043f3877610521d8cd730762209c22b883084530fcc11a822916990fce5c3822716bd0936537824c8597136c1658b8a878f143427f817c822f258408b42dd87e60b74230845313510ec6230845310510b7641183f308b62662168ccdd19aa336466f84270a1109ee00b856684e31e9c5b7423384962f02118c90b10de0a0446b41d58ac619420e9c24f0011069e29b8270829b00dc133414b90da21a4433863910d504fe119847881230df45d7401f8122007c2d7413d82ce1ae419240fd82ea156c2e284d281cf04fc0a680fc81ab21f4434827b10cd033e18f81c70281033609e8cfe8123000c00f887908061f6a011c88f0806195c3f3401f804607cc00f85211bd22d240488ddd1ade057c06080fd04620f1c5834091819a07c400f80230a422d240ec80e71bd21afc0f98ddd012207e472b81d51bfe35c41d880d305921abc17d8445139a116416e4091819a07c400f80230a422d240ec8de90d7e377435a83271ae20b24048824b05e9024651185e901ce11144e6845f08b2245a00fc0cd003e008c0f98ddd012214b470f80d503f2151c067800b00a236143e740cf8d6a25941d88e3711a619344df4091819a008c0a580910006074c2b0409183e207e404880ce8297008c06681f103b61b0c0f881dd003e07e435a854707de0f7c2b288251bdd033e2c881e6819b008c0f98ddd02ce32e435b80cd1bd208c45a440cd8e6e37740f981671b7a0004011817b197203f406785b512ca1adc066825905c63a540d38598819b059c07e814b01420332000c52b0001069e38c8505034e089c65a40cd83e6008c0bd8cb902ce03f40678965019a052c35b8dbd003e377427b81f50076074c16881e689ef16442a2800107c20fba168ce0105a21dfc0068d15121e0dfe751881485a3059c07e80cf0d6e05ec6de8ddd0186))) (q (ReplayFast.packedGroup 6 0x158c0e440a18802211a04ec25f057204d2042c43f0ee901760fe81d50281016e76688fe804b07cc02e802500060c14042805b0212094410a8024810b000c02e830502ca02140504089824a0522042c161004901be72385690c3209b202ec08500ba016c012816501ba02ec03788a5024a02741284085810a00940b280bf0176371c4de8540810f0b440f84085804a05940508085010e0a9405f84eb053101be096811506a900960f980250112029402e805b02ee073c0c4825100de000c2a8803b095a3ca475183971d861082012c06f02ee059400180a500b601747618e5f00760c142a880dd03e205ec04e872f095a0bbc09a8267004a08f425d807107a60d4c1f240a582ee007c037800302ca2c04282406f82ee05940018099061e016c02e817900de073c0448189004a02cc1a188850a4207a406e8267011a088c1ef80a512d60cd2059c165061e016c037808900ba05dc0e78189004a037404683df01660d7a037c30f00ba0fb406e80bd074e3a141a184e309d6397417382ed05de0944038806f079e08f425d43a787da05e40bb81f1074e1484125817a874f0fb418781f10f1a027412880bd01ba088c00180990ae60bb4177807109760f3c1d483a687db0c3c02e8165013a099a052c02106ee02920bcc0ef061d02ce53584e31b4a29ac4de84ed09de02cc0bc430f82ee007c0b2830f0ac214240b280030a0a371c0508a1f052207a42388797144a0fb22b0c177045914260b2831b0a090fb619a81ab07d9133670686bb084512b606980b30cb5128e1b9837116b5120617c8e8088e3176c05684f51c1a0b1a232c07109020a9a0e6c06f054e158c0e643a781160e9c28444218ffa0f341f2407b80f60e820bbc0f102ed0f8e23281328167059417780b2877b11c46d1434f983a29d4468434186821294251884a868324c425688448577219c210883282ef05dc39b8165014202240428dc71b7e000c15d8625099a10cc1e683bd08690aee2b0817782ca028404481771c1a0cfc2728165084a13320bbc165136203cc15d8467069e27240b289b108ce0d3c0508089010e02146e38dbf143e000c04c825502ee162c5a483e282ef00dc12a817709c638dc1a042bb82ca1334234816501420224043808501e626c46e38dbf143e07c42b384e309da13bc27985f1084a0c441ce825508660f4c10484af0f2a0aec39d81a7063e2d2455382c10471159e0b2800300122d2419a45618006154229cc0e102ea02a436b85cd084506be0d7889e890312041cd40a598862f9c68680a519ed0a0e34c818f08d109e6141827911a908f6001878d047a1582166c2cd1b450c3e14b8504857301bc15c8a13061d0aee234876f036706cc2274157857608ac11b8b868227044c0ab452f845a22243e742398472219a266c003099911ee0d08c9c80f711ec03d451196a60df462a4181845e06021d6c7c707590d3e50f8dbf069d13366e383e488231334123436988220da227ec31b03e11046297856706ce14e21b4c41106d2144462d436989fa08bc5c18369198914262848c0a8acf2e145e7453998b235341178cc68a5f0d941be84fd170208bc5de4511845e3322284cc611abe02946a84505814202240f842c7858e176a27ec58306fa0d945aa44e18d2219d2266cc61034232821f8cead07e112ae0d5823885bf0b7c41944a98dd209847984159921a20f4472815912110d762ed81ec843b0d7410e44a1824207d224fc29703f1125e2d381f0847321ac43f8869047221f2197c1990a62376419741af80562f240d78b58871f01b41c74039877e00e2249c2e31cd90b9617286b283c7157c0f1417782ee1af2248c0ef0f9911fe345847e88971abc34d43f19262249c24f8844874720841d183f088732a9c61644078952246a1d1c40707450b7e16f887e88430b4c435441f891604ba1eec0ad04310ce66608cec84332a9c19c821880e701cc0a041b18b1202540d841e383c6383206bc4ef0bde035a0d9c68303650de65cd8b8b08522e42058c0b1043106ae0d58e3280d301a41bb837917510d4e6c883dd0b0a0d4a20cc0450b390a3e1ef8527051d10464918bc6825304a409280428787023c1f0435d861608621a7c9a7069d0b8604d893c858f08642d682c685a3064414f40978ece099c04b80c481170f0c170808a851f0f741ed809316c5094e21d84188307060c0cb82530a5e1d9a116c35d094106c615e82a7026906960d28237179e068c65341a5846e06c40d28b7083570b44147822d0576304c0d58c368817100c20087e487e72f2c63181a31945023e04784fc836f01241f04181836e14440c084390b7d0e4e3de829e85a338cc14782d086bb0de41b5837717690d56095812702690d1e5bf8c77034630c219cc5ad13410af609a82bd061d0a3e1158237170e06c46674107851e107c19c8431020d0ce620f83931a81022e1e1808b09210b660af82d8861315246cd829e82f3034c225868302f10a3e409828f1a8a10846ab42e18922125c255885e844329a411041798d161a4c0bc42d99be20f2a13fc27f149508860cc87970442093a168cb5f18ce06ac61142bb96be08b45a6427f85b2318c1158ccc83db07b413f822d0fb909fe665822b18bd07b66928cbd045e31220d9c68b0d261a5c0bc41339d4622742d34107884e34da040c08104fd033e0cc824f0c8a) (q (ReplayFast.packedGroup 6 0x29430d810902ce14940ef81150f1e074a08ac3cb1c6d042671b85a5013a0f2c30f82950bd60094030888b09ee07e2052c09d052a17ac05286cd096e0422052c1f3013a38dc02785a5162600940dc80a502ce32e40568d9f03c9029671b804f0b4a02741e585eb009e18640c7852d1c6e169401281b90a2a032c0a981f8809f027414a85eb009e02942f1862f0d5e0422027c09d052a17ac1a6804f0213222c03082f6814b063c04e80d11c6e0a542f580250c4a02b405280b103c207d2052c1f3056a118204ece37013a08fc0bd409d83e617ac14a81d50d6a027471b821109361d740c78025037226fc06180c10c5a18bc71e81230a8e0ffc39b84510dae04840b783b3054e016c1d6849509760f440ac409d83e638dc12085eb09360a5401281b903f2083c26584d080b702840c6805a80e707cc18a406783e607c40ed8175004a03ac06f81f9026a019c0b688e70211019e0f9802503f2164c0f881db01d6037c0ec80ef00ba0a7c209807300ce07ec1aa8def079e0ea40ad407383e635842034067853e104c07980eb00ce145c3b3852e80d707cc18d8245014a01ac075884301121cc4292406b83e6091418d81e903a901760f980ad0476098404e862700d60454039816d08c2017412f879080d702740ee806a80bb07cc313823b02da118432281f3047602b413081d108c212a402e409d847602b413080eb013a080a0d1cbd5168e068c5ed4203847611c4191829e813b07cc12f809d046238d40ed83c50b26080a058c1f30b221162035c1f3047605d40f8806b05260c8401280b111ce07d2238c5db03a2164417c446b83e6057c3604441918e2334252848f01421e2c46543c1878225621d3c035074d10fe1158752881f07cc20785d485b30b646be44359d4607c2213c57d1d4614ca212c05112a906f602a801e822b07cc4aa81d9002a04540de431f8b821bba180c1f30601071e58e87f4828707cc0ec81c703e20c7418f814303a507260f981c8822f15f408b8810878b07cc0f181bc84db142c1368db282fb144c017817d078a1b846d5893d078a17b21f4c989104e0fa44d244218a5a157220fcee314c102de012870d016e0ca21dcc035077107460e8873e828705140a142bd8d220af2130c69304c11046024856e861b14542694193861a064a203c0eb09210b7604c82dc880314642eb42bd8b5a0af2073c4f301cd045e295811682030044080402b8056225207ec51501f90ff601287da87db069c4ee41c9846207221f2c01102be107a1cac0371af10e3e1cd838f07290d060508341080e247a1eec47b18a90ee6022805e867300d402f4315886a05b400f405380a61682151c2a318e10c2e18583391a150c2e1858cfb0852339a185ccc1084e338a128c6b50c5d040e73c8e110205079e0fc81f10afe079a0fec4db19be336432c8cdc837f0c5424c893082ef05ec0fc40a583b613f2037c29d03a9018605d80bf00c20a7406f8441098101ae03581e3014a05b2030c0bf017605dc086830b02be00940dc8397002a0f940fe8061031e17ac72f89490c650186185810d07ca09440df815f02ee02ec05f839719fa124c01281b9011e00540fe83b91be603041ee806111a61934037406180c227dc2d285a9129218ba1f2c177003d0f762908de91bc601821dcc15f061604340bb80bb017e0e5c0358251003d0e5e01281b903ca0ff20dfc0c1017605dc0868025037204b40bd83b9072e0b040fb80bf018202ec185815f004a06e40da81bf014e0ff20fbc02503ed0b0608683dd05810ee605f80bb02ee0434185815f004a06e40c78d6f0a4a01340da808f0bfe397c6f489a0872f1ad41cb82c51ae2166a1cbc64d1bd105de0bb8025037202ec086830b0dae02fc0478804867f083c0fc4177821a0c2c01281b9017602fc36b808f077212c40bb83b9096a119c05f810d06161b5c05d81b5004a06e4047833f018203cc0af89a113e21a041ee818f072e00220bbcf0302ee139421243b988ce02fc086830b0dae02ec0da80250372023c3e0833f825a0f3c036833f094e0e741e984e504a90e5e29e8e3c828f0ee442941438286051c3974385973608bc5bd4213805a299206bc21301ad04563458683049e0452130c68304c208721b9c13d03e901f600885cb0309019672686e50d9e1b746c6802d0aae01941c28e4f00fa11ac28143538d6a396a0b2ca2f1d460592187c5511c56006a182c305199e0d4c1828ccf06ee0c3a182c305170e1cdc1b94305872e0c121d3c0250e190e5e1b5830e86e70dbc6614359808a00cc02f435386f62e1a1a6c5eb07690cd601281f480bf009402f430f81e2332a182cec319850bbe34186b907250bb634c852702a10b9e33c83551ad61382168c68311690afe335866506920d32152c80708062612042c08502690a667638df70c7e19ca136ce730c6d091e371867280af1fa402b8866847b091c2e38410842b380408341fd81ba0d2a0f4c003037218540ae836305ed0286050884483ab00940fc40a18142100c00187d0839b108c15f81cd0abe294a0dec0a502810016458800510cd06de2ac81bc833f07c427e889682f308fc6be417781c202fc05d815f02ea05dc00a806b069614e20bbc1cb039206d4260416593b206dc0cf4161801e005c02f414986e60d645dd411584ca0662084c5630f5502ce25a8678814b) (ReplayFast.packedGroup 6 0x3c101407f869e01fa0e6c5270a620f820e2c52303b207c4136844504c6099412e8323064208c40e681c484db07c40778243804a0dca113c0031d19071e0128814835b0fd44e341a9910a3b0c01280f101de17f429080ef083206a443e416d857a05b20b9c13d019700940e3404b887602bc23b88930096103203ac61f019204242d181530aa1019630f80c90a5614a43ca403b804a09b2008c4fb035a09d4222807500760194113801116f901965d58065173a14b41a4836b174900ee0d684fb04ea111403a8bad046a2eac01d80658b1a2e741db803108f21cac2128b7480772e7401d8bab175a032c2188429174e2e8c1048ba116f2019459f40cb89ae1b943918741167d01d676580750a5a09d4064801e80eb2eb411a8b3f0a5a2eac1cf8e4d0dc236ac03a8ba707920e0c5d040758a2e363c03a40118a5a145400885a50196090c0b985791db107261df8b3e837b037c07581c881fb169c7834021804203f46724021804206f41a18b9286af3a8c19a40fd90b206f45c980fd1d86339207ec025004203f44ab826d86fe07d207ec1bd172630fc018833709be340c012858d17c603f4656826d08f2047411181610e3503f62c88593037a2e4c010835719de14ac794854f01fa161a197c01712c9099e1c28b4e82e714b40b98267065d076e0a082b103b50cf6111853e837f06fc204891a862b3c641ed42b5842e043c15a430f88ce380201ec03d1b650bc66d98a7713e90b6e00f85150c3e0c3a15bc189097d0aa639b801a84f3066410b82b705510936306823f0319061600181b90309086e10d80030fae100c42a421b90ae009420287d6840f030424980e6837735fc01b85a5016a090c25a81ba83fb18b437185eb055107562518510832b15f41c383d9087620420c4ce49097505c60fe88d08257143c19e407d80fa0b443db85c105b6093203ec0bd0186030403e83170a2a04ac1248e7882571ac400182050282190c6c2801b01d2367c08d8314821b36b401f4103937e04346f981030b9e13940af8e350a4a086a081c17100c3170c2e48061020604aa090c00303720482095c06105e2199c13c86af0b96074c40d81d48207067c0e78189040d02760ee8ef280c3018404e80110b861724357812b004a02fc08186650282081c250410382be225c00886af0cee040c1f2812f0c821eac0ca81f08257027400885c90d161a4c307842b1cf204ac09380bb017e0c543628355054d0276308862109e202721aac0df01ba038400f411f90de240c48588f1023e242213ec0df069509e63368667028109de474844083a7055418041c7838e100c202892c8103020413e804f04f221b413b886882ff05fc0e9404d809a067213ec8671186020413e804f117d0a9615283f707f6207a1a8c6810d6227da1a6c31b02f5063628a818d01950b664df82430b4a02d416c82eb00c217520b7c16f0a9d021623b808484df1a2c15e826e849333cc76f80111e3614547408249057d0d2628a8a7a867f2e641df8b3c865f0ca42ea414980f2103a048c3af01220dc40a4409181220d9c1b28bb481230244698425180761794128432b8b2a0ca624086b1060107ce3a887591b121b9c4fa8caf16e6028c612401d8cc2005400e83510406113a0a3c853028e0f7205bc1f3016d0c560f98396820707cc081412983e604a20e6c1f3039908c60f98230857f07cc15f430d83e61332044c1f301110ae60f982b8829b07cc0a6400983e600220d8c1f303610ad60f9832e854f07cc1aa409783e6025a14ac1f308c10a060f98280852707cc20041d383e6074a13dc1f307d5099e0f9830c84c307cc3cd400183e6000212fc1f304f503f60f980fc848307cc2ad423f83e60eca0aec1f302b908960f9866e843f07cc363421783e61e5a108c1f30da501360f9804c841f07cc265420d83e611f2101c1f3065507a60f9842c83cb07cc21140a783e6029a0edc1f307a9064e0f983ba831b07cc1a4417783e60ca20bac1f304cd05be0f9822482db07cc106404383e6010a0adc1f302dd05660f9816c82ab07cc0aa414f83e6053a054c1f3015105060f98140826b07cc09a408583e602120a9c1f30d62190c11241158dda100c40041099dbe3c6a05ac2431af90276012809d09d20ed2052c40b0fc61014456409d804a13a40f980250d9a027401281b90b92170c1038334813b13240bb404f813a0a542f580a5076a172471b85a5004a06e40c786cd08ce28bc0c9804f02f607c2052c1f3004a06e404e804f031e17ac296811508de05bc225409d813a38dc08485a50ad207cc0848e37014a027477f80b50b4a013c0bd81310ed6063c14a85eb022a288c517853d00f2127420886c706b50456027817b03a90426027817b052a17ac012833f013a013c0bd80a502621dac0c78e370bd600940848625145e04540fc80b10a8e003c6c2872a822b07cc0b0821f07aa214401d4109809e05ec14a85eb004a09440fc40a58212013c0bd82950bd6009419f818f009e05ec2f580250372387c05241099c6e085c04e85d909c614540848115009e05ec04e80d1031e38dc14a85eb004a07e472e86b51446077c19380f70579045628a8519013a013c0bd80610226063c14a85eb004a07e45118467145e0d6a084c04f02f6063c0f081f0814b0d8c0fc404f83e60274068818f1c6e0a5402785a51626)))) (q (q (ReplayFast.packedGroup 6 0x79c035831e80db33cc1ce873d002a01b46cf8dfb03d21f3a009c0131bf9035e0718224816f0ba42e0405f8bea28ba023cd9f042a037401980e902f2011c05b826b00bd035627784f509ce084476f40cf8ce2092205fc23b0529021e22b8086815700241ca40a79d4600140f840a18b26063a030c1b900c201fe10786130c2a006400f406180c23a5c2bf819f083d015e01282a480a738ac6fc86b501ae0484193404d83be149402640058012009407980ef052e0c6c35c8291053a042c002805301aa35c451281eb0b1a015c2ea8e17014201fc0e9889b05760b4c1158bcd06060c4c47683470ab2118c22f405383d60a5c148829d0332033c12d4005852e059c07980ef03d61ae4148829d020202fc002889d04420da471788ce800b0a5c002802501be0c6c0858101017e0a7414886b903d603bc05580f30372015c05385db1d2a02b40e886c90c92154c163857d01b2014a053c1ed0356029c2fd837d02ae2eb2080c0f3052e0c6c148829d004a3b7c2b684d5027d02fe14b8009004a0c6c07980ef03d61ae4148829d0202107c05f410185220a5c0f580090ece065a05fc057017e06ac71981d10d9206942be84c2817f029c05f8cbb10fd02ae27684e509ea066408085db00ae02ac255410b8012059c06f8297000a07ac18d8291037a079427a85630bb60b140a28174820715f41f74049832e01240e6400581de001206ac5910601015e06a88ce800b07ac148800b032e0a5c14e802501e6040c46788c7000a015c2318b6882070a7418d8291052e03cc01b86b909aa08b476f8591060204fa07dc02507dd0356433800500ae150c5b640cf83d61ae414881670012033a060c0090e3502fe16f8866807700ec01281f9017e00ec21a40bf93920d7c40d802501ee03ec446803b017e05dc10f8f0b06a6077c3b08270817f009440289c906be009407d888d1b3e00ec16a85791d2e15dc08a8e9c8077009401d86b90ee60fba03dc07b02d5024629384268113250420187fa810f00941d882dd035a2692041c3f119b102060568009018901fe079833280f30bd412b82fe80cf131474b404590f2100c1fe4009817602fc1aa8067001213040da81f105c6090a004c0c101760d54033807f017e057c03c8135036a011417b8009004a06e404781f502ee1a5400d8737169101fe1aa815f017602fc03c8135036a019c0b9407980ce02fc0af802503720494245807904860c94341807f03221d8203fc0450182049403c817b0baa019c0938e95185a03540b84079821e0494093804500ce03040988081037e3362022c06706aa030405d80bf02be00940dc889703e207e40da834b0afe020c3588135054e00544cf8125021e19e474182991cf20184194826f0206079c022814b088a09dc0d74067804a019c18d832302be01fc6c0829d01de03cc1aa80c1017e06e4043814f08d60a9c173810b1c220a6473c8bb906520a4c6f2813700f2014404840799c8201e2043c067004a0c6c0af807f017602fc0dc808f028a24d4097407f80ce0c8c148829d063603bc1aa80c1017602fc0af85d5010e05140da821701120864160807f047204a452081a3025a055c1158c2b188a31a2096c8c1000a0a8a044c14503c60874120408780ce0a7406085d506460a4418d80f306aa02ec0af814f03f60a9c0878e95010e0ad40f081bf00fe080c13f8d59088e1172043c14f021e0d54153815f03f60304033829d0baa0a4407781bf00fe0fcc11c4067818202ec05f8025037207c40fc81b504fa15fc0a78089010e079c09c806705de396a044c0bb017e07c40da808906aa04b403082e6825b0d540af80bb017e07c40da81fb0182013c74a814f021e0a9c044802503f215fc0e78131029204b429181bf1a4e2fbc13f8c4b1ba632c2096c0c1017602fc0f881b5004a07e42bf848d03ce019c72d4009824a04b4060815f0306081c00442579c3a081208ac2890229094611f846481070bac0414139828a04e2123c00304c509061868134827f0d7409f421583720c420eec515057d076e357824683ab088c21c41d383aa0dd2044c0eb011104e609c82b88397087413481da83830e1c147418b9d9e28bc00d415b819e09e2094ce950609029e4578025014d040e0ee81cb0c820502053c4030fcd020e22a81030b8101e6437890b1212241422d831280bf1bac2fb40438d16074c168401981de03c400c802502c200cc03c854703721ad4014805f008a010c04181c0808700940b08d9f01de03c407480330e1a017c02180dd180a04a400c854703721ad4014807901820944700811b0676201203cc0ef01e20064128802502523b0c019805f00821c3406e8c0501d20584053821505490066019805f004a03a402185470a8a1ad4306825709ea090411f815b03160064060807884af151435a81b9031f16440c641298066017c01280e90086367c76185450d6a06e415e81290c1a093411f857d05a904a6012812901de00cc02f82bd008a063c02080f10a8e1ad40dc80290aca10740b9412984ae00940b0803300be04a40624257804a05846cf80ef0066017c0748043057a011402080f10372030412b8565071a046c04181e6857b3b0c1e6417382e607c213ac025132909b628c85a50241039672c80e480e33ae4038813484cb0fe4408880484c715fc2be8dcc84bb1c240d482c28463) (q (ReplayFast.packedGroup 6 0x2eac5ba85590392028c22280f300b20ddc5d240a380b2141c2c7856b0eb21b9c05140ad839e0cd2051c50701461f0c59f40a780ca2eb2050c31700022982001c00514e60284032881b0d620284333800302060502050c001000a02840568005112e1e3409e816703d60b9435880a702b60bb423440b38ece039c6d340a78d62000c078801b006e029a056c005112e1e340b381eb003e00cc00186b1014f1dcc04b40a190360ed204dc005053d022667980890739016602c81a9014d016602c80a10b5d01667908d2b03fe026c05685571a3e133c7198058815b34ac0ff809b0b1a31345d4894f038a38ca04dcd2b0b1a31345d48cb30ab202844a74059989a34ac2868bf1077e016465982e102fa2ea40d48d1680b301640ec80ad0352070a02ccbf1189a34ac2868c95015a06a45d4809b00b102b668b836f1752029e078820a814b043418c40a19e422ea47198d2b0142149c74d81cf196631945f840a183521c2a049c00303d61a742018258811f02542d381390a49022e01281b90afa27ac1f0809306210226213855080df01bc01b8e4b011238dc0458d851cd6138c2908467098a019c012881502ca08f4052408b80ce361433d8e6b09c6076c262852108ce022c0e38ad5070e02ec1f8408b8cf6009440a80250372023c44881be8113019c0128037001202b40458d7d016a3b4412a87370112139c3ab86e303b60c3c1f88483070e2052044c009006e35f40458067004a095439b875701e20222045c0ad001200dc14d80c4811306bc05240678e6e022474b806680933a8c024406780de019a044c6850e6e019c012829d082d019e0338737144a1482033c73708ce019c12a8ed1144a138c1e484c515a9019e01281b9102a1ad41a98e971036019c1368579101e39ac28c85d300163bdc16740858c1611a4010407f83422dc203ec085083501d601b808080e710440ba406d804a0582035cf2d0a69019601281b900c2007428a80650a56153c30c806b019a28940368591003609343d7406d8a2a255c032406b8a5600642a6406580ca017e030805e80cb00940b085150cc606e401983c300ca1544000810880cb009400c881480c31884030802505f2127c7404061800200940dc86210a2a174477080a10a95007600e80610c3e042406783d280c3032430f85d11202032427984ef0c3e33cc0c385150aa20c1c0a9838e80bf007c16d801d9cd601940078074802717ac6fc4001800214b400e80030372004c6fe8579014d0076000852d00be1044236801c80bf000c0dc807e803b1ac40008e2b0a2e1644679852d000601841e983cd0b3e133c00e822500be14dc1ce80151b3e067407187ce80bf0244213805f0265007600086b11c56145c2c883cd099e167c76f852d000606e433a82d10b8201ac00e8427071604cc517805100da37dc223406d81e6368c1888294803b0f34219806d003a367c142406b9cb2024400a843280c301ac09a80730cf21ac403087c480e700043588e2b0a2e1644030831d00e60504112864302d6022c08f4073800201842c8806b00e60c740f88e1d00fa17d45178427120101f671585171dbe33cc2968dd712ca22741f185f70f9e005421e8399090901ce3588645040a02dc2e08143059209a419781ca80d71ac40008e2b0a2e164400180730b820acc03540738d62000471585170b2233cc00187ab00d701ac048842707be04cc51785f504a101ae03d828a80c30004296800300c233cc71584110a2e12240af813500d6121c145406b873e35b41d040478a56000c0f880fd03cd000600181b90b220004237801900e500062c8806b0112000400181b901aa1ac467980b309c6145c00d80bf00fa036406e878b0c8605043398161008e1c6a06ec0571582041a06cc0010166164400181b901aa01ac0448cf30a2e02fc00d81611b3e1ac420d82610c860504339844313e6099203ec0010166145c03e40bf8006006c6cf86b10b3e0f341ce8033132902ce000806b0d6205bc059866907a63b0c15440b38a9e14ac358816f0c8633cc2c88003037203541c7826481131ac428a80a70cce05ba035c0030372164406a806b0a2a029c6798dfd0112054c295838f1bfa14ac0018264814f000c0dc846f02a902262c88003037233cc0ee8a2507a501ae00085910d62000c0c284f90cea0b442e0806b01660224053801b079a367c6f78433027a125a053cec3003d02266798003037211a406980890a2e3584725823103650226001801b079a367c0b084330236083478a821f0a563822035c00100d63b2c03ec0f1003501ae0c28cf30b821ac427c8001000606e42c880d51d96006c6cf8161067a0e6c03e83a1011100060358ecb014e000416886b109f203cc0358591000606e40ae8cf301aa03bc6fb87cf0a5637944b982ab0a5d000607980a70b22000c0dc815d0d620c6c05f82250cd205bc28b8001096603bc1228767108617d429740018b2201ac05380f3063602fc2c8800303720574358866902de145c1128529063633cc06a80ef048a37dc3e7830901d625cc4cb8000817f000c0dc815d0d62095c70e80bf048a0e4a053c06b0b22000c0dc815d19e603543588515031a054c295838f0b2233cc00181b9031a14ac28a8315120101ae39b83d3079a000c2c881b902ba12bc036838b019e029c0028591000606e40ae852b1c12) (ReplayFast.packedGroup 6 0x3d407c806880170064012800b083e00541e980fb0ee61ae401380090225009e1dc8026802b002c012801507920a3c07d401581f60064012841f00121df2005c0190026175434680250d62029c741800b002a12bc73583e6803300640148025002635841e983cd1dbe00341048448805300642958025002635841e68e0907a600a40188009056e29aa018c029004a004c00c8d6107a60f342c98591002e006c02880471bde002425484ba8053009400980191ac20f342c88003008608146f78046803301440f88ea301f5005e07d80130136005c3b986b90d4215f453080090226097200bc0131dbe026c03281d5017d004e014834d003200c41548029003200c40f5801f0c26004c72c8017016200c401481eb1cb205ec6fc85470a8a27ec09d805300d60c7412f4031805207ac35a803103fa00e40b38051009e092c0ad40398d6a00a40f5803100061f2c0b1804f056900c635a87730062006635a80190ee603ea01ac341047900c65a48694805303ec35a857d0ee615142a3802902b201ac01a8031086a00a401a86b50ee615142a3857d02b201ac052807f0d6a392c005854904f500d621a857d0d6a00943b983cd071201840c9802900fe37bc3148449008d00a601a86b5004a1dcc03285470b0e00a41c48116806b1ad40068772806308c4725402f81761a541448f26803b007400380f10042032c00c84d4803b001c00e80cb00120d640a382f30d2a00b63b986b10ef9007600380f1003a17e401683a71d86206c7488084805b0e9c0108035005a034c226869304ea071a016c5f9005a021c051401d800e00d401782271d86206c00e402f805a01bc415402d874e0d5a00eca23017500461a184e700da0ce407b804100f9001e008802f007a2d3c0038b8b17322e5c2c78031003a2e5419f8b3d005a0f1c5128b9a8063050c063402f967a001c5c58737169e00b40038b8b17322dcc2ac833f172e163c01c803107021d440f98223018e36240e780ab0a4e300c5c88b8d05420cb428f80770b2e08041e58b7a8023004400e8b95067e001c5c58b99006e2cf401e8b970a02163c32f87590dce00bc5cd82d916f610fc5a7402f973200745ca833f0b1e197c0178758807b001c39b8b8a805f1b9c0eb8b4e803b00740038b8b005e00440338232805f001c5c5801d0a3200dc1a28b8f03762dec59e8b99169e08ac1c1401d800e2e2c01b801d169e2e6459e8383020a2e3a00ec22301020132003cb99066e00bc59e801d172a142c5a7803d097210c4003818107821c7c5bd82371b5600446ca82ad1bde2e3a00ec01d066e00f41b685b1085e2e5c1bc8021009610da00ec337005e07bc5c58b4f003a26ac4ac8b4900ba088c11b806500220134156800905fa0f2c04e80c4805f2e2c017803d9736017c40b402f967a2dcc5c581ef169e007401f801b015900765c581ef167a00742c6802f00ca2e6c01e8b73015a00fe4fa8dd30de23624391875109ba16e401f403d83b2050c0fb817b0aa100be2c78b96803b07bc59e8b8b169e00f45b9802f1d36050c00880631b620072031c7590dce18d400ec2cb066200745cd403d805e142c0318db3007a11e43a8811d044636244fa81b70ece073c15080b3032d01666d180db0bea016415885ad098e06c417640599b46036c2fa814102fe066c157815080af1754358805701d2030405482470655015e00f85d500061ac400e84fe80871a4c0214051800a04f2021c68300850136114826680931ae41a8402780b20dec008400f913a0122006c0f10e6e03cc07080ed003614b4006828f084e024404a818b00a2227404685f51b4602d40b6400d813203c439b80f3003614b407680e1001a02f4061812319e6103448083cd00e20b52006c09901e21cdc079801b0a5a002400e8767033a369c6fd81eb009a003c1668119015e003403d82d700ae0c2c00084bc801b00243b38dfb01e21cdc079801b0a5a03b40398da7009a003c08c800d013202241e6400f8e6e03c4079801b0a5a002407680730ece369c026800f001a009c1e683ab07a50136076804c804f03cc07680f10e6e006c29680090ece369c02680f10e6e03cc00d852d00121d9c0ce8dfb02a2369c0f580990a7603fc03d82d700ae086c4c8802712c61d2c08880b680e714b4039409981e21cdc079801b0a5a03b407086130c4a119c2a38a2f084e24041e6823f00e2026416a817e814f1ac472d80e4804b029c012828a818b15cc06a40bf804a15b205dc0251d3900a62b98028816f00941f440b58ae60c4204bc025012d029e0128286804f009401340a58ae60572051c025074502662b986aa80ff15cc473406b8ae61252030c57307fd01765a4806500ba2e6c03f8b5e80bb3cbc0354031877e1052009c013084100465a880a3016a2e740188bab076e00445c48061175a02645d384310256196439080a50e9a2dd42df805d16f9026605180b5173a2eac1db8011171201845d6809916fa08bc4ac842f08521cac05b8ba48133028c05a8b9d17560edc0088b89167e144c053871d0e4a1c7c6c486d11b5601745ba821301320bc2053c0a3016a2e745d583b700222e240308bad167e0dac3a0872b174a10a41298ba28023028c0538011016a2e74051823507ae10bc21884290e562e945d380b780962e8a05ac7370147028c02280591c663a6c1b08b9e8147))) (q (q (ReplayFast.packedGroup 4 0x2146d186990bea0fb46f281c101710016009800500061ac43b9802e800b002400b8001000a179c000881b00760ee43b04017800a00040098284800b0014000800b0026009406d8da30d3217d400b84d9017211d423b808b005e1ae40b3817e802f001400b80010d32002c6b28025034e149c2aa83df05f6016c1e48f20802f000434c8025002e069c39d8188802f000434c83b908e61362002c005004a0f4c0008045077200d2002c045000a0fc400ac0fb001f00947458772800b06bc000c00503e215fc0128013002a002400080fb008a003c1ef8e311d460f241d38d6114c20fc45b54001800a005c358800109fd005e0128009002d0056146800b802a006c0058013005200c435c800302ce07ac13c805908d100c60f880310016002401480130afe015c03c801b00160bfc17a8645049e004c06b8767033900c600580090d620bfa014c01b06b2007a00ec055003a0cdc013c3d30049006e00a8013004e006c02284d50749006e0788027002a006c00f800b001203b403a803704aa053427281451c6a05a402481eb0ee6025a013c01505520004012800900333b0c00bc3cd07a61dec07d4015802a002c000800500120bfa00ac00b001200141c882fe801703ec00c857d14c21dcc35c801700160024089881b01a209cc3b081f1011e) (ReplayFast.packedGroup 3 0xe9440d80110f2900160228001000a002c0128b49113a022c07d4007800a000400a8027000e07c40078452800f004c0038005012500560008009000e0014009804504e2000c0f583411d7a08f2003c001003a00040098009008a007c0038085000a002c5a4802b013e22741a086b10006028414081f1049602f428e840d08fe146a007ced71691001600d801300020014042800f002a0ef2007c01b0016005c0098009000200140428d650506069c2938555001e008c17d805b0105006e00b800900020a0c002801b034e149c39d8023056d006e0008013010a17d40128e7d077a11d40ca80fa802f00140008013004a)) (q (ReplayFast.packedGroup 1 0x142c880010026001c0058021003e00bc019827480170034002400780261352002c0050012009401680fa800b0004002801309aa011400383b9074e) (ReplayFast.packedGroup 0 0x32c0048005001a001c0008003000a009400c801e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23318 : (runProg 6 (evenMask 217) (s23318,get4 s23318 0) p23318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h40 h70 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23318 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4855 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1242,(R Z6042 u70 70),Z1242,Z1242⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z7011 u70 70),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,Z3091⟩,⟨⟨Z300,(R Z5224 u84 84),Z300,Z300⟩,⟨Z1403,Z6304,Z1403,Z1403⟩,⟨Z2341,Z7338,Z2341,Z2341⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5382 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6592,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z7679,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3563⟩,⟨⟨(R Z889 u22 22),(R Z5796 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1885,Z6809,Z1885,Z1885⟩,(R u127 Z2846 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4886 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1287,(R Z6088 u70 70),Z1287,Z1287⟩,⟨Z2138,(R (R Z7186 u82 82) u118 118),Z2138,Z2138⟩,Z3112⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5283 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1447,Z6430,Z1447,Z1447⟩,⟨Z2359,Z7392,Z2359,Z2359⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5404 u22 22) u86 86) u112 112),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u88 Z1649 88),Z6674,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),(R Z7710 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨Z972,(R Z5821 u106 106),Z972,Z972⟩,⟨(R u40 Z1925 40),Z6831,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u113 Z2943 113),(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5082 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R Z6194 u82 82),Z1321,Z1321⟩,⟨Z2223,(R Z7234 u82 82),Z2223,Z2223⟩,(R u127 Z3152 127)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z5328 u22 22) u86 86),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1494,Z6484,Z1494,Z1494⟩,⟨Z2401,Z7587,Z2401,Z2401⟩,Z3322⟩,⟨⟨(R u79 Z746 79),(R Z5555 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6721 u70 70),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u36 Z2666 36),Z7762,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3756⟩,⟨⟨Z1064,(R (R Z5847 u106 106) u112 112),Z1064,Z1064⟩,⟨Z1941,Z6870,Z1941,Z1941⟩,Z2991,Z4510⟩⟩,⟨⟨⟨Z194,Z5186,Z194,Z194⟩,⟨Z1371,Z6248,Z1371,Z1371⟩,⟨Z2254,(R Z7287 u82 82),Z2254,Z2254⟩,Z3200⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R (R Z5351 u22 22) u86 86),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1527,Z6538,Z1527,Z1527⟩,⟨(R u49 Z2524 49),Z7643,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨(R u79 Z786 79),(R Z5648 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6764,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u113 Z2743 113),Z3854⟩,⟨⟨(R u88 Z1162 88),Z5982,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R Z6972 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3025 63),(R Z4776 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4872 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1257,(R Z6056 u70 70),Z1257,Z1257⟩,⟨Z2084,(R (R Z7029 u70 70) u118 118),Z2084,Z2084⟩,Z3096⟩,⟨⟨(R u79 Z334 79),(R (R Z5231 u84 84) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1412,Z6330,Z1412,Z1412⟩,⟨Z2345,Z7342,Z2345,Z2345⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5386 u22 22) u86 86) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6610,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z7683 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3579⟩,⟨⟨Z934,(R Z5803 u112 112),Z934,Z934⟩,⟨Z1900,Z6818,Z1900,Z1900⟩,(R u127 Z2852 127),Z4142⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4892,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1292,(R (R Z6096 u70 70) u118 118),Z1292,Z1292⟩,⟨Z2144,(R Z7199 u82 82),Z2144,Z2144⟩,Z3117⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5299 u84 84) u112 112),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1470,(R Z6444 u118 118),Z1470,Z1470⟩,⟨Z2364,Z7423,Z2364,Z2364⟩,(R u63 Z3271 63)⟩,⟨⟨(R u74 Z709 74),(R (R Z5410 u22 22) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6682 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z7729,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3665⟩,⟨⟨Z979,Z5826,Z979,Z979⟩,⟨Z1929,Z6836,Z1929,Z1929⟩,(R u113 Z2953 113),(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5086 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u74 Z1330 74),(R Z6212 u82 82),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2237,(R Z7243 u82 82),Z2237,Z2237⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z5334 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,Z6496,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7624,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z750 79),(R Z5567 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R Z6748 u82 82),Z1783,Z1783⟩,⟨(R Z2694 u100 100),Z7788,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3763⟩,⟨⟨(R Z1072 u86 86),(R Z5863 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1955,Z6878,Z1955,Z1955⟩,Z3002,(R Z4608 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,Z6262,Z1382,Z1382⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z7292 u82 82) u118 118),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3213⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z5358 u22 22) u86 86),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1533,Z6550,Z1533,Z1533⟩,⟨(R u113 Z2528 113),Z7649,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩,⟨⟨(R u79 Z792 79),(R Z5728 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1828 36),Z6774,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2767,Z3863⟩,⟨⟨(R u88 Z1216 88),Z5996,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2034 40),(R (R Z6980 u70 70) u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3050 127),(R (R Z4785 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1264,(R Z6064 u70 70),Z1264,Z1264⟩,⟨Z2107,(R Z7173 u82 82),Z2107,Z2107⟩,Z3101⟩,⟨⟨(R u79 Z343 79),(R Z5245 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),Z6348,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2350,Z7348,Z2350,Z2350⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z6624 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),Z7688,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3614⟩,⟨⟨Z960,(R Z5811 u112 112),Z960,Z960⟩,⟨Z1907,Z6823,Z1907,Z1907⟩,(R u88 Z2892 88),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4899 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1299,(R Z6172 u82 82),Z1299,Z1299⟩,⟨Z2153,(R Z7217 u82 82),Z2153,Z2153⟩,Z3121⟩,⟨⟨(R u65 Z446 65),(R (R Z5313 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,Z6454,Z1480,Z1480⟩,⟨Z2383,Z7440,Z2383,Z2383⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z7738,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨Z986,(R Z5833 u112 112),Z986,Z986⟩,⟨Z1933,Z6843,Z1933,Z1933⟩,Z2965,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5158 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1343,(R Z6222 u82 82),Z1343,Z1343⟩,⟨Z2242,(R Z7248 u82 82),Z2242,Z2242⟩,Z3175⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5339 u22 22) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1504,Z6514,Z1504,Z1504⟩,⟨(R u40 Z2469 40),Z7633,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3380⟩,⟨⟨(R u79 Z754 79),(R Z5581 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R Z6753 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7812,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3810⟩,⟨⟨Z1141,(R Z5954 u70 70),Z1141,Z1141⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6905 u70 70) u82 82),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R Z3012 u106 106),(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,Z6280,Z1392,Z1392⟩,⟨Z2319,Z7306,Z2319,Z2319⟩,Z3222⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z5364 u22 22) u86 86),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1542,(R Z6562 u118 118),Z1542,Z1542⟩,⟨(R u113 Z2532 113),Z7657,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5741,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1832 36),Z6778,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R Z2779 u22 22),Z3874⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6016,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z2038 40),(R Z6989 u70 70),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3061 127),(R (R Z4791 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1282,(R Z6080 u70 70),Z1282,Z1282⟩,⟨(R Z2133 u106 106),(R Z7178 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3108⟩,⟨⟨Z353,(R Z5259 u84 84),Z353,Z353⟩,⟨Z1433,Z6412,Z1433,Z1433⟩,⟨Z2354,Z7352,Z2354,Z2354⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z6660,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z7695 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3619⟩,⟨⟨(R Z965 u84 84),(R Z5817 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1920,(R Z6827 u118 118),Z1920,Z1920⟩,(R u49 Z2920 49),(R Z4246 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5076 u22 22) u86 86),Z88,Z88⟩,⟨(R Z1311 u10 10),(R Z6186 u82 82),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2214,(R Z7226 u82 82),Z2214,Z2214⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5318 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z6472,Z1490,Z1490⟩,⟨(R (R Z2396 u106 106) u112 112),Z7573,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z742 79),(R Z5525 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1723 36),Z6708,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2645,Z7755,Z2645,Z2645⟩,Z3722⟩,⟨⟨Z1038,(R (R Z5843 u106 106) u112 112),Z1038,Z1038⟩,⟨(R u40 Z1937 40),Z6851,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2984,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5173 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1364,(R Z6232 u82 82),Z1364,Z1364⟩,⟨(R u36 Z2247 36),(R Z7262 u82 82),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3194⟩,⟨⟨(R u79 Z556 79),(R (R Z5344 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,(R Z6526 u118 118),Z1512,Z1512⟩,⟨(R u49 Z2515 49),Z7639,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u15 Z762 15),Z5606,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1820 36),(R Z6760 u82 82),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2707 49),Z7845,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3817⟩,⟨⟨(R u88 Z1156 88),Z5966,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,(R Z6921 u70 70),Z2016,Z2016⟩,(R Z3016 u106 106),Z4767⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1396,(R Z6288 u118 118),Z1396,Z1396⟩,⟨Z2329,Z7331,Z2329,Z2329⟩,(R Z3228 u118 118)⟩,⟨⟨(R u76 Z610 76),(R (R Z5368 u22 22) u86 86),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1549,Z6572,Z1549,Z1549⟩,⟨(R u113 Z2536 113),Z7673,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨(R Z885 u22 22),(R Z5789 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6790,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u127 Z2834 127),Z3881⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6028,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6997 u70 70),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,Z3071,Z4815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1247,(R Z6050 u70 70),Z1247,Z1247⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z7012 u70 70),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3092⟩,⟨⟨(R u15 Z320 15),(R Z5226 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,Z6308,Z1405,Z1405⟩,⟨Z2342,Z7339,Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6596 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z7680 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨Z917,(R Z5797 u106 106),Z917,Z917⟩,⟨Z1894,Z6813,Z1894,Z1894⟩,(R u127 Z2847 127),(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4887 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1288,(R Z6090 u70 70),Z1288,Z1288⟩,⟨Z2139,(R Z7187 u82 82),Z2139,Z2139⟩,Z3113⟩,⟨⟨Z406,(R Z5286 u84 84),Z406,Z406⟩,⟨Z1452,Z6432,Z1452,Z1452⟩,⟨Z2360,Z7394,Z2360,Z2360⟩,(R u63 Z3267 63)⟩,⟨⟨Z695,(R (R Z5406 u22 22) u86 86),Z695,Z695⟩,⟨(R u88 Z1650 88),Z6676,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2608 49),Z7724,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3639⟩,⟨⟨Z973,(R Z5822 u106 106),Z973,Z973⟩,⟨(R u40 Z1926 40),Z6833,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u113 Z2946 113),(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5083 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u74 Z1324 74),(R Z6196 u82 82),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2229,(R Z7235 u82 82),Z2229,Z2229⟩,(R u127 Z3153 127)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z5329 u22 22) u86 86),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1495,(R Z6488 u118 118),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7596,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z747 79),(R Z5562 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6726 u70 70),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u36 Z2667 36),(R Z7764 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3758⟩,⟨⟨Z1069,(R (R Z5848 u106 106) u112 112),Z1069,Z1069⟩,⟨Z1942,Z6875,Z1942,Z1942⟩,Z2992,Z4550⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5189 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,Z6250,Z1375,Z1375⟩,⟨(R u36 Z2256 36),(R Z7289 u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3201⟩,⟨⟨(R u76 Z599 76),(R (R Z5352 u22 22) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1529,Z6540,Z1529,Z1529⟩,⟨(R u113 Z2525 113),Z7646,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨(R u79 Z787 79),Z5717,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6767,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u113 Z2744 113),Z3858⟩,⟨⟨Z1171,Z5984,Z1171,Z1171⟩,⟨Z2029,(R Z6977 u70 70),Z2029,Z2029⟩,(R u63 Z3037 63),(R (R Z4780 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1259,(R Z6058 u70 70),Z1259,Z1259⟩,⟨Z2095,(R Z7031 u70 70),Z2095,Z2095⟩,Z3097⟩,⟨⟨(R u79 Z335 79),(R Z5236 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1421,Z6336,Z1421,Z1421⟩,⟨Z2347,Z7343,Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5388 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6612,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z7684,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨Z935,Z5804,Z935,Z935⟩,⟨Z1901,Z6819,Z1901,Z1901⟩,Z2855,Z4146⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4894 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1293,(R Z6098 u70 70),Z1293,Z1293⟩,⟨Z2147,(R Z7201 u82 82),Z2147,Z2147⟩,Z3118⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5301 u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1471,Z6448,Z1471,Z1471⟩,⟨Z2366,Z7424,Z2366,Z2366⟩,(R u63 Z3273 63)⟩,⟨⟨(R u74 Z710 74),(R (R Z5411 u22 22) u86 86),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6684 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7730 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3697⟩,⟨⟨Z980,(R Z5828 u112 112),Z980,Z980⟩,⟨Z1930,(R Z6837 u118 118),Z1930,Z1930⟩,(R u113 Z2955 113),(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5087 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u74 Z1333 74),(R Z6214 u82 82),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2238,(R Z7244 u82 82),Z2238,Z2238⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5335 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z6500,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7626,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3372⟩,⟨⟨(R u79 Z751 79),(R Z5571 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z6749 u82 82),Z1809,Z1809⟩,⟨(R Z2695 u84 84),Z7790,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3764⟩,⟨⟨(R Z1074 u86 86),(R Z5865 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6880,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3004,Z4612⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z6264,Z1388,Z1388⟩,⟨Z2295,Z7295,Z2295,Z2295⟩,Z3215⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1536,Z6552,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z7650 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5729,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6775,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R Z2776 u22 22),Z3864⟩,⟨⟨(R u88 Z1217 88),Z6000,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6982 u70 70),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u127 Z3051 127),(R (R Z4786 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1265,(R Z6066 u70 70),Z1265,Z1265⟩,⟨Z2108,(R Z7175 u82 82),Z2108,Z2108⟩,Z3105⟩,⟨⟨(R u79 Z344 79),(R (R Z5251 u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1427,Z6404,Z1427,Z1427⟩,⟨Z2351,Z7349,Z2351,Z2351⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5394 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z6628,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2551 49),Z7689,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3615⟩,⟨⟨Z961,(R Z5812 u112 112),Z961,Z961⟩,⟨Z1911,Z6824,Z1911,Z1911⟩,(R u88 Z2903 88),(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1301,(R Z6174 u82 82),Z1301,Z1301⟩,⟨(R Z2159 u10 10),(R Z7222 u82 82),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3122⟩,⟨⟨(R u65 Z447 65),(R (R Z5314 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z6456,Z1481,Z1481⟩,⟨Z2384,Z7441,Z2384,Z2384⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z5417 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6696 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z7744,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3710⟩,⟨⟨Z990,Z5835,Z990,Z990⟩,⟨Z1934,Z6844,Z1934,Z1934⟩,Z2977,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨Z139,Z5160,Z139,Z139⟩,⟨Z1344,(R Z6224 u82 82),Z1344,Z1344⟩,⟨Z2243,(R Z7252 u82 82),Z2243,Z2243⟩,Z3177⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5340 u22 22) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1506,Z6516,Z1506,Z1506⟩,⟨Z2477,Z7634,Z2477,Z2477⟩,Z3405⟩,⟨⟨(R u79 Z755 79),(R Z5583 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R Z6754 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7833,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3813⟩,⟨⟨Z1142,(R Z5956 u70 70),Z1142,Z1142⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6907 u70 70) u82 82),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3013,Z4754⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,Z6282,Z1393,Z1393⟩,⟨Z2326,Z7320,Z2326,Z2326⟩,(R Z3224 u118 118)⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R (R Z5365 u22 22) u86 86),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1545,(R Z6564 u118 118),Z1545,Z1545⟩,⟨(R u113 Z2533 113),(R Z7658 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5747 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1833 36),Z6781,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u63 Z2815 63),Z3875⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6018,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z2039 40),(R (R Z6990 u70 70) u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3062 127),(R (R (R Z4795 u22 22) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4883 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1283,(R Z6082 u70 70),Z1283,Z1283⟩,⟨(R Z2134 u106 106),(R Z7183 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3109⟩,⟨⟨(R u40 Z366 40),(R (R Z5264 u84 84) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u76 Z1436 76),Z6416,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2355,Z7353,Z2355,Z2355⟩,(R u127 Z3261 127)⟩,⟨⟨Z669,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z669,Z669⟩,⟨(R u88 Z1643 88),Z6664,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7700,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3620⟩,⟨⟨(R Z966 u84 84),(R Z5818 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z6828,Z1922,Z1922⟩,(R u49 Z2921 49),(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5077 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u74 Z1317 74),(R Z6188 u82 82),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2217,(R Z7227 u82 82),Z2217,Z2217⟩,(R u63 Z3128 63)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1491,Z6474,Z1491,Z1491⟩,⟨(R (R Z2397 u106 106) u112 112),Z7577,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u79 Z743 79),Z5533,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1724 36),(R Z6712 u118 118),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2647,Z7758,Z2647,Z2647⟩,Z3735⟩,⟨⟨(R Z1046 u22 22),(R Z5844 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z1938 40),Z6853,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z2987,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5174 u106 106) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1366,Z6234,Z1366,Z1366⟩,⟨Z2248,(R Z7284 u82 82),Z2248,Z2248⟩,Z3195⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,(R Z6528 u118 118),Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z7640,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3465⟩,⟨⟨(R u15 Z766 15),Z5623,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1821 36),(R Z6761 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2719 49),(R Z7846 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3823⟩,⟨⟨(R u88 Z1158 88),Z5968,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),(R Z6931 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3017 u106 106),(R (R (R Z4768 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1398,Z6290,Z1398,Z1398⟩,⟨Z2330,Z7332,Z2330,Z2330⟩,(R Z3229 u118 118)⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1550 u86 86),Z6580,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),Z7674,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3543⟩,⟨⟨(R Z886 u22 22),(R Z5792 u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6806,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u127 Z2837 127),Z3882⟩,⟨⟨Z1235,(R (R Z6034 u70 70) u82 82),Z1235,Z1235⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z6998 u70 70),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,Z3085,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1248,(R Z6052 u70 70),Z1248,Z1248⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z7014 u70 70) u118 118),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,Z3094⟩,⟨⟨(R u79 Z328 79),(R (R Z5228 u84 84) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,Z6310,Z1407,Z1407⟩,⟨Z2343,Z7340,Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5384 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6600,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z7681,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z922,(R (R Z5798 u106 106) u112 112),Z922,Z922⟩,⟨Z1896,Z6815,Z1896,Z1896⟩,(R u127 Z2849 127),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4888 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1289,(R Z6092 u70 70),Z1289,Z1289⟩,⟨Z2141,(R Z7190 u82 82),Z2141,Z2141⟩,Z3114⟩,⟨⟨(R u1 Z426 1),(R (R Z5288 u84 84) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,Z6436,Z1464,Z1464⟩,⟨Z2361,(R Z7395 u118 118),Z2361,Z2361⟩,(R u63 Z3268 63)⟩,⟨⟨(R u74 Z703 74),(R (R Z5407 u22 22) u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1655,Z6678,Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z7726,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3641⟩,⟨⟨Z974,(R Z5824 u112 112),Z974,Z974⟩,⟨(R u40 Z1927 40),Z6834,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u113 Z2947 113),(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u74 Z1326 74),(R Z6200 u82 82),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2230,(R (R Z7236 u82 82) u118 118),Z2230,Z2230⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R Z5331 u22 22) u86 86),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1496,Z6492,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z748 79),Z5563,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u106 106),(R Z6728 u70 70),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,Z7765,Z2678,Z2678⟩,Z3760⟩,⟨⟨(R Z1070 u86 86),(R (R Z5849 u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R Z6876 u118 118),Z1943,Z1943⟩,Z2995,Z4592⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,Z6254,Z1376,Z1376⟩,⟨(R u36 Z2259 36),(R (R Z7290 u82 82) u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3209⟩,⟨⟨(R u76 Z600 76),(R (R Z5354 u22 22) u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1530,Z6546,Z1530,Z1530⟩,⟨(R u113 Z2526 113),Z7647,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5721 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1826 36),Z6768,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u113 Z2745 113),Z3860⟩,⟨⟨Z1174,Z5988,Z1174,Z1174⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z6978 u70 70),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,(R u127 Z3045 127),(R Z4781 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1260,(R Z6060 u70 70),Z1260,Z1260⟩,⟨Z2096,(R (R Z7032 u70 70) u118 118),Z2096,Z2096⟩,Z3099⟩,⟨⟨(R u79 Z340 79),(R Z5238 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1423 76),Z6340,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2348,Z7344,Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5389 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6616,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z7685 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3591⟩,⟨⟨Z936,(R Z5807 u112 112),Z936,Z936⟩,⟨Z1905,Z6820,Z1905,Z1905⟩,Z2859,Z4186⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4897,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1295,(R Z6100 u70 70),Z1295,Z1295⟩,⟨Z2148,(R Z7215 u82 82),Z2148,Z2148⟩,Z3119⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z5307 u84 84) u112 112),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1478,Z6450,Z1478,Z1478⟩,⟨Z2367,Z7429,Z2367,Z2367⟩,(R u63 Z3274 63)⟩,⟨⟨(R u74 Z716 74),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6686,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z7731,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3701⟩,⟨⟨Z984,Z5831,Z984,Z984⟩,⟨Z1931,Z6838,Z1931,Z1931⟩,(R u113 Z2956 113),(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5111 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1336 u82 82),(R Z6216 u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2240,(R Z7245 u82 82),Z2240,Z2240⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5336 u22 22) u86 86) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1501,Z6504,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7629,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3375⟩,⟨⟨(R u79 Z752 79),(R Z5573 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z6751 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7795,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3765⟩,⟨⟨Z1075,(R Z5869 u112 112),Z1075,Z1075⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6881 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3006,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,Z6274,Z1389,Z1389⟩,⟨Z2300,Z7296,Z2300,Z2300⟩,Z3216⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R Z5361 u22 22) u86 86),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1538,Z6556,Z1538,Z1538⟩,⟨(R u113 Z2530 113),Z7651,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6776,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R Z2777 u22 22),Z3866⟩,⟨⟨(R u88 Z1218 88),Z6008,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6984 u70 70),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3056 127),(R (R Z4788 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4879 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1273,(R Z6070 u70 70),Z1273,Z1273⟩,⟨(R Z2130 u106 106),(R Z7176 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3106⟩,⟨⟨(R u79 Z346 79),(R (R Z5254 u84 84) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1430 76),Z6408,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z7350,Z2352,Z2352⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5395 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,Z6654,Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z7692,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3616⟩,⟨⟨Z962,Z5814,Z962,Z962⟩,⟨Z1918,Z6825,Z1918,Z1918⟩,(R (R Z2906 u104 104) u118 118),(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5074 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1303,(R Z6176 u82 82),Z1303,Z1303⟩,⟨Z2191,(R Z7223 u82 82),Z2191,Z2191⟩,Z3123⟩,⟨⟨(R u65 Z449 65),(R (R Z5315 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,Z6460,Z1482,Z1482⟩,⟨Z2394,Z7480,Z2394,Z2394⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z731 15),(R Z5424 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7746 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3718⟩,⟨⟨(R Z995 u24 24),(R Z5838 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1935 40),Z6845,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z2978,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5161 u112 112),Z141,Z141⟩,⟨Z1345,(R (R Z6226 u82 82) u118 118),Z1345,Z1345⟩,⟨(R u36 Z2244 36),(R Z7254 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3182⟩,⟨⟨(R u79 Z550 79),(R (R Z5341 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,Z6520,Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z7637,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3452⟩,⟨⟨(R u79 Z757 79),(R Z5591 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z6755 u82 82),Z1817,Z1817⟩,⟨Z2700,Z7836,Z2700,Z2700⟩,Z3814⟩,⟨⟨(R Z1153 u24 24),(R Z5962 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,(R (R Z6916 u70 70) u82 82),Z1977,Z1977⟩,(R Z3014 u106 106),Z4757⟩⟩,⟨⟨⟨Z262,(R (R (R Z5202 u22 22) u84 84) u86 86),Z262,Z262⟩,⟨Z1394,Z6284,Z1394,Z1394⟩,⟨Z2327,Z7321,Z2327,Z2327⟩,(R Z3225 u118 118)⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1547 u86 86),Z6566,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2534 113),Z7662,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5748 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1834 36),Z6782,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u63 Z2824 63),Z3878⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6020,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2040 40),(R Z6993 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3063 127),(R (R Z4796 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4884 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1285,(R Z6084 u70 70),Z1285,Z1285⟩,⟨Z2135,(R Z7184 u82 82),Z2135,Z2135⟩,Z3110⟩,⟨⟨(R u88 Z385 88),(R Z5266 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u76 Z1439 76),Z6420,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2357,Z7359,Z2357,Z2357⟩,(R u127 Z3262 127)⟩,⟨⟨Z671,(R (R (R Z5401 u22 22) u86 86) u106 106),Z671,Z671⟩,⟨(R u88 Z1646 88),(R Z6668 u118 118),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,Z7702,Z2594,Z2594⟩,Z3632⟩,⟨⟨(R Z967 u84 84),(R (R Z5819 u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z6829,Z1923,Z1923⟩,(R u49 Z2932 49),(R (R Z4258 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5079 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,(R Z6190 u82 82),Z1318,Z1318⟩,⟨Z2218,(R Z7228 u82 82),Z2218,Z2218⟩,(R u63 Z3140 63)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1492,Z6476,Z1492,Z1492⟩,⟨(R Z2399 u106 106),Z7583,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3318⟩,⟨⟨(R u79 Z744 79),(R Z5535 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1737,(R Z6719 u70 70),Z1737,Z1737⟩,⟨(R u36 Z2664 36),Z7759,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3737⟩,⟨⟨(R Z1048 u22 22),(R Z5845 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z1939 40),Z6855,(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z2989,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5177 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1369,Z6242,Z1369,Z1369⟩,⟨(R u36 Z2250 36),(R (R Z7285 u82 82) u118 118),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3196⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1516,Z6532,Z1516,Z1516⟩,⟨(R u49 Z2521 49),(R Z7641 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3488⟩,⟨⟨(R u15 Z768 15),(R Z5636 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1822 36),(R (R Z6762 u82 82) u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2738 113),Z7847,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3847⟩,⟨⟨(R u88 Z1159 88),Z5972,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R Z6934 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3018,(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R (R Z5206 u22 22) u84 84) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1399,Z6292,Z1399,Z1399⟩,⟨Z2338,Z7333,Z2338,Z2338⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z616 76),(R (R Z5371 u22 22) u86 86),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1551 u86 86),Z6584,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2540 113),Z7677,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨(R Z887 u22 22),Z5793,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1838 36),Z6807,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u127 Z2840 127),Z3886⟩,⟨⟨Z1236,(R (R Z6036 u70 70) u82 82),Z1236,Z1236⟩,⟨(R u40 Z2044 40),(R (R Z6999 u70 70) u118 118),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3086,Z4825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4869 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1256,(R Z6054 u70 70),Z1256,Z1256⟩,⟨(R u40 Z2050 40),(R Z7028 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3095⟩,⟨⟨(R u79 Z331 79),(R Z5229 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1409,Z6312,Z1409,Z1409⟩,⟨Z2344,(R Z7341 u118 118),Z2344,Z2344⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5385 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6608,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z7682,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨Z924,(R Z5799 u106 106),Z924,Z924⟩,⟨Z1899,Z6817,Z1899,Z1899⟩,(R u127 Z2850 127),(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4890 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1290,(R (R Z6094 u70 70) u118 118),Z1290,Z1290⟩,⟨Z2142,(R Z7191 u82 82),Z2142,Z2142⟩,Z3115⟩,⟨⟨(R Z429 u10 10),(R Z5289 u84 84),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1465,Z6440,Z1465,Z1465⟩,⟨Z2363,Z7396,Z2363,Z2363⟩,(R u63 Z3270 63)⟩,⟨⟨(R u74 Z704 74),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6680,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R Z7728 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3661⟩,⟨⟨Z978,Z5825,Z978,Z978⟩,⟨(R u40 Z1928 40),Z6835,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u113 Z2952 113),(R (R Z4278 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5085 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R Z6204 u82 82),Z1327,Z1327⟩,⟨Z2236,(R Z7237 u82 82),Z2236,Z2236⟩,(R u127 Z3162 127)⟩,⟨⟨Z512,(R (R (R Z5333 u22 22) u86 86) u106 106),Z512,Z512⟩,⟨Z1497,Z6494,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7602,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3326⟩,⟨⟨(R u79 Z749 79),(R Z5566 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z6730 u70 70),Z1765,Z1765⟩,⟨Z2684,(R Z7768 u118 118),Z2684,Z2684⟩,Z3762⟩,⟨⟨(R Z1071 u86 86),(R Z5857 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z6877,Z1944,Z1944⟩,Z2998,(R Z4593 u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1381,Z6256,Z1381,Z1381⟩,⟨(R u76 Z2278 76),(R Z7291 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3210⟩,⟨⟨(R u76 Z601 76),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1532,Z6548,Z1532,Z1532⟩,⟨(R u113 Z2527 113),Z7648,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5723,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1827 36),Z6769,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2750 u118 118),Z3861⟩,⟨⟨Z1181,Z5992,Z1181,Z1181⟩,⟨(R u40 Z2032 40),(R Z6979 u70 70),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u127 Z3049 127),(R Z4782 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4876 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1262,(R Z6062 u70 70),Z1262,Z1262⟩,⟨Z2099,(R (R Z7036 u70 70) u118 118),Z2099,Z2099⟩,Z3100⟩,⟨⟨(R u79 Z341 79),(R (R Z5243 u84 84) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1424,(R Z6344 u118 118),Z1424,Z1424⟩,⟨Z2349,Z7347,Z2349,Z2349⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5392 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6620,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7687 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨Z941,Z5808,Z941,Z941⟩,⟨Z1906,Z6821,Z1906,Z1906⟩,(R u40 Z2871 40),(R (R (R Z4190 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4898 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1297,(R Z6170 u82 82),Z1297,Z1297⟩,⟨Z2150,(R Z7216 u82 82),Z2150,Z2150⟩,Z3120⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5308 u84 84) u112 112),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1479,Z6452,Z1479,Z1479⟩,⟨Z2382,Z7431,Z2382,Z2382⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z721 u70 70),(R (R (R Z5413 u22 22) u86 86) u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6688,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z7736,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨Z985,(R Z5832 u112 112),Z985,Z985⟩,⟨Z1932,Z6839,Z1932,Z1932⟩,(R u113 Z2958 113),(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5144 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R Z6220 u82 82),Z1341,Z1341⟩,⟨Z2241,(R Z7247 u82 82),Z2241,Z2241⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5338 u22 22) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1503,Z6512,Z1503,Z1503⟩,⟨(R u40 Z2465 40),Z7631,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3378⟩,⟨⟨(R u79 Z753 79),Z5580,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R Z6752 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7810 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3774⟩,⟨⟨Z1129,Z5938,Z1129,Z1129⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6882,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3009,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,Z6278,Z1390,Z1390⟩,⟨Z2318,Z7304,Z2318,Z2318⟩,Z3219⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z5362 u22 22) u86 86),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1539,Z6560,Z1539,Z1539⟩,⟨(R u113 Z2531 113),Z7655,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6777 u118 118),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R Z2778 u22 22),Z3868⟩,⟨⟨(R u88 Z1228 88),Z6012,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6988 u70 70),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u127 Z3057 127),(R (R Z4790 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1274,(R Z6078 u70 70),Z1274,Z1274⟩,⟨(R Z2131 u106 106),(R Z7177 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3107⟩,⟨⟨Z349,(R Z5257 u84 84),Z349,Z349⟩,⟨(R u76 Z1432 76),Z6410,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2353,(R Z7351 u118 118),Z2353,Z2353⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z6656,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z7694,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3618⟩,⟨⟨(R Z964 u84 84),Z5815,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z6826,Z1919,Z1919⟩,Z2912,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5075 u22 22) u86 86),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1306,(R Z6184 u82 82),Z1306,Z1306⟩,⟨Z2212,(R Z7224 u82 82),Z2212,Z2212⟩,Z3124⟩,⟨⟨(R u65 Z450 65),(R (R Z5316 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,Z6464,Z1483,Z1483⟩,⟨(R (R Z2395 u106 106) u112 112),Z7567,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z741 15),(R Z5514 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R Z6704 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7754,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3719⟩,⟨⟨Z1037,(R (R Z5839 u106 106) u112 112),Z1037,Z1037⟩,⟨(R u40 Z1936 40),Z6850,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2981,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5162,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1363,(R (R Z6228 u82 82) u118 118),Z1363,Z1363⟩,⟨Z2245,(R Z7260 u82 82),Z2245,Z2245⟩,Z3188⟩,⟨⟨(R u79 Z555 79),(R (R Z5343 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6524,Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z7638,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u15 Z761 15),Z5599,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6759 u82 82),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2706 49),Z7839,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3816⟩,⟨⟨(R Z1154 u24 24),(R Z5964 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1978 40),(R Z6920 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3015 u106 106),Z4759⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1395,(R Z6286 u118 118),Z1395,Z1395⟩,⟨Z2328,Z7322,Z2328,Z2328⟩,(R Z3227 u118 118)⟩,⟨⟨(R u76 Z609 76),(R (R Z5367 u22 22) u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1548 u86 86),Z6568,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2535 113),Z7664,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5749 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6788,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R u63 Z2826 63),Z3880⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z6024 u118 118),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z6996 u70 70),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,Z3068,(R (R Z4797 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4885 u106 106) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1286,(R Z6086 u70 70),Z1286,Z1286⟩,⟨Z2137,(R Z7185 u82 82),Z2137,Z2137⟩,Z3111⟩,⟨⟨(R u88 Z396 88),(R Z5282 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1442 u84 84),Z6428,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2358,Z7389,Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨Z691,(R (R (R Z5402 u22 22) u86 86) u106 106),Z691,Z691⟩,⟨(R u88 Z1647 88),Z6672,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2597 49),Z7709,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3635⟩,⟨⟨Z969,(R Z5820 u106 106),Z969,Z969⟩,⟨Z1924,Z6830,Z1924,Z1924⟩,(R u113 Z2940 113),(R (R Z4259 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u74 Z1320 74),(R Z6192 u82 82),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2219,(R Z7233 u82 82),Z2219,Z2219⟩,(R u127 Z3151 127)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R Z5327 u22 22) u86 86),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1493,Z6482,Z1493,Z1493⟩,⟨(R (R Z2400 u106 106) u112 112),Z7584,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3321⟩,⟨⟨(R u79 Z745 79),(R Z5538 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6720 u70 70),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2665,Z7760,Z2665,Z2665⟩,Z3739⟩,⟨⟨Z1063,(R Z5846 u106 106),Z1063,Z1063⟩,⟨(R u40 Z1940 40),(R Z6861 u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2990,Z4470⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5183 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1370,Z6246,Z1370,Z1370⟩,⟨(R u36 Z2253 36),(R Z7286 u82 82),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3197⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z5350 u22 22) u86 86),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1519,Z6536,Z1519,Z1519⟩,⟨(R u49 Z2522 49),Z7642,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3489⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5639 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z6763 u82 82),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2739 113),(R Z7849 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3849⟩,⟨⟨(R u88 Z1161 88),Z5980,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R Z6971 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3024 63),(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1401,Z6300,Z1401,Z1401⟩,⟨Z2340,Z7335,Z2340,Z2340⟩,(R u63 Z3247 63)⟩,⟨⟨Z618,(R (R Z5372 u22 22) u86 86),Z618,Z618⟩,⟨(R Z1552 u86 86),Z6588,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2541,Z7678,Z2541,Z2541⟩,Z3560⟩,⟨⟨Z888,Z5794,Z888,Z888⟩,⟨Z1871,Z6808,Z1871,Z1871⟩,(R u127 Z2841 127),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z1241,(R Z6038 u70 70),Z1241,Z1241⟩,⟨(R u40 Z2045 40),(R Z7000 u70 70),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z3087,Z4851⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23318 ok23318)
