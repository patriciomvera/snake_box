import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s18680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123152819290156) (lf 57349) (lf 57349)) (node (lf 33538661720085) (lf 1004413778718703654) (lf 33538661720085) (lf 33538661720085)) (node (lf 778327) (lf 8707628904894762926116) (lf 778327) (lf 778327)) (lf 3375425)) (node (node (lf 13624369291) (lf 109963377279030) (lf 13624369291) (lf 13624369291)) (node (lf 68723570810909) (lf 909832140706365500) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 8707746001783609655338) (lf 7181262891) (lf 7181262891)) (lf 1008913529384468508)) (node (node (lf 6107389979) (lf 123152819290196) (lf 6107389979) (lf 6107389979)) (node (lf 58829979607051) (lf 16376127592) (lf 58829979607051) (lf 58829979607051)) (node (lf 113643749955258445145505848) (lf 1098993770953326660) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 117661167542358)) (node (node (lf 88255274414894044026257412) (lf 134153237528588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 135804250415315) (lf 7453331359479384997900) (lf 135804250415315) (lf 135804250415315)) (lf 2105473) (lf 109961632448540))) (node (node (node (lf 1597579) (lf 963870381587218484) (lf 1597579) (lf 1597579)) (node (lf 9076653868811560468630) (lf 891817740988891178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 7969876235535350530084) (lf 843843) (lf 843843)) (lf 3277139)) (node (node (lf 1163404) (lf 113263120072768) (lf 1163404) (lf 1163404)) (node (lf 11806492703664705601592) (lf 1004418178778546244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138554371817700) (lf 1098986073163857970) (lf 138554371817700) (lf 138554371817700)) (lf 10939433004)) (node (node (lf 85835946946058649289785356) (lf 105015977410568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 761925) (lf 846767993437601800) (lf 761925) (lf 761925)) (node (lf 16846119099) (lf 1098999268914200650) (lf 16846119099) (lf 16846119099)) (lf 123158389325908)) (node (node (lf 32438747488267) (lf 1004413777510744084) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711885015) (lf 1098989369148653580) (lf 16711885015) (lf 16711885015)) (lf 3187075) (lf 102258474074156))) (node (node (node (lf 11074117765) (lf 13422460980) (lf 11074117765) (lf 11074117765)) (node (lf 94905178124558541550665754) (lf 891817741525762098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1098997067340775460) (lf 1990851) (lf 1990851)) (lf 3211625)) (node (node (lf 46732801187861) (lf 119854284357696) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940565910645915652) (lf 1062958376529264710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 8117450199120411656248) (lf 7718199347) (lf 7718199347)) (lf 117660831105076)) (node (node (lf 270351) (lf 16376127496) (lf 270351) (lf 270351)) (node (lf 794703) (lf 990910671452045320) (lf 794703) (lf 794703)) (lf 141304224719037) (lf 1135043456478969976)) (node (node (lf 59926403915789) (lf 860288694903832612) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029609626) (lf 801722104512135188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077) (lf 102258876825644))) (node (node (node (lf 145136138895364) (lf 981902372551442484) (lf 145136138895364) (lf 145136138895364)) (node (lf 35738222026781) (lf 882810542673657912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 8707836071577133973542) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 14429642899) (lf 117661166862422) (lf 14429642899) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 1004423677276291154) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138555110105316) (lf 972880880585080892) (lf 138555110105316) (lf 138555110105316)) (lf 927848738104918074)) (node (node (lf 6509830173) (lf 882810539720867852) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 8707601870102859120652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 115457138689183988937637950) (lf 85769423585308)) (node (node (lf 92487031319405306755432466) (lf 105014367158308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057693) (lf 1098997066267033620) (lf 68725987057693) (lf 68725987057693)) (lf 3408175) (lf 119860189937708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4295393326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 1004423674323501094) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 1098976176619536420) (lf 1827031) (lf 1827031)) (lf 3506497)) (node (node (lf 10537246859) (lf 1008906378532257846) (lf 10537246859) (lf 10537246859)) (node (lf 12685099164) (lf 972882535489667132) (lf 12685099164) (lf 12685099164)) (node (lf 15906726059) (lf 1062942977796407338) (lf 15906726059) (lf 15906726059)) (lf 1135014318951071772)) (node (node (lf 14698127515) (lf 1117015860944175200) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173196812426) (lf 666609712007053320) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 141303956054201) (lf 1098997069488259140) (lf 141303956054201) (lf 141303956054201)) (lf 13423108208)) (node (node (lf 56628540203047) (lf 860278798225293332) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191327264458147414166) (lf 8707709956493916209164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067521) (lf 1117002669220626460))) (node (node (node (lf 1089541) (lf 109963645501492) (lf 1089541) (lf 1089541)) (node (lf 66524816023607) (lf 972882534281707562) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1098986072224333860) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 5570453523) (lf 136352864600128) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 122608700686404) (lf 1597507) (lf 1597507)) (node (lf 138554371817700) (lf 1098997068280299570) (lf 138554371817700) (lf 138554371817700)) (lf 123158389325868)) (node (node (lf 103914386186381) (lf 108864469516296) (lf 103914386186381) (lf 103914386186381)) (node (lf 761869) (lf 972875381952888840) (lf 761869) (lf 761869)) (node (lf 14020102025499227553852) (lf 134154512302162) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 117660831318102)) (node (node (lf 128655344099490) (lf 1004423673115541524) (lf 128655344099490) (lf 128655344099490)) (node (lf 16711885001) (lf 1062926485121990668) (lf 16711885001) (lf 16711885001)) (lf 3293443) (lf 13422198828))) (node (node (node (lf 13221798021) (lf 136352864600116) (lf 13221798021) (lf 13221798021)) (node (lf 103916399583387) (lf 1004418177570586674) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 1062939679261524004) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 83418980840616371454885892) (lf 136347495825472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1026930679425286276) (lf 1004418179181199434) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443662515) (lf 8707854095871248138296) (lf 16443662515) (lf 16443662515)) (lf 136350381572148)) (node (node (lf 86441664369572614215221262) (lf 860277698176778252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 16375414792) (lf 1728595) (lf 1728595)) (lf 139104664527069) (lf 109961632120860)) (node (node (lf 61026049810471) (lf 882810541331480612) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510321755) (lf 8117414150532183326740) (lf 6510321755) (lf 6510321755)) (lf 3195173) (lf 1008908577555300396))) (node (node (node (lf 17716813828) (lf 1117012562409111604) (lf 17716813828) (lf 17716813828)) (node (lf 68723570860085) (lf 909832140437930040) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 6936777505910978658346) (lf 16040911047) (lf 16040911047)) (lf 3539327)) (node (node (lf 12416376981) (lf 1117015866312949856) (lf 12416376981) (lf 12416376981)) (node (lf 119310502125765) (lf 134155385585746) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121147479) (lf 8707854098070271393852) (lf 8121147479) (lf 8121147479)) (lf 107214866874426)) (node (node (lf 319523) (lf 909832137485139980) (lf 319523) (lf 319523)) (node (lf 51132995625029) (lf 7231889365801174908940) (lf 51132995625029) (lf 51132995625029)) (lf 2105567) (lf 8264961085922410414108)) (node (node (lf 1089971177395601554) (lf 134155385208868) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103322218715) (lf 1062930883168501780) (lf 139103322218715) (lf 139103322218715)) (lf 3359031) (lf 138551887888428)))) (node (node (node (node (lf 1335429) (lf 837769590141796398) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123407855638) (lf 1062972118746890278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537184) (lf 1098979475154468900) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195205)) (node (node (lf 3154239499) (lf 9150593966940080570422) (lf 3154239499) (lf 3154239499)) (node (lf 16912982172) (lf 1062954528037240892) (lf 16912982172) (lf 16912982172)) (node (lf 16846250155) (lf 1098979476093993010) (lf 16846250155) (lf 16846250155)) (lf 13086654508)) (node (node (lf 14698373275) (lf 105014366601224) (lf 14698373275) (lf 14698373275)) (node (lf 893003) (lf 134149813927944) (lf 893003) (lf 893003)) (node (lf 8389615707) (lf 134153572778052) (lf 8389615707) (lf 8389615707)) (lf 113255335444515)) (node (node (lf 12416508069) (lf 1004403881905946644) (lf 12416508069) (lf 12416508069)) (node (lf 1777753) (lf 8117450174931155845132) (lf 1777753) (lf 1777753)) (lf 8657969249) (lf 1008892084881096732))) (node (node (node (lf 4630585349) (lf 13422297140) (lf 4630585349) (lf 4630585349)) (node (lf 1515703) (lf 1062954526829281322) (lf 1515703) (lf 1515703)) (node (lf 1876131) (lf 7969903257133114802212) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 14161191059) (lf 113257214492736) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 134155385471044) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 134152364818482) (lf 7584210991) (lf 7584210991)) (lf 10939269166)) (node (node (lf 121508719730837) (lf 115461539381256) (lf 121508719730837) (lf 121508719730837)) (node (lf 7315431437) (lf 1062952873400696840) (lf 7315431437) (lf 7315431437)) (node (lf 14020102025498287898684) (lf 1099008066215313500) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 1135026963804553306)) (node (node (lf 33538124898341) (lf 1062972117538930708) (lf 33538124898341) (lf 33538124898341)) (node (lf 104576584825608357357961242) (lf 7748371182666264117268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681) (lf 7516618796))) (node (node (node (lf 4764803079) (lf 981897974504865844) (lf 4764803079) (lf 4764803079)) (node (lf 7010609527555859234970) (lf 1004423675128807474) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 6936777503711955402790) (lf 7315693605) (lf 7315693605)) (lf 3506553)) (node (node (lf 1237015) (lf 113263120351310) (lf 1237015) (lf 1237015)) (node (lf 12027664488512300269574) (lf 111063493050442) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 8117450201319434911804) (lf 16309182643) (lf 16309182643)) (lf 109964250497078)) (node (node (lf 1826971) (lf 860280996711710732) (lf 1826971) (lf 1826971)) (node (lf 63228026216531) (lf 1098959682334261260) (lf 63228026216531) (lf 63228026216531)) (lf 9445872513900345131228) (lf 1116978477548273692)) (node (node (lf 32439284441139) (lf 909832139095752740) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605909) (lf 7969876226739257507860) (lf 68725718605909) (lf 68725718605909)) (lf 3162407) (lf 119852807749676))) (node (node (node (lf 2885902347) (lf 1135043453861691444) (lf 2885902347) (lf 2885902347)) (node (lf 35738221977645) (lf 1062954527768805432) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 7231970447087142141994) (lf 15503777959) (lf 15503777959)) (lf 89620667007004)) (node (node (lf 12349259924) (lf 963883575726997582) (lf 12349259924) (lf 12349259924)) (node (lf 118760746303684) (lf 1062972122102333528) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880247) (lf 1099008064067829820) (lf 16577880247) (lf 16577880247)) (lf 123156241842240)) (node (node (lf 1368227) (lf 972882532268441612) (lf 1368227) (lf 1368227)) (node (lf 51133264076821) (lf 765688909446594572) (lf 51133264076821) (lf 51133264076821)) (lf 2056415) (lf 9297996768450533867548)) (node (node (lf 31339638579237) (lf 860288695038050342) (lf 31339638579237) (lf 31339638579237)) (node (lf 138553499295962) (lf 1098969579549671460) (lf 138553499295962) (lf 138553499295962)) (lf 3522871) (lf 117653516222508)))) (node (node (node (node (lf 1335431) (lf 837769590141796404) (lf 1335431) (lf 1335431)) (node (lf 7010591510958326464662) (lf 860288695306485802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668572) (lf 8707709969688055742500) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 1171591) (lf 1008908577555349562) (lf 1171591) (lf 1171591)) (node (lf 516143) (lf 891820491177246788) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 8707709977384637136946) (lf 8389533805) (lf 8389533805)) (lf 102259078152236)) (node (node (lf 33537319477269) (lf 105014769303560) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033730061) (lf 846766893925957640) (lf 5033730061) (lf 5033730061)) (node (lf 8255135803) (lf 8117513259410799607882) (lf 8255135803) (lf 8255135803)) (lf 1117005970372755534)) (node (node (lf 1400875) (lf 1004410478975811604) (lf 1400875) (lf 1400875)) (node (lf 66526963769429) (lf 1098987170125365260) (lf 66526963769429) (lf 66526963769429)) (lf 17249050849) (lf 1008892085954936860))) (node (node (node (lf 2483200005) (lf 7516717108) (lf 2483200005) (lf 2483200005)) (node (lf 1531963) (lf 860290894866645042) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 8117513238520078680100) (lf 1892515) (lf 1892515)) (lf 3162467)) (node (node (lf 14161240211) (lf 136347495596096) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 1004421477447696454) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 8117414170323392626744) (lf 62129856946281) (lf 62129856946281)) (lf 10939662382)) (node (node (lf 990895282651873428) (lf 122610311200776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1071978770998051014) (lf 972888576092618760) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139105067180221) (lf 1135030264486920288)) (node (node (lf 59927477723179) (lf 1004393987374891044) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510733373595) (lf 1098969578475929620) (lf 121510733373595) (lf 121510733373595)) (lf 3277077) (lf 100059853537324))) (node (node (node (lf 11208417415) (lf 117653516222516) (lf 11208417415) (lf 11208417415)) (node (lf 9224227823600260169882) (lf 134153237839922) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 1098986072358551590) (lf 15906676901) (lf 15906676901)) (lf 3375485)) (node (node (lf 1237127) (lf 123158724870228) (lf 1237127) (lf 1237127)) (node (lf 113812943986823) (lf 134153976143946) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135043461982863588) (lf 8707773033276978577468) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 102265520652346)) (node (node (lf 1564815) (lf 860288693293219852) (lf 1564815) (lf 1564815)) (node (lf 1089990970954113218) (lf 7305649320498383061004) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9335178535360133824700) (lf 85766202359836)) (node (node (lf 63225878470707) (lf 972882533879054372) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321749) (lf 7969903248337021779988) (lf 6510321749) (lf 6510321749)) (lf 3375405) (lf 138546787123244))) (node (node (node (lf 11476770955) (lf 109963377115190) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311917) (lf 882810542942093372) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361844068098148) (lf 8117414162626811232298) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 89620667170844)) (node (node (lf 1269787) (lf 1008923970718318676) (lf 1269787) (lf 1269787)) (node (lf 6107553867) (lf 134155184103516) (lf 6107553867) (lf 6107553867)) (node (lf 66527500640313) (lf 8117477227315245695044) (lf 66527500640313) (lf 66527500640313)) (lf 113263120769102)) (node (node (lf 55528894341157) (lf 105012756545548) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (lf 2023615) (lf 1008892084880932892)) (node (node (lf 29140480991253) (lf 882810541465698342) (lf 29140480991253) (lf 29140480991253)) (node (lf 138553297944732) (lf 7305676355290286866468) (lf 138553297944732) (lf 138553297944732)) (lf 3440955) (lf 138546787287084))))) (node (node (node (node (node (lf 155655) (lf 1117015860944044076) (lf 155655) (lf 155655)) (node (lf 11363464596172608782372) (lf 1004418176765280294) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 778319) (lf 1098971778572959780) (lf 778319) (lf 778319)) (lf 3408193)) (node (node (lf 13624500363) (lf 109963377508406) (lf 13624500363) (lf 13624500363)) (node (lf 68723570745373) (lf 1004413780195098684) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 8707755008982864412714) (lf 16040960235) (lf 16040960235)) (lf 89620667564060)) (node (node (lf 10537361555) (lf 1008926170815397978) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173398212802) (lf 16376389736) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905775554777) (lf 8117540277710028996676) (lf 136905775554777) (lf 136905775554777)) (lf 119860190797914)) (node (node (lf 125355399856260) (lf 134155385012236) (lf 125355399856260) (lf 125355399856260)) (node (lf 135804250415303) (lf 7969840193544191967244) (lf 135804250415303) (lf 135804250415303)) (lf 8658067577) (lf 981894680399265820))) (node (node (node (lf 1335443) (lf 981884780365135924) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 909832139498405930) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 8117450188125295378468) (lf 843811) (lf 843811)) (lf 3490133)) (node (node (lf 1204243) (lf 13422460992) (lf 1204243) (lf 1204243)) (node (lf 96718788228421268288241696) (lf 1004421477313478724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554371817700) (lf 1098987172675502130) (lf 138554371817700) (lf 138554371817700)) (lf 13086916652)) (node (node (lf 85837127663781805736280084) (lf 122608163454984) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 892997) (lf 846770192460890120) (lf 892997) (lf 892997)) (node (lf 2072701) (lf 1099008065007353930) (lf 2072701) (lf 2072701)) (lf 13087146068)) (node (node (lf 58827831894059) (lf 945860935041040404) (lf 58827831894059) (lf 58827831894059)) (node (lf 136904298930377) (lf 8117513225325939146764) (lf 136904298930377) (lf 136904298930377)) (lf 3195139) (lf 100059182432300))) (node (node (node (lf 13221601413) (lf 119860189937716) (lf 13221601413) (lf 13221601413)) (node (lf 94905178124558541550600218) (lf 1004411580500721714) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 990882084955062308) (lf 1990819) (lf 1990819)) (lf 3309929)) (node (node (lf 10182836931262867980292) (lf 1135026961187029056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125907571875973) (lf 1062972120894373958) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577896691) (lf 8707746009480191049784) (lf 16577896691) (lf 16577896691)) (lf 119852807651363)) (node (node (lf 221207) (lf 16376389640) (lf 221207) (lf 221207)) (node (lf 925775) (lf 1062968266563715080) (lf 925775) (lf 925775)) (lf 141304224653533) (lf 85765396987932)) (node (node (lf 59927477723149) (lf 1004403882979688484) (lf 59927477723149) (lf 59927477723149)) (node (lf 9224371956382669815962) (lf 1098976175545794580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007) (lf 109963645501484))) (node (node (node (lf 145136138895364) (lf 1008923970718318644) (lf 145136138895364) (lf 145136138895364)) (node (lf 68723839311931) (lf 1004410481391730744) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 1098999266498281510) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 12282159239) (lf 1117010368754810966) (lf 12282159239) (lf 12282159239)) (node (lf 8486430125394151096454) (lf 122609640210514) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023543) (lf 8707836083671761879100) (lf 2023543) (lf 2023543)) (lf 102265520816186)) (node (node (lf 6510092321) (lf 1004410478438940684) (lf 6510092321) (lf 6510092321)) (node (lf 51133264076883) (lf 1098968478427414540) (lf 51133264076883) (lf 51133264076883)) (lf 2105595) (lf 1116978477548339228)) (node (node (lf 133602945163411) (lf 1062954526426628132) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369941) (lf 990873288862040084) (lf 8389369941) (lf 8389369941)) (lf 3162419) (lf 123158724870188)))) (node (node (node (node (lf 1106053) (lf 13422198830) (lf 1106053) (lf 1106053)) (node (lf 30239992635415) (lf 105014501376038) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 6936804524210208047140) (lf 1827023) (lf 1827023)) (lf 3522881)) (node (node (lf 10537246853) (lf 100063075008566) (lf 10537246853) (lf 10537246853)) (node (lf 16912982202) (lf 1004421476776607804) (lf 16912982202) (lf 16912982202)) (node (lf 16040943819) (lf 134151827947562) (lf 16040943819) (lf 16040943819)) (lf 10939121708)) (node (node (lf 12550627475) (lf 105012755791880) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 738667307118723080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153058410315284664) (lf 8707854102468317904964) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13423370352)) (node (node (lf 10847144912192639614982) (lf 1004393986301149204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798002144061571222) (lf 1098981672567144460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658034801) (lf 1135017067730141212))) (node (node (node (lf 872488965) (lf 102260219002932) (lf 872488965) (lf 872488965)) (node (lf 66524816023605) (lf 990896932791222314) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 7969885242734605287460) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 10134659219) (lf 138551887888448) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 1062957277017636932) (lf 565315) (lf 565315)) (node (lf 16913375460) (lf 990889781536456754) (lf 16913375460) (lf 16913375460)) (lf 10939662380)) (node (node (lf 121506572230797) (lf 122608834625544) (lf 121506572230797) (lf 121506572230797)) (node (lf 892941) (lf 134152364376072) (lf 892941) (lf 892941)) (node (lf 14020102025499227422780) (lf 1099008065544224850) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 1135024766928781398)) (node (node (lf 128654337392778) (lf 105013293416468) (lf 128654337392778) (lf 128654337392778)) (node (lf 1117015867454570696) (lf 134149814681612) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326211) (lf 5637570604))) (node (node (node (lf 882795696851353733) (lf 138551887888436) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 102816351084699) (lf 972882534818578482) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 134151425294372) (lf 7047258181) (lf 7047258181)) (lf 3375481)) (node (node (lf 10537312403) (lf 963883583377424462) (lf 10537312403) (lf 10537312403)) (node (lf 1026930679425286276) (lf 972888583004946506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577880243) (lf 134152767471672) (lf 16577880243) (lf 16577880243)) (lf 136352529055796)) (node (node (lf 1269911) (lf 1004392886252634124) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 134156257165320) (lf 50033618231379) (lf 50033618231379)) (lf 139104664527037) (lf 85767544471580)) (node (node (lf 11142328850567594852366) (lf 1004410480049553444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057755) (lf 846758100785922068) (lf 68725987057755) (lf 68725987057755)) (lf 3260709) (lf 1135009369000722476))) (node (node (node (lf 1138699) (lf 123152819290164) (lf 1138699) (lf 1138699)) (node (lf 33539064438813) (lf 1004413779926663224) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 1098976177022189610) (lf 16040911015) (lf 16040911015)) (lf 89620667195420)) (node (node (lf 14563860629) (lf 1135030264822464608) (lf 14563860629) (lf 14563860629)) (node (lf 118760746303684) (lf 990910678095855704) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147447) (lf 1098999267974676540) (lf 8121147447) (lf 8121147447)) (lf 1135009371618508858)) (node (node (lf 352291) (lf 1004413776973873164) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 7305676342096147333132) (lf 51132995624981) (lf 51132995624981)) (lf 2105535) (lf 837755296893321244)) (node (node (lf 1089973376418857106) (lf 1004396186532397094) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709890977949) (lf 134150351552532) (lf 123709890977949) (lf 123709890977949)) (lf 3408183) (lf 113255335444524)))) (node (node (node (node (lf 1597573) (lf 100059853537326) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407757334) (lf 134153237741606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 141302345474265) (lf 7969840206738331500580) (lf 141302345474265) (lf 141302345474265)) (lf 3260741)) (node (node (lf 3154239495) (lf 109963645550650) (lf 3154239495) (lf 3154239495)) (node (lf 532543) (lf 1062972120223285308) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 7969840214434912895026) (lf 15772246187) (lf 15772246187)) (lf 100066497314860)) (node (node (lf 8043618171440365453450) (lf 122606552645640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614413) (lf 738671705165299720) (lf 614413) (lf 614413)) (node (lf 8389615675) (lf 1099008064604700740) (lf 8389615675) (lf 8389615675)) (lf 113262784577614)) (node (node (lf 1515687) (lf 860290892853379092) (lf 1515687) (lf 1515687)) (node (lf 53332287348821) (lf 8707745985290935238668) (lf 53332287348821) (lf 53332287348821)) (lf 8657969217) (lf 1134992876326518812))) (node (node (node (lf 1409392645) (lf 5637668916) (lf 1409392645) (lf 1409392645)) (node (lf 16711622839) (lf 134153237774378) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 8117477209723059650596) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 12013723795) (lf 119852807913536) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 1004413780866187334) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 1099008063396741170) (lf 7449731119) (lf 7449731119)) (lf 13423108142)) (node (node (lf 121508719730829) (lf 122609640030216) (lf 121508719730829) (lf 121508719730829)) (node (lf 7315628045) (lf 972885277557686280) (lf 7315628045) (lf 7315628045)) (node (lf 139105067245805) (lf 134156257165416) (lf 139105067245805) (lf 139105067245805)) (lf 1135026965952036954)) (node (node (lf 24741897609229) (lf 134153237594132) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357895706) (lf 7969732111551181389844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449) (lf 136347495333932))) (node (node (node (lf 4765048839) (lf 1008919572671742004) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150620029098) (lf 105015306682418) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 1098976176753754150) (lf 6778560549) (lf 6778560549)) (lf 3539321)) (node (node (lf 3691175955) (lf 1117005970708299854) (lf 3691175955) (lf 3691175955)) (node (lf 12027736546106338197510) (lf 122609103339594) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104933028083) (lf 8707746011679214305340) (lf 139104933028083) (lf 139104933028083)) (lf 1008913531129298998)) (node (node (lf 1237135) (lf 1004396184787566604) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 6272631652368769122316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9445872513900345131196) (lf 1134992876326191132)) (node (node (lf 30240126951443) (lf 1004413778584485924) (lf 30240126951443) (lf 30240126951443)) (node (lf 51133398294557) (lf 8707745989688981749780) (lf 51133398294557) (lf 51133398294557)) (lf 3211559) (lf 123151745286188))) (node (node (node (lf 5033517067) (lf 837769590544482358) (lf 5033517067) (lf 5033517067)) (node (lf 35738221977629) (lf 1062972119954849848) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 7305757423382114566186) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 89620667072540)) (node (node (lf 14496743572) (lf 981897974504915022) (lf 14496743572) (lf 14496743572)) (node (lf 14497161414) (lf 134154915668056) (lf 14497161414) (lf 14497161414)) (node (lf 16577650871) (lf 7969885260326791331908) (lf 16577650871) (lf 16577650871)) (lf 10939662400)) (node (node (lf 1400995) (lf 1004421473555382284) (lf 1400995) (lf 1400995)) (node (lf 48933972254741) (lf 8707628891700623392780) (lf 48933972254741) (lf 48933972254741)) (lf 2056383) (lf 109961632284700)) (node (node (lf 31339638579221) (lf 1004403883113906214) (lf 31339638579221) (lf 31339638579221)) (node (lf 123160135155868) (lf 6789167521225479897124) (lf 123160135155868) (lf 123160135155868)) (lf 3277113) (lf 123151745450028)))) (node (node (node (node (lf 1597575) (lf 100059853537332) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651925158) (lf 860290894329774122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668568) (lf 1098981674177757220) (lf 140752589668568) (lf 140752589668568)) (lf 3211591)) (node (node (lf 1695887) (lf 102262098100282) (lf 1695887) (lf 1695887)) (node (lf 1564859) (lf 1004411581708681284) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 1098981675117281330) (lf 68727060930605) (lf 68727060930605)) (lf 10939269164)) (node (node (lf 33537050976269) (lf 105015306240008) (lf 33537050976269) (lf 33537050976269)) (node (lf 7315628107) (lf 972867685371379720) (lf 7315628107) (lf 7315628107)) (node (lf 16980599003) (lf 1098993771355979850) (lf 16980599003) (lf 16980599003)) (lf 1135020368882270286)) (node (node (lf 32438747504683) (lf 891817739512496148) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709622509769) (lf 7969903243938975268876) (lf 123709622509769) (lf 123709622509769)) (lf 17249018081) (lf 9150593952646429409308))) (node (node (node (lf 4630683653) (lf 136347495432244) (lf 4630683653) (lf 4630683653)) (node (lf 33539064487979) (lf 1004406082942500914) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 1098993768805842980) (lf 1990891) (lf 1990891)) (lf 3195235)) (node (node (lf 14161436819) (lf 138546787287104) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 990900782491205702) (lf 1613893) (lf 1613893)) (node (lf 7584194665) (lf 8707709980683172020280) (lf 7584194665) (lf 7584194665)) (lf 138551552344110)) (node (node (lf 990895282651873420) (lf 12818645000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 999912930287337614) (lf 1062960569982205960) (lf 999912930287337614) (lf 999912930287337614)) (lf 139105067049149) (lf 136352529055856)) (node (node (lf 59926403964941) (lf 860280998322323492) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675210) (lf 6936741465019331723284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461) (lf 109963377033260))) (node (node (node (lf 13355901063) (lf 119852807913524) (lf 13355901063) (lf 13355901063)) (node (lf 1548349) (lf 134155385323570) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 8707755006783841157158) (lf 16443547845) (lf 16443547845)) (lf 3391869)) (node (node (lf 1499287) (lf 13422690388) (lf 1499287) (lf 1499287)) (node (lf 118210990497927) (lf 134155385520202) (lf 118210990497927) (lf 118210990497927)) (node (lf 138555110105330) (lf 1098989372369879100) (lf 138555110105330) (lf 138555110105330)) (lf 109963646361658)) (node (node (lf 1826959) (lf 1004403881369075724) (lf 1826959) (lf 1826959)) (node (lf 981902380672499858) (lf 7969732107153134878732) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445872510601273245884) (lf 109961632186396)) (node (node (lf 92484965266054652776169490) (lf 1004421475165995044) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725987057749) (lf 7969939277134040809492) (lf 68725987057749) (lf 68725987057749)) (lf 3391789) (lf 113263120072748))) (node (node (node (lf 13624254603) (lf 100061195796534) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311901) (lf 1004410481660166204) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 846770195413827626) (lf 1925227) (lf 1925227)) (lf 927848736091652124)) (node (node (lf 3959660571) (lf 117655261069396) (lf 3959660571) (lf 3959660571)) (node (lf 7181295691) (lf 134155385667676) (lf 7181295691) (lf 7181295691)) (node (lf 13872528070710259417176) (lf 8707773037675025088580) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 113263121031246)) (node (node (lf 10773132750418740527108) (lf 122604942589964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48934106587207) (lf 8707691942095406694412) (lf 48934106587207) (lf 48934106587207)) (lf 1958111) (lf 85769423683612)) (node (node (lf 33538930286629) (lf 1004410480183771174) (lf 33538930286629) (lf 33538930286629)) (node (lf 138553499295900) (lf 7969759141945038684196) (lf 138553499295900) (lf 138553499295900)) (lf 3522875) (lf 1008923970718318636))))) (node (node (node (node (node (lf 286727) (lf 136347495825452) (lf 286727) (lf 286727)) (node (lf 11363464596172608782356) (lf 972882534013272102) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1843423) (lf 6936777502612443775012) (lf 1843423) (lf 1843423)) (lf 3440961)) (node (node (lf 1155085) (lf 1117002670965456950) (lf 1155085) (lf 1155085)) (node (lf 95509714816837451367415836) (lf 945860937725395004) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846266603) (lf 8707854088174666743850) (lf 16846266603) (lf 16846266603)) (lf 107212853608476)) (node (node (lf 10537361547) (lf 9150593986731289870426) (lf 10537361547) (lf 10537361547)) (node (lf 981897982089117834) (lf 134156257845356) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905775325369) (lf 972885278631592004) (lf 136905775325369) (lf 136905775325369)) (lf 123158725419104)) (node (node (lf 1368103) (lf 860277698713649172) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 8117414146134136815628) (lf 119311441649815) (lf 119311441649815)) (lf 8658067569) (lf 1008916278163537948))) (node (node (node (lf 1597587) (lf 1008906378532012084) (lf 1597587) (lf 1597587)) (node (lf 35737953558581) (lf 1004413778987139114) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 882795693897973796) (lf 942187) (lf 942187)) (lf 3408215)) (node (node (lf 3422724115) (lf 123158724870208) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705601568) (lf 1004423676336767044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906717924) (lf 7969903264829696196658) (lf 15906717924) (lf 15906717924)) (lf 119857706909740)) (node (node (lf 85837127663781805736280076) (lf 107764957872136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565261) (lf 1062942977795899400) (lf 565261) (lf 565261)) (node (lf 68726792364093) (lf 1098997070427783250) (lf 68726792364093) (lf 68726792364093)) (lf 138551552344148)) (node (node (lf 90068884532266470469812234) (lf 972882532805312532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101272265) (lf 8117540246923703418892) (lf 15101272265) (lf 15101272265)) (lf 3219847) (lf 102258474123308))) (node (node (node (lf 11074183301) (lf 123158724870196) (lf 11074183301) (lf 11074183301)) (node (lf 103916399648939) (lf 909832140035276850) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 8707854084876131860516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342697)) (node (node (lf 10182981046450943836164) (lf 123152819290176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125357748953282) (lf 134153707708486) (lf 125357748953282) (lf 125357748953282)) (node (lf 16846332147) (lf 1098986073566511160) (lf 16846332147) (lf 16846332147)) (lf 119859854393396)) (node (node (lf 221199) (lf 860268902083624972) (lf 221199) (lf 221199)) (node (lf 7584096335) (lf 134154914824200) (lf 7584096335) (lf 7584096335)) (lf 141304224653501) (lf 837755296490553372)) (node (node (lf 11068532865973856059404) (lf 860290893927120932) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1810525) (lf 1098979474080727060) (lf 1810525) (lf 1810525)) (lf 3490079) (lf 102260219002924))) (node (node (node (lf 145136138895364) (lf 1008926169741606964) (lf 145136138895364) (lf 145136138895364)) (node (lf 33539064504365) (lf 891817741928415288) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274535) (lf 134151559512102) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 14429642887) (lf 1008926176720978010) (lf 14429642887) (lf 14429642887)) (node (lf 8486466154191170060422) (lf 1062964973599031378) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121147507) (lf 1098997068951388220) (lf 8121147507) (lf 8121147507)) (lf 1008908582051905594)) (node (node (lf 1335331) (lf 891817738975625228) (lf 1335331) (lf 1335331)) (node (lf 48933972369477) (lf 1098969577939058700) (lf 48933972369477) (lf 48933972369477)) (lf 2105591) (lf 1134992876326256668)) (node (node (lf 837769598262853778) (lf 1062972118612672548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820701) (lf 8707854076080038838292) (lf 6241820701) (lf 6241820701)) (lf 3375413) (lf 13422690348)))) (node (node (node (node (lf 1138821) (lf 5637570606) (lf 1138821) (lf 1138821)) (node (lf 65424633258023) (lf 122606687420454) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 7969822192339821985828) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 85771370446980) (lf 1116992771199762486) (lf 85771370446980) (lf 85771370446980)) (node (lf 138551150198940) (lf 990896933999181884) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943787) (lf 1099008062859870250) (lf 16040943787) (lf 16040943787)) (lf 10939170860)) (node (node (lf 14698111123) (lf 122604941836296) (lf 14698111123) (lf 14698111123)) (node (lf 614469) (lf 765688905285599240) (lf 614469) (lf 614469)) (node (lf 1153058410315055288) (lf 1098999268511547460) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 136352865214584)) (node (node (lf 1035927981061849222) (lf 860280997248581652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061472918) (lf 7453367388276404027404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034785) (lf 8043708243428550230044))) (node (node (node (lf 1409359877) (lf 102262098051124) (lf 1409359877) (lf 1409359877)) (node (lf 1405158271937331252) (lf 1004423674591936554) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1990885) (lf 8707755005684329529380) (lf 1990885) (lf 1990885)) (lf 3490139)) (node (node (lf 10403094675) (lf 113255335444544) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 1062972120760156228) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 8707854092572713254962) (lf 1957999) (lf 1957999)) (lf 138549404860460)) (node (node (lf 103914386137229) (lf 111063492804616) (lf 103914386137229) (lf 103914386137229)) (node (lf 7315628101) (lf 972878680487821320) (lf 7315628101) (lf 7315628101)) (node (lf 114852675792889672121417788) (lf 1098999269853724760) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1008926176385433690)) (node (node (lf 1053944578863022218) (lf 122605479460884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 1099008060846604300) (lf 1794139) (lf 1794139)) (lf 3178761) (lf 117653515960364))) (node (node (node (lf 1105927) (lf 113255335444532) (lf 1105927) (lf 1105927)) (node (lf 138001260109979) (lf 1004421476105519154) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 1099008062457217060) (lf 7047258149) (lf 7047258149)) (lf 3424633)) (node (node (lf 10537312389) (lf 981897981886939214) (lf 10537312389) (lf 10537312389)) (node (lf 125357547602052) (lf 1004421477716131914) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315731) (lf 1099008063799394360) (lf 16846315731) (lf 16846315731)) (lf 138549404860468)) (node (node (lf 1269903) (lf 860278797688422412) (lf 1269903) (lf 1269903)) (node (lf 63227757764691) (lf 6051198665889813790732) (lf 63227757764691) (lf 63227757764691)) (lf 139104664395965) (lf 963856087935975452)) (node (node (lf 11142328850567594819598) (lf 891817740586237988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555816989) (lf 8707709960891962720276) (lf 53332555816989) (lf 53332555816989)) (lf 3309861) (lf 13422297132))) (node (node (node (lf 2885787659) (lf 1117015860944044084) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860077) (lf 1004418177973239864) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 6936804527508742930474) (lf 16577781959) (lf 16577781959)) (lf 10939293740)) (node (node (lf 14564139159) (lf 136352864600176) (lf 14564139159) (lf 14564139159)) (node (lf 118760746303684) (lf 1004423677678944344) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986667575) (lf 1062952873401057340) (lf 7986667575) (lf 7986667575)) (lf 113262784528448)) (node (node (lf 417827) (lf 945860934504169484) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 7969759128750899150860) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 900822190524940316)) (node (node (lf 8929061901273685835922) (lf 860285396503117862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 1099008061383475220) (lf 139103053766813) (lf 139103053766813)) (lf 3424567) (lf 1008919572671741996)))) (node (node (node (node (lf 1138823) (lf 100061195714606) (lf 1138823) (lf 1138823)) (node (lf 101717107957927) (lf 134155385225254) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564942040) (lf 8117414159328276348964) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293509)) (node (node (lf 5301985295) (lf 102260219052090) (lf 5301985295) (lf 5301985295)) (node (lf 516155) (lf 134153237921852) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 8117414167024857743410) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 100060054863916)) (node (node (lf 1286173) (lf 105014500835336) (lf 1286173) (lf 1286173)) (node (lf 6241738821) (lf 134150350864392) (lf 6241738821) (lf 6241738821)) (node (lf 8255332411) (lf 1098999268645765190) (lf 8255332411) (lf 8255332411)) (lf 1008919579315667022)) (node (node (lf 1515685) (lf 1004406080929234964) (lf 1515685) (lf 1515685)) (node (lf 66526426882133) (lf 1098986070613721100) (lf 66526426882133) (lf 66526426882133)) (lf 8657838145) (lf 8265123215508996046876))) (node (node (node (lf 2483134469) (lf 117653516058676) (lf 2483134469) (lf 2483134469)) (node (lf 16711622839) (lf 134155385258026) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 8707773020082839044132) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 14161207443) (lf 123151745450048) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 1004418178912763974) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 7231970454783723536440) (lf 16040943823) (lf 16040943823)) (lf 113260637044782)) (node (node (lf 846763051944411276) (lf 122610042732552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5302214727) (lf 990899676335603720) (lf 5302214727) (lf 5302214727)) (lf 139105067245789) (lf 123158389456992)) (node (node (lf 59926403964965) (lf 134155385077780) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733439179) (lf 8117306064141126238228) (lf 121510733439179) (lf 121510733439179)) (lf 3326217) (lf 138546787024940))) (node (node (node (lf 11208351879) (lf 113257214492724) (lf 11208351879) (lf 11208351879)) (node (lf 9224227824150620029082) (lf 1062954527366152242) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 8707709970787567370278) (lf 16443613413) (lf 16443613413)) (lf 3187075)) (node (node (lf 5838921751) (lf 117661166649428) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504384708614) (lf 1062960575552520266) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104933028069) (lf 1098986073834946620) (lf 139104933028069) (lf 139104933028069)) (lf 1135007172595253302)) (node (node (lf 1564823) (lf 860285394758287372) (lf 1564823) (lf 1564823)) (node (lf 102158438020455122562727954) (lf 6936714439023520940044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9445872513900345000124) (lf 819740897712701468)) (node (node (lf 32439150206995) (lf 945860936114782244) (lf 32439150206995) (lf 32439150206995)) (node (lf 6241869853) (lf 1098986071150592020) (lf 6241869853) (lf 6241869853)) (lf 3309863) (lf 7516717100))) (node (node (node (lf 9597722763) (lf 837769591886659638) (lf 9597722763) (lf 9597722763)) (node (lf 68723839311925) (lf 134153237889080) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621357445551800420) (lf 7748479281151949111338) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 878301993364799516)) (node (node (lf 14497022102) (lf 1008919573745631310) (lf 14497022102) (lf 14497022102)) (node (lf 14497161412) (lf 122610311299164) (lf 14497161412) (lf 14497161412)) (node (lf 9150697582724241866934) (lf 7748542345840383574084) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13087146048)) (node (node (lf 1466531) (lf 990896930777956364) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 1098971776962347020) (lf 51132995510293) (lf 51132995510293)) (lf 2023663) (lf 927827290380304412)) (node (node (lf 33538661834789) (lf 860290894061338662) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266232520860) (lf 6936741473815424745508) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3359035) (lf 7516880940)))) (node (node (node (node (lf 1204363) (lf 109963377033268) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925142) (lf 1004406082405629994) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 7453367401470543560740) (lf 843877) (lf 843877)) (lf 3342663)) (node (node (lf 13892706439) (lf 1135009369000771642) (lf 13892706439) (lf 13892706439)) (node (lf 1564855) (lf 909834889686761540) (lf 1564855) (lf 1564855)) (node (lf 7584194605) (lf 7969876243231931924530) (lf 7584194605) (lf 7584194605)) (lf 13423108140)) (node (node (lf 51129237020685) (lf 122607492284424) (lf 51129237020685) (lf 51129237020685)) (node (lf 6241738765) (lf 1062939679260966920) (lf 6241738765) (lf 6241738765)) (node (lf 16980598971) (lf 8117540281008563880010) (lf 16980598971) (lf 16980598971)) (lf 119857706909780)) (node (node (lf 58827026571307) (lf 1004411578487455764) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101272279) (lf 8117477196528920117260) (lf 15101272279) (lf 15101272279)) (lf 141304157634784) (lf 3490037804))) (node (node (node (lf 4630814725) (lf 138546787123252) (lf 4630814725) (lf 4630814725)) (node (lf 67623924949035) (lf 882810542271004722) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 8117540260117842952228) (lf 1925315) (lf 1925315)) (lf 3309923)) (node (node (lf 7748434236364146507923) (lf 117655261069376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6778691653) (lf 1004423676470984774) (lf 6778691653) (lf 6778691653)) (node (lf 8657969257) (lf 1098981675519934520) (lf 8657969257) (lf 8657969257)) (lf 102265520603188)) (node (node (lf 270363) (lf 129755190755336) (lf 270363) (lf 270363)) (node (lf 1071978770998050958) (lf 972892974139195400) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141304224719085) (lf 138549404860528)) (node (node (lf 33538124849165) (lf 860285396368900132) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191345281055680184474) (lf 1098971777499217940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326229) (lf 100061195714604))) (node (node (node (lf 13356032135) (lf 123151745450036) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026805) (lf 860290895269298232) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 8707773021182350671910) (lf 16443547813) (lf 16443547813)) (lf 3416479)) (node (node (lf 1761431) (lf 136352864600148) (lf 1761431) (lf 1761431)) (node (lf 118211393151111) (lf 972892981051457618) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355885498596) (lf 8707809062073997606972) (lf 136355885498596) (lf 136355885498596)) (lf 109964250529850)) (node (node (lf 999903581216882830) (lf 860290892316508172) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1089988771729391762) (lf 8117306059743079727116) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1056891) (lf 85767544537116)) (node (node (lf 92487031319406406334308386) (lf 990896932388569124) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332555767837) (lf 1098993767732101140) (lf 53332555767837) (lf 53332555767837)) (lf 3457325) (lf 13422460972))) (node (node (node (lf 11476787339) (lf 1008906378532094006) (lf 11476787339) (lf 11476787339)) (node (lf 33538661785629) (lf 891817742196850748) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 8707709972986590625834) (lf 7315742795) (lf 7315742795)) (lf 963877533110681628)) (node (node (lf 6107144219) (lf 1008926169741606996) (lf 6107144219) (lf 6107144219)) (node (lf 7181393995) (lf 129755190755432) (lf 7181393995) (lf 7181393995)) (node (lf 13872528070710259417144) (lf 8117513256112264724548) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13423108180)) (node (node (lf 10773348923200854310916) (lf 1062954524816015372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 103367511432038939215151126) (lf 1098979473543856140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1958079) (lf 1134992876326354972)) (node (node (lf 33538930286613) (lf 891817740720455718) (lf 33538930286613) (lf 33538930286613)) (node (lf 794719) (lf 8117333094534983532580) (lf 794719) (lf 794719)) (lf 3277117) (lf 1117010363385823276))))) (node (node (node (node (node (lf 155659) (lf 138546787516460) (lf 155659) (lf 155659)) (node (lf 1499191) (lf 1004421475300212774) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 7969795170742057713700) (lf 1827035) (lf 1827035)) (lf 3473729)) (node (node (lf 3020136461) (lf 927841584434233398) (lf 3020136461) (lf 3020136461)) (node (lf 139100906021021) (lf 1004418178241675324) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726091) (lf 1098999266766716970) (lf 15906726091) (lf 15906726091)) (lf 1134996726765027356)) (node (node (lf 12550643867) (lf 9298276025712291807322) (lf 12550643867) (lf 12550643867)) (node (lf 1053955576127045770) (lf 134156258107500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905641107641) (lf 8707836088069808390212) (lf 136905641107641) (lf 136905641107641)) (lf 123158725681248)) (node (node (lf 30239724199943) (lf 1004392886789505044) (lf 30239724199943) (lf 30239724199943)) (node (lf 9076798002144061571270) (lf 846753702739410956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067553) (lf 109961632677916))) (node (node (node (lf 7158066364012550996100) (lf 102258876825652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524279136309) (lf 945860936517435434) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 8707745998485074772004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135)) (node (node (lf 5570207763) (lf 13422690368) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705568800) (lf 107764958167108) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16913375466) (lf 1098993769745367090) (lf 16913375466) (lf 16913375466)) (lf 123156241842220)) (node (node (lf 86322065875085) (lf 122608700391432) (lf 86322065875085) (lf 86322065875085)) (node (lf 893021) (lf 846774590507466760) (lf 893021) (lf 893021)) (node (lf 14020102025499227553884) (lf 1098999269451071570) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1008923977362178134)) (node (node (lf 102266058326154) (lf 990896931314827284) (lf 102266058326154) (lf 102266058326154)) (node (lf 16711950553) (lf 8707854071681992327180) (lf 16711950553) (lf 16711950553)) (lf 3285391) (lf 4295393324))) (node (node (node (lf 13221666949) (lf 13422690356) (lf 13221666949) (lf 13221666949)) (node (lf 103916399648923) (lf 945860937054306354) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 1098999266364063780) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 10182981059645083369476) (lf 1117015860944044096) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 109964384813188) (lf 134155385487430) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443662547) (lf 1098993770148020280) (lf 16443662547) (lf 16443662547)) (lf 123156241842228)) (node (node (lf 778263) (lf 1004384090159480844) (lf 778263) (lf 778263)) (node (lf 925793) (lf 134155183292424) (lf 925793) (lf 925793)) (lf 141304224522429) (lf 85766202294300)) (node (node (lf 25841409253391) (lf 1004406082002976804) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555817045) (lf 7969840197942238478356) (lf 53332555817045) (lf 53332555817045)) (lf 3178789) (lf 981886979388424236))) (node (node (node (lf 17716813830) (lf 119854284357684) (lf 17716813830) (lf 17716813830)) (node (lf 33539064504349) (lf 1004411580903374904) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 1099008062591434790) (lf 6912794663) (lf 6912794663)) (lf 3506559)) (node (node (lf 14429905047) (lf 123158725001312) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 134154513014866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147495) (lf 990895279094595644) (lf 8121147495) (lf 8121147495)) (lf 102265521045562)) (node (node (lf 303139) (lf 1004411577950584844) (lf 303139) (lf 303139)) (node (lf 48933972369429) (lf 6936741460621285212172) (lf 48933972369429) (lf 48933972369429)) (lf 2105583) (lf 900819991501651996)) (node (node (lf 1089973376620322978) (lf 134153237725220) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369885) (lf 1098999265290321940) (lf 8389369885) (lf 8389369885)) (lf 3424565) (lf 136352864600108)))) (node (node (node (node (lf 1204357) (lf 123151745187886) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123407855654) (lf 1062954526560845862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321753) (lf 8707691955289546227748) (lf 6510321753) (lf 6510321753)) (lf 3178821)) (node (node (lf 1171471) (lf 9298140897932261146678) (lf 1171471) (lf 1171471)) (node (lf 138551150198940) (lf 1004423675799896124) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 6936804531906789441586) (lf 16846250187) (lf 16846250187)) (lf 4496719916)) (node (node (lf 12550627467) (lf 122605478772744) (lf 12550627467) (lf 12550627467)) (node (lf 761931) (lf 1062926485121237000) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 1062957271447568452) (lf 2056315) (lf 2056315)) (lf 138551888470140)) (node (node (lf 1368229) (lf 860285395295158292) (lf 1368229) (lf 1368229)) (node (lf 9076798001593970114710) (lf 7969876222341210996748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034753) (lf 981870486714220572))) (node (node (node (lf 2483101701) (lf 1116994970222805044) (lf 2483101701) (lf 2483101701)) (node (lf 1405189058262908980) (lf 105014769811498) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1876163) (lf 1098987171735978020) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 12013707411) (lf 1008919572671742016) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 134153573490756) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 1098999267303587890) (lf 7584211023) (lf 7584211023)) (lf 10939170862)) (node (node (lf 121506572181645) (lf 122609103093768) (lf 121506572181645) (lf 121506572181645)) (node (lf 6241689613) (lf 972880879511109640) (lf 6241689613) (lf 6241689613)) (node (lf 14020088513050138345532) (lf 1099008065946878040) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 119859854573658)) (node (node (lf 1053944578863022218) (lf 1062954525352886292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398278219) (lf 7231862348601457147924) (lf 51133398278219) (lf 51133398278219)) (lf 3211529) (lf 123151745187884))) (node (node (node (lf 2617319431) (lf 963883575726948404) (lf 2617319431) (lf 2617319431)) (node (lf 138001260044443) (lf 990896933328093234) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 6936741474914936373286) (lf 7315693637) (lf 7315693637)) (lf 3449251)) (node (node (lf 85771907383428) (lf 1008919579651211342) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630279) (lf 1004423676739420234) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 7453367414664683094076) (lf 16846315699) (lf 16846315699)) (lf 837769590745808950)) (node (node (lf 1564827) (lf 1004393985764278284) (lf 1564827) (lf 1564827)) (node (lf 63228026200147) (lf 666609717644263436) (lf 63228026200147) (lf 63228026200147)) (lf 139104127525053) (lf 1008892084880769052)) (node (node (lf 1466419) (lf 1004411579561197604) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 1098981673104015380) (lf 6241869909) (lf 6241869909)) (lf 3326245) (lf 5637668908))) (node (node (node (lf 5033271307) (lf 136347495825460) (lf 5033271307) (lf 5033271307)) (node (lf 68723570860061) (lf 1004423675531460664) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 8707691958588081111082) (lf 16577781927) (lf 16577781927)) (lf 102265520676922)) (node (node (lf 14564139157) (lf 138551887888496) (lf 14564139157) (lf 14564139157)) (node (lf 13490503876) (lf 1062968272133914712) (lf 13490503876) (lf 13490503876)) (node (lf 16712130743) (lf 134153035907132) (lf 16712130743) (lf 16712130743)) (lf 10939433024)) (node (node (lf 1351843) (lf 1004418175020449804) (lf 1351843) (lf 1351843)) (node (lf 51133264076869) (lf 8117333081340843999244) (lf 51133264076869) (lf 51133264076869)) (lf 2056431) (lf 837755300114546716)) (node (node (lf 33538930286643) (lf 1004400584578973734) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103322218653) (lf 6936723459416915230756) (lf 139103322218653) (lf 139103322218653)) (lf 3506487) (lf 113257214492716)))) (node (node (node (node (lf 1204359) (lf 102260219002926) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 860285396771553322) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709958095064) (lf 846766896878944292) (lf 123709958095064) (lf 123709958095064)) (lf 3342661)) (node (node (lf 1171595) (lf 981886979388473402) (lf 1171595) (lf 1171595)) (node (lf 516151) (lf 134155385405500) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 846774593460338738) (lf 1941613) (lf 1941613)) (lf 102265520603180)) (node (node (lf 15944730714125) (lf 122606686879752) (lf 15944730714125) (lf 15944730714125)) (node (lf 7315480645) (lf 765702099425329160) (lf 7315480645) (lf 7315480645)) (node (lf 8255266875) (lf 1099008064738918470) (lf 8255266875) (lf 8255266875)) (lf 113262784806990)) (node (node (lf 12349391012) (lf 882810540257738772) (lf 12349391012) (lf 12349391012)) (node (lf 66526963769431) (lf 8707754992490189996044) (lf 66526963769431) (lf 66526963769431)) (lf 17249050873) (lf 981870488190664732))) (node (node (node (lf 4630618117) (lf 123151745286196) (lf 4630618117) (lf 4630618117)) (node (lf 2039993) (lf 1004403883919212594) (lf 2039993) (lf 2039993)) (node (lf 1892547) (lf 7969939285930133831716) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 12013756563) (lf 7516880960) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 972886383981690950) (lf 1663171) (lf 1663171)) (node (lf 131407344877774) (lf 7453331383668640809016) (lf 131407344877774) (lf 131407344877774)) (lf 123156241842222)) (node (node (lf 990878240020267148) (lf 120959097602056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 131405532717255) (lf 134153572483080) (lf 131405532717255) (lf 131405532717255)) (lf 139105067180253) (lf 1117015865977405536)) (node (node (lf 33538124898317) (lf 860278799299035172) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510733439131) (lf 1098968478964285460) (lf 121510733439131) (lf 121510733439131)) (lf 3195157) (lf 837769590141796396))) (node (node (node (lf 13355835527) (lf 1117005965339246644) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150619963546) (lf 1062972119552196658) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 8707745999584586399782) (lf 15906676933) (lf 15906676933)) (lf 3219847)) (node (node (lf 1237139) (lf 119860189937748) (lf 1237139) (lf 1237139)) (node (lf 118211393167559) (lf 1062972121162809418) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135043461982863588) (lf 8117477222917199183932) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135014320695902262)) (node (node (lf 1826967) (lf 1004400582834143244) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222074355730) (lf 7231862344203410636812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 9445872513899808129212) (lf 837755296490618908)) (node (node (lf 32439284424723) (lf 1004418176631062564) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605853) (lf 1098987170662236180) (lf 68725718605853) (lf 68725718605853)) (lf 3162411) (lf 136347495432236))) (node (node (node (lf 10403029131) (lf 9297996782744185028662) (lf 10403029131) (lf 10403029131)) (node (lf 35738221912093) (lf 134155385372728) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361843598311524) (lf 7969840210036866383914) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 837759151358033948)) (node (node (lf 14497022100) (lf 1117005965339525198) (lf 14497022100) (lf 14497022100)) (node (lf 1663051) (lf 1062972122370768988) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 7969903274725300846660) (lf 2039929) (lf 2039929)) (lf 138549404860480)) (node (node (lf 1351717) (lf 1004423672578670604) (lf 1351717) (lf 1351717)) (node (lf 12544200349672429617172) (lf 1098976175008923660) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2023647) (lf 85767544635420)) (node (node (lf 33538661834773) (lf 1004406082137194534) (lf 33538661834773) (lf 33538661834773)) (node (lf 1135030266232520860) (lf 7231889378995314442276) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391803) (lf 136347495596076)))) (node (node (node (node (lf 1335435) (lf 100061195714612) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651826838) (lf 882810541734133802) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 7748515306650433257508) (lf 942183) (lf 942183)) (lf 3162451)) (node (node (lf 1171597) (lf 109963645943866) (lf 1171597) (lf 1171597)) (node (lf 11806208975238779568160) (lf 1004413780731969604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389500973) (lf 8707746006181656166450) (lf 8389500973) (lf 8389500973)) (lf 13423370284)) (node (node (lf 51131384569877) (lf 122607894986760) (lf 51131384569877) (lf 51131384569877)) (node (lf 7315480589) (lf 134151424737288) (lf 7315480589) (lf 7315480589)) (node (lf 16846250171) (lf 1098997069890912330) (lf 16846250171) (lf 16846250171)) (lf 123156241842260)) (node (node (lf 58827831877675) (lf 909832138022010900) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564384969) (lf 8707773006888699510796) (lf 14564384969) (lf 14564384969)) (lf 3162371) (lf 100059182383148))) (node (node (node (lf 10000375941) (lf 113263120072756) (lf 10000375941) (lf 10000375941)) (node (lf 94905178124558541550665770) (lf 1004410480989077554) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 972867686445547556) (lf 1925283) (lf 1925283)) (lf 3342691)) (node (node (lf 1220629) (lf 1008926169741606976) (lf 1220629) (lf 1220629)) (node (lf 5704818693) (lf 108864469794886) (lf 5704818693) (lf 5704818693)) (node (lf 1990771) (lf 7969876246530466807864) (lf 1990771) (lf 1990771)) (lf 13423370292)) (node (node (lf 270359) (lf 129757338238984) (lf 270359) (lf 270359)) (node (lf 1071978770998018190) (lf 134154512121864) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 141304224719069) (lf 138551552344176)) (node (node (lf 59927477723173) (lf 1004400584444756004) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956933029675162) (lf 7969795161945964691476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773) (lf 1008906378532012076))) (node (node (node (lf 891803995751956615) (lf 7516880948) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 35738222026797) (lf 1004406083345154104) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369543845) (lf 1098993768940060710) (lf 15369543845) (lf 15369543845)) (lf 3441021)) (node (node (lf 12282159251) (lf 1008923977697722454) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489772093634) (lf 1004421478253002834) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554908754148) (lf 1098993770416455740) (lf 138554908754148) (lf 138554908754148)) (lf 927843788759089210)) (node (node (lf 4362346525) (lf 1004406080392364044) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970752647314) (lf 738667311682322444) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1007735) (lf 1008892084880834588)) (node (node (lf 92487031301390908245950482) (lf 1004423674189283364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321693) (lf 8117540251321749930004) (lf 6510321693) (lf 6510321693)) (lf 3359023) (lf 117661166649388))) (node (node (node (lf 11476885643) (lf 100063074844726) (lf 11476885643) (lf 11476885643)) (node (lf 68723570810925) (lf 1004411581171810364) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 1098981674580410410) (lf 7315742763) (lf 7315742763)) (lf 1008895937198424092)) (node (node (lf 3959644179) (lf 119854284357716) (lf 3959644179) (lf 3959644179)) (node (lf 58829174300683) (lf 129757338239080) (lf 58829174300683) (lf 58829174300683)) (node (lf 13872528070710259286072) (lf 8707809066472044118084) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 13423370324)) (node (node (lf 10773348927598900822020) (lf 1062972117002059788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119311441748167) (lf 7231970430594467725324) (lf 119311441748167) (lf 119311441748167)) (lf 9445859000902036996286) (lf 927851484870721564)) (node (node (lf 31339638464533) (lf 1004411579695415334) (lf 31339638464533) (lf 31339638464533)) (node (lf 778331) (lf 765702103586127908) (lf 778331) (lf 778331)) (lf 3350935) (lf 1117012562409111596))))))
set_option maxRecDepth 524288 in
private def p18680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb52109c2970425062e0b4818a839b0a640e6420f852e083a11fc295047d05fe0b3817e8303059c0c041e182da07820eec16d03b918361498d3485470a4c15142a185260a8214fc293053d0d4e158835285a30ab416842d3855a0b4a1abc2b106ad0ece1ff83b28c17183430545fb8c1a17ea2f8c60d0be1052631b81488c4718dc31145c18c6e17022ffc6370c5900262ff80088b9f17fc2e745b58bfe16d22d4c62f0b51177632485dc8bcf193c2f346478cba196a315c65d0c5517de32e85f68bb719742ed463b8cc618ea314c6630c5117d633185f48bd3198c2f445fd8c8e17f22f9c6470be518e632a86388b3f19542cf461f8caa187a2b0c6690ac118fe33285608c7b199c2b0463b8cc21582213c63b084d18e631c84268b8b18fc21345ab8c7a109a0a4c5c5029100262d580088b5316a400445a38b4600222cfc59f001136ee023861884830a541204243852a090a1bec40106f90d56158835488230ff42084dab82e636aa166c2b3059936960b18da497630a6c5d84d3d880e34f2589c2b31625365e1598d969b0b10246c24bb585362ed26cac2b91b2936062408d809acf0adc6b34d69856e35a26b5c4d11ad5357615b8d5c9a9711446a54d4382ea350a6afc2b71abd36e60218d4485930acc16447c987da1f220d3c173034d06ae0b981aa835305cc0d44db7856e2c4a1ddc40707750b1615982c486170adc1854305856e0c12181c2b7060513860ba84e08677102c19d433988160ce219fc40b067d086e14e821a843f0a7410f4221853a088212cc29b04b1094e14d825284a30a6c128418d82e206320f2c17503c907a60ba81e886c30ae41b0435b85720d6a172c2b505c90e3e204838e871b10241c6438b88120e2a10cc29d0431087614e821c83db05d40f641e782ea079a0f5c17503d506be0b981ae85cf0ad417342e3856a0b8a16fc2b505bd0b8615a82e0860f0adc1834309856e0c221afc2b906bd0e1e2048386871310241c443c3880e0f0a1dfc407077d0ef620383bc8783101c1e04417880a105a20ac4050829106620284189b530ad46d44da7846a369a1acc2b906b106b60b981ac9ab305d46ac4d47853a351a6dac0470c4136ce01d82c09b63029c62f4daf8bde189e31b86268bdb193c2f64dad814a317a6d5c07d035511be237850a859b115c1664da980ba11c417342c185560b026d3c29d09de036c10e4da587fa1654208435d85720d726cec2771ae70f7460f412382be098407d81228c63163420083b1069618a431586630cba18c43128d73027e0df260fc1631b390ec6080851906960ec25d8c51d04a52ebe5d88c1f175e0dac6114da38206009a326c64f0c9936865ea8d0906ce34026bbcbe71a1a0db46934c5f855600ec0638d7705810d76268835c98b32ee462f836d18b1367e4da8ae906da2ac266fcbcf19be0db466a435d81760d72482c3d307ba24126cec3fd0b2a104431a82a484ab0a6c12a4d9b829603c26ccc15701e1365e02482cc9b2b02c41af4359880e10241ac446b88de11ac2bf41df82da077a61cc2b901620d725dac51d04a92ec661c8bb106d22ed261cc37506da30e26c9c2b906b93646231805108ee363e03286438c8616ce31785b29b1b2e6419a8ba084af0a6c12b4d8b8536147412b41ad8926020c0d6418382de11740c14d89889611da6c3c44b058133e61948325062633e26c2c0dd0715360e0a580f29b0305ac03981a49afb05bc6be46158c5e18526bfcd3f018d16ee31785ba9afb01040c14d7b88aa152c26c4d798a9a136a6bbc6170b7b17fc2de4d758182048a6b9c399082135c62c482a29adf0ad4205840905cd178e32a85e29adb026c0504d6b81760d82108c2970421018603081e38b5e184206fc02701be078c10e4d6980f60c126b3c109020a0c12070c40901c2009c081815c8bbf198c2ef4d6582b202826b1c6330b7f19742df4d6181ba03d26afc07b060d357603d83088c6b182431b86349ab700fc05580268593011c1644d5989a202ec0f44d57889a05fa6aacc911aa7018c32bc5c90b5f195c2d74d51815e353e01f812d019d353602880649a97059c01a81c10301352625d84749a8f13cc073821c82fb00dc0b581b308a605f26a2c441085a0b326a1c4cf0a4207aa2e1c161029210442e186630c6135060648d3f8b9616e632385b89a7b146c1df441b880a106a69cc2b70926020c183455b80f206aa055c0ad01560572163c2b3058d15662ac85630ab522660ba8d38867b102c19e46418fa2057230cc2b3059916862d086188c430acc44c45d78caa175a2d3c5a70c4116962d286408c37169430d42cb85660b2a2e9c6570ba5226622d82cc912f02bc06745d18caa1742255c16f0305129e232847681cb02c406740e181c2039401340e3895610ac25340df81c6037c01347d181b2035c01347c98a3604241df42a585260a92270c0af03d1136e270842d09b51f1e3e8827104ba1f1c3e483c70f891f4669e889704ca1f441e387d2912f22641e388969a7b1f3c69dc265112934e605784c903d134de1988cce9923059c0be4b4d969a324460d81f119352d365a681ef03f63022648ccbd169b30440fa8c90919f0d1c1a188ce80ab015402c815c9627010c1664b09807e033a019c033161200ac0178b4c961300cc5898035161100ce016803300722c2a69ac1630545) (ReplayFast.packedGroup 6 0x28bc0da8e27157e014401e8d5482fb05f45608925127a0c5c4968e41035211fc48c41a9862e24b40d484bf09820a74498832d066224dc723890a835300f4155849502da0a6c2e285cf192206d40d481ad123112567138463125106a62b9829b0afa0a740d48433092a063400a81a683530a6c0da81a912312b06488817d9c4e05f454c8323158105f60be89c90646278a723c3b500f60d7c184801708660632721c0311c8505f6028802f02fa2aac6a9829b0c5a32440fc81f5132e29e414481c1025a2582722c02f1c7f0144030417d805e0a6c71f817d0662390c3168c9103f207d40da898d143626244a84e4380a2354a0bec02f00a228c46a9829b0c5a05f40fc81f512fa26bc4c48a909c7f38fc7208ad50632282c4be4e41853606b271fc331062e38fc03c808312d138fe14d81a69c6b11e4713829b053a38d42148447085610b422f845b08ae06340268015002e06bc0f68941158a2c0452c89e7160a28cc156846302da00bc23f81b51922171c2d0863905aa13041bc8d9315cd38f623f86389c77002c1654e39801e186271bc59f0b8e05fa71ac47902aa18640238e33832603c26edc44d1bb618b2718c403012a0522717c1a7142d38b60d48a169c5702940fc8d3e9c5316a42e64e27853a3896238805d0319388e01c81ff1a7d38862438d5c9c3f0ed46ae4e1d897e0d5270dc133051d3846099829b1c1315341474e0588b62c4a6e2c039018d284e14d829d017613440f64a0f82aa03c2505c29b1c2926de14d8dc4931304b41444479931211e44db8155032a03c24fac4c903cd27c622c8d7c93db0a6c1444989942611e44db8915808a060a23cce0913da11e40f889f1046e262470489ed08f2284c0fa89f5122a00bc50585cd192211444fc8a0e931338244f68479142607d44fa81f913120a6c144828b025a152c7024a0b8b662454502c02f00d127e62a584da88f3282c23c89f9007a18b42e685b3140936be0978b08940b01a448a49fd8a92136a109cdaf04252536263854909bd11e648a894d141e3844505844d0ad600bc31685cd0b9216cc2d2847900ca01444fe82e9140a106c25d886b0732217a23cc4bb08f12536166804700860a6c0a78e1b129a27d42a78137051125364c4894d029e096c08d81bd026a1d0a70dc989129a0a6c0a78e1713ea04d408d8e198eb21d5c13187649c2f0a6c1454e1580f2069a69fc0c71a7e18b2708cdbf1c21384e231805105a938465078a0b0976211a707cd3f02fd38362318d8886ff0dfc61c4e0b898202a41a94e0985360a740f384c91425381e6bf817e9c0b283c0e0894c9c07152c1454e01898e36526ffc50701e5377e2678dde8a5b144c2964dfd807205ea6fdc0dd01e537e6032865702fd18ce0888521077d161e2c386329bef025c04c80269beb03ec28982409be7115c251421389da03541094dd58506066c6ea4d5b88a60b02476c07902e6356a469c8ed068a234a6f8c3450f0d199e0b080fd079a104633384109bdf039c1c740b989d213fa05ac0b9016a05726f6c29b020e05726f1c10704ad24261d282ca8bb706ac25a85da91ef24241a088f68c83035432046078486181c152466982c6066c12f8519020219a46e9c2430c0f17dc30145dd80f2176624481aa838b12c412f819b038a17642ee85df0c0e072c0a08d349a870a1c6f1487182c619a2437c107176921b626484dc90d303bc0cb485781fa0f4c6ba483b81aa13b40a485ef0421043641d810d03c92126027818a907735640f384cf077d08762b68d43043920be05781e48c671044319852a8f670ae415b83bc8ec713246bd464189da08420ccc19910de0d1c4368d8710e219043d98279107519060cc886f068e21b46c388710932136c32080e319e10f9e02182cc833319043b1883b0332374c43684190b3221bc438827b07ce12640718ce88d9709dc6f441999092066443745db89260cf20ccc7631076057c4388dbd0c06176c2c4827b078a19041a1849910ae1b2c28785130a2220bc434811104ae06646b68085038a1eca6e3c1ab034e124c6e34deb8b3210626f4c2a5024b04946f3c5c10c11373e6e782c0820b03741c740e181160382081c103020a009a6f2c4c71871378e0838d8a9bc3116c26e4ddf899615fa259c4b30395377602284aa9bb711dc6ecc5a50b91147e28f82569baf146c1f485569b7b09ec6de4dd581f6144c1214dc5891206a2365c2a50a5a191c30146c9819a3712320cdd50d961b244378dd7080a0d0c42b809b1ada184c0948089011615ac3204d61873a35826c3c5991b0d375e437834710d9375614888499ba621b42cc86611091374e1a3886e9ba3010c1634dcf8b9e185a6e6c51905f20eca6e5c5210785372600781e89b8f04441e04dc58196009a6e1c15301e5370606d821e9b7f115c1624dbd8b120a926c3c3ef083135c623882e49ac705340504d5782be34d62c982a48cd3165415246679ac60492332c0bf01e5198e03d808c8cc30e9420d4613826610622d3c5a70c2519760a980f48c67191c319465b8b5216aa32ac1490c79193e05d84d103d519260058017019d037e14e80de8b870ff42e1463189d218c231bc02f1aa90ec61ff83b08c5f00c46c34293852635c2316c1671aad156e0b9855a83b705b40ed417b82ce05ea153c293054d072e14c81ca834b05ac0d242d5855a)) (q (ReplayFast.packedGroup 6 0x6fc4a8860b936e25f2239c0e502ee11cc30581b11031182e0bb8a3d03ea0a6c505860b143d20665058a1e8ca7115424384a888e70a6c2398653131e07d4415823b1129194e14d8201105620cc12f87aa88e7194c4c78a5906da291c2638375149e0804229803d02fe17242d284730a920c8c52a447382fa136c26f84f708aa294c52a8465097611ca329c17d05360a740fa8653112a0db41ba8373129a082440c494d929a26ec18b89849383098c3d3494d933628cc5138a2b08aa25324c2cb0514e22b945778a31098e141c4c28a12937726ec7208a1315b22b2c534842b087626f628384dc937728cc5138a19145628a451184c71c3e141c4c2c42b09b92256505898c8ca707d414d81b10c1708ec3d24119846e030c0cc811910ed0676305865281cb05dc4de89c9129203944e0819d112a26144dd836d06ea0dcc4ea89e713ba2764263850709ba10ac22a8e1f13c60c5c4e849bb938a07dc05289c91252317a44ac17713922524072819d138a27044de829d137603bc4ec8a41112a074412e887a912b272407789d91482271414d889504e21f12520c03f06ca0dbc52049bb853606744e28177137a27244a480e51382282c4dd823b105229f607782f490ef163c27f86530c160a9a0cec9c912920a6c1458289026606744f1854b13cd21ce1d7885a833b15cc2b584970aa20a6c145854d0a96277419689e281cb25240ce887301ca0a6c43b898506ea2a6243bc29b025a0a3a439c0e5137a05f4104829b053a271450589bb047621cc43b82790f6d03964de80e5138a07bc0be820905360a7440cc8191036097c3d140e594fa275414d80e513ba04cc14440e586ea261401f80e494fb0da44f3854d13b91d5614d829d1032206c130875481cb04b40724a4193aa277409780e4833b26f40be82091292067422789e313ce266c4dd829b14fa08ec5204a7d85360a7443a419d937a25240ce898514fa0a6c0f78989138929f60be8209053a207a0cec9bd014a07cc62f417782ee067453e4a999c36277253ec29b053a079c26489e6833b0a6c14e81e503ce003c21684aa82ef05dc494819d13ea2c0253ac2c10b4f169c1a94a65801e28be00e808c93eb0a6c14e89f4944306240d1863894270a6c0d649e1853a0a6c417419d85360a74417819c902f013c032419d85360a740ce89f5136511fe0be8185032d067e01e8dcf0c5906764e6803d055605f42328a1302d20a6c14e81e503ce028c00e84bf087613240d7898114662b9c1b6847f19220b043078639033a067c40b447f855605f40b485c70c3e18e41aa847f09020eb45828e2115b127360e7891893370a6c24481ac92830704648493d88c63522321c64308e924ee4b081b3143d00de17982ca805700dc018802b12c100de4928037121524c64a88e4112d124b6231847488f310ec0d7406f80da01bc50f8e41153901860188061058105f623c818f1c6a05f4494c929089a112c4e44929954e114c4f0417d9c6a05f423c49118866128224ac45509ae10ec250438d885210cc25241a988aa152426b417d82fa24f4713856b0af206a44e489e1139a279c24a84f7071a14341d48841057e3644488438d892a27240aa838d1bfd125649e84551c4e272449889bd05360a7424a8985071a270426e84db086a10ec2a5818d138a005470b81af137512560528c5f06da137426389d4835305f449e8e2703522b1457e803d15a225020d4c17d127a389c54c892d007205f449e8e27055606a424a8abf125205fc2e686150c5e26dc1b9837514422adc55d899b14c924a67138928892b28bc24a893a945f014449b499b8a0e27f249bc0391bf124b60be893d1aaa379449b81a9127a389c14d899b136e2884532822301de29d451782f1125929967138a651c2e2b0453e4e1785360a7411d8827103220a411482f1075206626f2ce27127624a424a8d54925b08ec4144495892a00f4155845502ce15cc0a7829d02fe171c2e485a10b4a383427b84db09ba152421a84bf0876131c0c68639077e013400a82d306120bec4964d559c4e2a6654c8afd924a2be60178ad180a237e249ec931127a272451e81f503e22abc53c8a610a9629d254ac06d1c5124f649e89e7127a24c44de8a9513820e344c281f7138a2b062a58e16871b389c4e6891100a200c44f0846302aa15e4077838d13b229d42a489dd06de0b0430785a105aa0dec6f289d4952b0a6c0f789e71483380c4e2493d835207d40fc81f1127a11545178e17148129d611b84da948300f47138a7d14ba264c0778a8912423914160836509be131c5424a2f807a389c2a5854914fa29744c98a8d01de2a241b782c11c8a248249ec03d1c4e0a6c5628a95136629d44a0805100c20b0449e80ef051a2bcc2a7836f15f124f6098812d15f20cbc4c041a99262389c52c81a914a628bc01e893d192128be14d89b7142e06c47018a38927b11542e685c90c2a16941608e0d09ee137426d84c70a92291c1b48a4e9237373c0bf417d82fa246a49bc0311c8605fa48dce27053606a448c8931137a295401e89370866246c64881b51c59246e721891a926f00f414d829d031a005448d8e43192206d4717493185360a740f381e5086a005c0c6491985360a7455789f5147906a614d829d148227d4562417d82fa2a9c4f08afd127606a418b8ad0835b01e40d741a99c82) (ReplayFast.packedGroup 6 0x1ef416086170b7a260c22a84db09ba152426384c912ee25bc4ab811f014e07dc06444fb92f6260c22a84fb007a37744a544fb8be625bc22584fb0b6a185c32282c1094e0da427b89fd12ed17ce20484070be51ef61b6898312de1dfe26383588eab04d41f945f381620d6a2d1c2b91ad5139e273896689f71024205890d1a9a01944b3804f09cf36a44a7445988b23772223c487088e13944bb4487880e102c243830289cb1014203854f07e1129e2258409081638344b38da9094e253a223c315065e25aa20ac59907de10521e0c5210222095a1d6c05d1ae10d5e6f8877e85ef08c410f42c3816a364a152c5f7048108be0d98b24822f06f408b422d8b7603120efc51b077506862268c90822f080408d8d410301030e224893d1bb23242014c0430092011c22d84570586077c0148b4b06562c42014c00b001a00a42d1836b06ce030c0d08bad088e2d8c2158117192217242d284290782045c64885c70b9a16cc6a68b9905ca0de430f80a706ae0eb418483111741045e05381b5037e2dd45c581af0472091408b8b76834306841958c4c834300a42d1842b088e0cac0d08c91040f17342d980688343029c014800d037a06cc6788c8d035e08e41228cb3022f13040fc81a103c1030e053842d0856111c21482b11a66312c5d58b4903820bdc6a585c702ce029c01482b101863194027859f00da322c00681aa8187002c6a585cb0be617342dd85c70c3e059c0538029056206341038193199608b4061822f02be163c08d8117054a1814304864d0bfe13ec2af84e909ca139c1ab863908fa0eca305c0ed02b917161f8810907f50dfe08483c283bf0dfc0ef85a396a20cac5f6441f88c60144169435388ca21220efc42d088e00a4007835316c62c440ef8e2b16ed077e0538b631c462df45d681df1c0d0f0620f8d4883bf08040f481eb1716081c10a824516ca2dd4232804f036a062c0ef8c9086a7029c2168447085200a400782b1065631345a581671c4633341a98cb3078208040f481eb19e2081c10a824518ce3234232804f00da062c23fc5d30b450f067038c4c86a7029c014800b098207e40bf85c70b9a187c2d9835306f20b946a68d1686ff10b422382b10782029c6998c4b17562d240e0837f05ef059c014800f03f208040ff82f7196233bc665821503d63194122804f19162a54648437f814e00a41bf43c197d20cac5a7437f9afe352a17bc1f903d232c2147c0dd071107762798dee83b702a40fa81e108fe06020ecc03f145e033a003c955000e07d44ae81d912ea07d44ae8ac1065a25f20d0c47f02fd001e003895d03b225d4229803d02fa076c49881dd12da131c0d0836f12e203bc1bf895912ca0824233805302fe062c0efc5d30b91068614d829d103e20ac0eb81a083bb0da405481a083b725d42b9814f05ee0f04700896d06d221ca0ecc29b02623822003c453007a20640c085c70bae178c0ec80071262076c077897106de0d944ba896d098e171418b897c83b7206401e84530302171c2eb85e303b2001c4a88e41126217440be85730ad6053c2bc89590412076c0ef841f097e13040c5896d00a636544b283c106fe0c5c4be850d0351076e0be8003031611944bc400782fa08ec6c08969000e08244ac80ef12e20dbc1b2897512da131c1da8d94800f07740ed8425000e06920ecc03d08a620640c085c7055607644a88931062e182a0c4c453007a05fa08cc11903120a3c4cb447f8bc6171a147c177147a029407281f900720a6c1448115018624a47074189823203940bb8189128a05dc4aa81f9051e1d520d0c17d05360a7440f882b03422032147c0a503f2114c01e837506e625d44b88981051e25641aac5071af10a3e0be820902fe171c2e885e303be107c0c5804f1215062614d8189051e263c1ba8a4f06aa2962147c189051e11fc4d38e11136511fe1b4836f1366268c4d284c708fe141c6bd832d135d0a3e229803d03f202940bf85cd0b7627b408a80c2833f057c6f44189941606244c68a0b130a285a0c4c19f031229620cfc189033e0a3c3aac453007a25320cfc28f033e26aa0d0c1a10f79067e229819e851f07e44d9418983120a3c7088315134d0a3e039817d062e0a3c0fc80a50eaa20343dec453007a0aac0b481871c6d1d5614d829d10ea20540cd87bc851f0a6c7018a5483130624522899f03f20294147832315a90a3e229803d0536152c147418983121d544d78a55130b114c01e81f9129b05fc490c0a51afd0a3e14781151013383c06447558a96194a0c4c1b50eaa263c40485c70c3e0cb44d381330a9a0fe41d683b5134602a40c4480988a600f46484755836a114c01e82ab1c221d540fc818103b2171a3aac32d149d0d560998e08831313041aa411981ca05dc08c8a7912ba06241918a908b8b1524239c45509bd07660be816905360a7440f882b101a07645104189932600f42298a39014a07e40bf85c70b9a1854490899b14360aac0be8169009e167c0398a81090e0b041b68375150a387c546411981ca05dc0a7847312c225544a28135007a114c0fa88190302171c2e685cf0b760294155817d0eaa08241068959129a046411d818912a1046614d882710560dcc08c418982fa05a414d81d904c220240c481870b8a167c23d806b80d606ba4a6c0a50185225614d87a50f4e09843a148198362))) (q (q (ReplayFast.packedGroup 6 0x286c6d4821f113227ba103c00308c6119423082df040e246c4be845b143607fc6cb85249437000c23184651326203448384e70a4a07c40fd8a431aa229fa103ca1708c20b7c001846308ca25f4283845b09ba132452181f914421492001c46308ca118400189811436263416f89ff0326081a16fc40908160ba416f4a21832227fa50dc46308ca286c510836d018f031c4be4a219436118c232841d0812102c5108da91b5a27bc40c8db113cd288650d803b083a081c23184650582185c2e789ff02fe06442924a1b88c611940018981040e285e07789068b772034292400388c611944be846308ca000c063c77f13cd000e50b8a13040e118c23284611256000c292880d0322029c01689ff018e26842d785b680071194231892b08b6284c1c8841d08c200bc0bf85cd0b7616cc03289a1000637144838047006d286653f8da913ed285e4c68a13083a285c40686150a49285e20e8db09427118c232897d0efe284c4f383651319284e23184651326381427349f3825e0fca4f6ca431b5227ba4f3c4090816280c6d48ab4934f02fc6cc42079b321194231841d017e0bdc292892b005e081c0bf49a19ade0134032492b8812102c4958da9122d26660c989fe92bb10242058da91a9e27da48dc4090816299c6d489f2911f0bec47f8465111d139e204840b09cd223e231897c8c2b00f448d45258812102c4d342fb920e20344c9840705f6252c7108db512ba274c4e582fd862a277a17dc90705f60bf4292888f12ba15c40a88a8f03ea29444a685dd04ad149648389930a490bf647f844d120e264c20382fd133238844d08615153e00f41b482c10c2e173c4478a83192206c42ee8a249343101c71083c50be62684550488f8a96223a466c5f301de29b40f881fb149235445434615875e0bf447f844d080a1024203840b13ce185417a88e5119a0b84026840f1546018449a48cd875e103c4668ab88c2b0da430a49e785fa101420389e711ae0f6447249e393c607c40fd8a3a93cf241c4068409081603bc1778da9032d278e52f81f5146d111e2da861c85f7241c47f82fb088e13dc6da898d089a11dc32285cf02fe00bc493461586c62a8a223c2fb09ee264c47f8407088e388401e844d02fe17242d28477131e257418a897a85f723fc22689070be6264c20382fb007a111c0bf8e210b9a1854160895d13420da41868ace85f70bec48388ff1b6a11344fd892713bb00bc0278df893630bbc1d549a195c20c5456442fb91fe113448385f308aa264c20382fd133238844d082ab007a05fc2e385cd0c2a0b044ae84dd097e0bec18a836915910bee226816712f62b3c17d86389343101c7108a9f081610246d48a9b066a0bbc41f4999888e258a17ecdb5120d0bee203840b05fa0bec42849079326251c48389b113420f9c4cc49a1880e388418689a0920f264c4a3840708160c4448349d1880e102c03d830a928b101c2058d68920f35a44d0480d901a21cc4da82f785ee2034461c12f10e9208e204840b128a232a406c2f71326251c0ca81570aee256c0c7821f129e20344c1482185d20b2a406c5f312de1024203890b1132257c4ab81ef0412208c410834b103d1496223895912c505ae0b584491c790bde2b8856913a2277440689dd13a2264c17b8525122a260a292c0450306223c5838afb0a4a2a5a17bc9dd008a27444c9818315f60bdc6ee845f111e25fc1968962911f04b4148480783d2096217bc5690aee01140c181950a16260c17b85f315d2101c20583af100e35a4541480791fe2c1c56d8951146a06e425d880685ef06540228183080e241c4618a7702ae15dc2038229111e063c17b49dd936a264c439894693a3264c22c89f1128d26b6204840b08ca118c4d649cf9aa606824e2c04f0c6d26ee2248d48936717242d28d48935f04541fa49ad958636a4508490b82621014203890a9357169449e49a788ca118c4d1c9b91b52273a153c1630b2a0a9c31a8da48eab10142038755133f15341f8499d85d203ca4cdce3b05c1262e204840b08ca118c4c58da913392336203840b066a23324c9c08502b5263e204840b08ca118c5008da915652636204840b08ca118c4c2c9fb1b522a6a4c0c4090816281c6d48ab892fb10242058a151b522b1a4bdc409081611942318a091b522af24bcc54b151d25d605781ea928b101420488df068a23821fbc405080e15241fb47559c0a10140a884071b6a1d52169c05308ce0b4a166c043059a25124b6c409080e0d6c1ac8017086a35ba4a2c5710ad2101420383f107e604cc2a948ff91fe25141888ad292d310b471c496588a200bc0f88ad091ff23fc571877f160523fe5818aff12ba2bd44a28ad3075e23fc1b58369135a36d455448ff880a101c20588fd11e60d1447f495d880a101c2a483f092b3115c6dd44e5880a054420383f309ca04d24a2c407081625146b4897a92ab101420383f092a3101c205808309260c2a4a6c0af099207aa4a2c945090e2bfa4a2c33106062aa2498c15701e5242e2a683f490eb101420383f28607101c205830506060034215861890e711746be48198812101c2d14815848a0a22406c9150aa112ce26484de812b025425944fb8ae215a46dd81311b6a115c2a9415b82b60282253c3650be625ba223c97b0896111c4af84fb128e00ec3de82c10c22169425384f70076) (ReplayFast.packedGroup 6 0xd3c4868941124624743b1893e869f0c0401e844b009203bc483834d82ce0bf2180c0050092112c4c9894b101a059c01d890d05fb38fc16040c98236032208fc0050efe264c4b740058092112c3bf8191000a047c0b3803b0582185c2e782fd031e275c17fc1ff02fd0bf600281910efe064c536411f8896203448385f313ae00f446682fe800b0124002834d023e241c17d80ef13ca29cc18081f103f6295c6a88a92823f0d34002803b0092112c0b382c10c22169430b85cf0b7a183c30f8003080e11dc27b834f1c42115408f89f90426132426c854905fa080471f8922869f0124225803b02ce0b0471f893e85fb0bf44e9411f880e388405380c902fe04544e983f713be047c1d78e1d1af50c0622582fb13ca00f40bf85cd0b660c021a6c0050092112c406816700760b0430b85b513e20c066a6893e85ab16343334005800a064c0c8411f93be047c4e34213842626fc1008a3a842707e40fb89c6800b06440c78049000a084c22582c113561842002c04902ce0da4483803f0426001416a830114de07c40fd8a5108462a3a180c03f121604bc44b89e285ab00fc4e189df121604bc4e380cf03de02bc4df4213806200f4489400586d2112c1568003080e084c18085a1069a18e400282d506961b0a1a6c409080e0d341a788608603101420385c702fe27cc4ef4213889611ec23e89d113a605fc721892e832306445038213120e203443442138092059c10989fb0896103c16086170b6a353448b42138426280c25f8167017e0124203840b122e00b41818a01066a00244798449075e284450483e709c9002602882ad00061024203840b066a1c4447888f3083e0d4430e861b00120c04213421382ce02fc0c8804902ae10242bb840708160ae41a48d6b04420d641ad8d9908760074111830b14020cd4478888709da0354109837c832301240ab839103221994204840b1326241c4a785f3128a280c500837b066a232a25fc409080e029c0528a030b4627ba207c03b007a20344dc419183220124167839105d506464c9894f03222824166ce05059906464c9894f03222804024840508160f9c508840f09760cd447a419180920e44167830305d5059e02484630322059c25f820103fe16dc3bf837306ea0db456f8ae1150e0d5453645b78efe00e42268aa1124e29ec1b58d91154a13dc6bc44bf82ce064401c844d08c6012425f8ad1124d12fe3bf8039089a0db417fcad11265059e0c8803908c602fc02480030812101c2058d9f057235ac1ad835914b6028c00e84bf087607e41858adb128611340b382ad00a205fc2e385a10b3e18e417f841e832316dc4f489a7032228522dbc5bb0efe275c2db8a028b77118c1b689cb13f616de0c889a68a4b11744de44638842116c22b830315b60c4458344219626056a103c939018f00b46a64049809227fc103818f084101261038421101a24ac4b689e7056225f422e80c70a4a002c0248d6f08c610d431786110b4a16dc26e4525840e1084406897d08ba031c4b689e7056224ac016852508c618bc30b86110b6a16942db84dd086a26822dbc00309ee3622292c0bf09cf055c4ce82ca818f25b44f380c706da2604231804910411086204840b1345081e1038907084217cc4f3442192fa0ac44c984e7084238142314421840e1084495844d00061024205862f05f618442d285251b5235245614525889a000c6a48a1088c710242058984884704b444b44219326139c48384050812101c20585f313ce10846d4842315360da44f98abc8847241c6da897c884325f448385f313ce264c2738405080e38144fd836913e62822103c409081610744c082070842279c1b6836b12fa108c6d489fb05d2116c4cd442395361d5455e44218efe25f2103c2070842108a103c0a7014a081c4f384d11315108e495802f1a7d108620e8981040207fc0fc897d1236262c2648507084235ec0c98a11084627fc495802f089a06844a081b509ce27ac03c8245035e07ac21980171add108e226800313651086204840b1431031e1b380c6883b02fc1b0c157072203ca103c409080e028c053836113cd00de2a584a280071194231892b0006118c2328461083a262c01b89ff1ade002c10381f912fa060c292420788c21194231803713fe35bc00b841d1316000c4c9880d120e139c29281f512b900de2328463083a262c210891b040e0e440018409081636a40c8852503f207d44c98907111e25f453f84e7135a242c4bd8037065a263201bc03f08b600da210c00303e207cc2dd441d840e0e440ab80f508c611944be8207083a1194231881913ce029c509800308c2132421082010a4a21cc01684e7023603140c885b713fe16bc4d0442188ca118c40c89e7083a029c016842108461184204840b133236a46b789a1131e27dc02680170b5a139c2cf81eb00da09144f5498f88ca118c40c89e7014e00b4210842308c210242058da91ade26844fb804d002e16b42cf81eb048a27ac0398945131d10762318465083a264c4068907111e139c29280af135a00bc4be8899042a27fc4f685cd192206fc4ae49ed88c216cc4d0420788c61194103897c9317102420589ec840f118c2328981143603bc4c58207131a00c420e877f13ce0db416086170b6a01a250dc46308ca000c0ab84090aee102c48d897d134e2034483852503e2)) (q (ReplayFast.packedGroup 6 0xe5446f4105820a0eaa468c34111a124ae58681b51615246e0d98c88845f2c3c1178b1c922f00bc6fc48a79a2634bc1b28d2a89a301440278c5a8177134405d4893922e1dcc3e6826b1125229645383471149245e48b827704c21f0a48bc74904be1db20cec15f0339240607880f701ba0eaa47bcb870382305a47acb8918fa06cc60c48f3816a0d6a470c49d0389234e008801f0119233e46788e69143229445088a6919b05c40b7819691430d1445041218b820482327c153014117ee2fd8321061e333a2fdccd7061a3342176c2b505660bb22f8c34711ed0a9615283008ac30a54275822703a215842f885fb0b0f0c040a1c14304810f6e1cc83db0b0d17ae32781dc854b0a942f548cb84ce09a43be45bd8b7a191245fc3cf0201111e22382ac916f095c4ba40bb81760d7a0cec4eb0452067216cc15f04e6067202fc2d900bd22c65f18c4303f232aa457c46905cd226e26481e8911f026c19d47618ec220e444d82670ef522162c6858f118906762c7819c905b026402f457b805e354c0bd405980b215ea3e4c3cd07ba235a1e9c3d3117d17be21487c8883f107c2f7477184ba09cc13a8770904708ac44245b78b6e0d1c1a188ae8f9310ac25b476f8182057c13987c91bce0482092c15f04e604943e447618ede1d84130882c8edf09cc12e876e8af715f42b7857b0ace208a245c48b060d01d603b807502b9091e05b824703c9015e02b82e290d312340d5486185de0bd41cf82e6907701fc0ae482388d606322e1c39701aa170a00ac1270119002e00580150119170e1e680fd0b852086139885690330064171480981b608c407a47cb815e36ba3e4c15f04e60a8a31fc3c107e5100e21a843b096d040620181010a3218fa3a2c7450e8609843d2474584e609743a2476389b22d323aac1310aa11c4607d82671ae90e8e1d1841a8d97120c251463f8c5618fa361c48309491aa601789ce894f33642538cd28ccf004c010808c8cc70a043a346398fbe1f9c1ca87dc870f0ae415a83868c6b1a9c35484448c6304ac046462f84c6144c295437d81aa0df210ac2151895111e0288e13088e018a306c60d163d08860a58220855b0ab4617461f80ee10c4217808b1b4518766d482ee8c3709f43bd461180a2363c496460f8222042c1af40e781ce087a306cb1503f22caa2ddc77b05aa23022dbc8c5068222c2280c11104b10c6e18d8c35184e0c54622419d8546067428045a7916e0fdc480438580b60e1417245698b0613fa1fbcda50c6a0fda18dc56918460c6c60e4569862e0cb4619450d9b92095227cc4f904ea09743e544f98f8209a43ec44bf97020c5c5bf44a786322e220edc4c103b50b0e3bf82c28913100441d40df8882037a003c177000d11f601c8e2a88f707fc49b445f872e18c2211c44b1b651086224893c883f0a647184101820237320d0c02f034109be1378df4881f057c6de42ab855618ba1fbc5950c190bde05f82f68773101c3e44191832228321acc0430cc50d4609880ce869b02ac067430189d6084217fc109077d0bc602b815c859f0b3c5df81f517650b3e10081f7180d0b0604c815c855b328c0fc8bd6842b32c40fc8bea800f001c4b042078816026c0ae411f96362ca40fa8b2e822f074410240c98ade0cf2053c1610b2a1b2a040c08107720c2201dc45f1b2d0016002815a8013121c1958af6800b381400284070816002401d899305f6029c4b98af1062e35a456640a7814e00ec48385f3101a264c004844b009203244ab896f1296129c26080a906f600f453a40c9814e00ec48385f3000a012400482cf05e2203402482ad019226fc4eb811706f6130405483650b4d0326483844b007a032430786170c22187c2da85a51c1a047c6a68933123a0dec705411f872a208a064c405080e0b044f980c8822f244c4eb83650c5d03261b2836f15c1029e02482cf000a002401d890705f617cc0c88899042a0bc42bb85690a1a029c1918af0814f101420580a709f2030e46988e8814f10245368a7306f612ec470403b817e0014498400980121dfc5504009801201240028aa306f6059c20488d500920b3c1754009800a2a8c024880d120e272c2f98aa106f611345518049059e1014204892705e200bc46f88d507323642002c0050186032455682fb018600140648aad08aa00ec4e5844d0efe2a840b380a7007200244b1811714f6152c08f820703fe07e45318a3f0a0e132426c42078072202208fc405080e045408e83f515490026002803b0186272c01c877f1542029c0b380c9155a113402484071c422a7c493877f00122a82064c0050186101c205899312c60c446b48a9e8187116c210403b831e0642002c2070602047c002844b018620340b3803b014e0d3416086170b7a248c064890c8187081c180811f000a0124061844b02ce00ec05382c10c2e16f42e782ff138e252c064c1fd0191030e4c982fb1296257c4bf803d037e030a103c301000a081c1a78049089600c41a68993120e0bec4a5897f1c8605fc64881f1036a255c4a9824512990d36018804908960d321a7c9931219081e08f80050092112c001880d02ce00ec05382c10c2e18442de85b50b4a353423b890d09ee35e4103811d01890c0600283011326256a01bc455091200da180c301007a0014225850701de241c0b382c10c2e173c0bf820103f2) (ReplayFast.packedGroup 6 0x148c2a4830112e204642ee817f1452172c11d81b10bfa076c1428add022a02c45844301865e2baa168c9b714510abe4fa8af285270744647426f810e067a11fc15501e508b61308d5701f6374a107c55f0481080e2c685c280c3013c225806081a709a4069407d834e01f441d407380e62f120c5c18b175a0c8c5ca41d5856601bc4a641d386520c9c5c9418b864a0cac6894007800e25220bdc43f086212a20bbcb6103622dca01bc323006d05a61c3838b02ba02c46fb4147994207e45ea413d8896312a037c43d085e128201ac9051902309c0d98b92805700ac4e48147027a05dc037803502d2265c48c817d053a07e40c5817b0f4505a601589c902ee00d4037813d028e05f40b4829b053a20bc51e818b02f61a543d181d5154e2494027847f06a505ee0b481d703a2061c347817a83170a743ce81d10f3d05de0a3802b053625840bb8119141628f450f823b131229e209ec02b031604f408c41478056051c08c818b132e272414d87a503f224620a3c147005627240be816905360a7409e87a10d32061c101806f006a20bc3d28a3d03a6167c2e389291921080e14d813d005627244b08177147a080c53c81f50f49080e14d8988827b0a6c09e414780560a6c14e87b70316051c08c418b8056272404281c1127626dc5554147853a0a6c3db813d827a29e401589c9051204b4557896115820704555413d805627240df81b1155626dc50f402b805621cc557402b82fa2a9c23289cd147a06545308209124a013c0c585d5027a05a414e8961005601bc10181470b520abc34a8a9d0336390450f4147939a051c51e420392c201bc015817d154e11944e68a3d032a29841048925009e062c2ea816905360a7436785a9028f02944cb8915155d050e0fb811b0ead04f60ca817d0ae60a6c2b5829d14c204f44e68a3d0412204c3cf825f14f2283c22c891505161d54144413d94c205f40aa829b053a20441048a3d13c203c201bc32506422e9a004c00913be005e17b81951b31002647f8017001224e4024844d1389002647f844d001225145678017080a102c01b8335022f0d1c3f64037802e000c23a86450b9e068449c400992ee00241898ace802f00dc5678017061a2a9201bcafb12a228b40da81170ca62bda00bcafb08b600dc57b81bf03822a3c4bb8043127204f455e84e700861024205812d019e005c50282e711fe16d42308645137504f657d803715ee06fc54781c112ee24e44a28acf008611443bf8ae1066a014409e89a9025a033c0578a0514a225942d68a6f0b4203bc168837b15d904f649c80510efe2b8422d847b14de107457685070b7e21b40fc8a50806f2bec1f38977036606f45168037151d045e0da81b112f22bda07fcbc306da329a069c22703a213ac28985830b0e17943258659022e080c2b484fd0a5614a41b8844901a617e41378241047e03fc0da8039192208b42e640d38a26160c0e882270b0e1964294852b078a13ac32584fd0892179408b856906e20e441018039028604f414985ed041e0c04232814701a6158425c85bd082e22d22dec37107c203142de8474827b089c0e8813c8b0f17a42fa858687a30f441d846258c561892208c1610821166e2cd859909b5054e6fe80391241052e218844309ad03260a5815301920f0a4a9cde70545007e00f84448aeb0ce419d857502a60e3a488c51b078523a62b685630a15238e0888dca867f026c19f48d981c623562cc841a80e3175c03881a501fe167a238c05d08e1015602a818c88e311c417144c59bbe079a261c4c5098615fa427c51d04b116fe20484070816213c428834b10990c262df8603053d08d611a8dc080d304d4033c54f026d007e00f8308800301a4000806688db11b42bf481988ae0b2a3e2c0db01e1097640c88d50f5609743e248d584e2097c41548198f9e34ec419469f92a6344234ec4391031181e30387a90f9a09d43f446078c0e20c413c884a8c0f09c413f88aa8bef1a7434f80268bc310a448842a58372305a121c7a513821ed20a2c047058d04fe24284a2827b04fc09e82a48287181430085ed0bea050c108414184be066c2c984b10486072c0a081450c0d090e2f085df0bee1804121813d1a69001600288fe910b0e9c2cd841a82f738a40bd479787ba0f1c3cb445f878e117a227c453089d18b62c5888489e700bc31643a38b360e8a073c4f301cd21be143886e820b235446c88e90726238a02bc057020925364a6832306560c445c6495d92ba0c8c1958b7892bb330c1928b7a91eb340c5d283191a39237e0e188f491b323541cc88de91ab236446e839711a9241648281c103762fda482cb69036a2d5a394c7290e5e0d2c39141c38386241248dcc4912362ea24a6c94d06260c9467d494d97260c345cf41c3838606e40df8b52920b24145aa81b516cd24160e0894c91ef12ec47b4709868a1c223cdc9050f35256e6d0837306ca2f72459c8b50eee0f34459495787aa0f7c47e49539a520db45f5492d925a2eda3edc7e50fc60d143ed494f889a2be24a6c1bb03862fd2495c92b0376070458b47f59706304c0d98c768fd71fd43f983450fd525063e880f0927b0c341918b3a889f113c2258c48926f113422884531a1d196e1868c5c80e733141b68cc680a7014c0b480730cb524ce58a8b3706da2cfa496c36d187522b61a288ac91bf)))) (q (q (q (ReplayFast.packedGroup 6 0x4041f1844b0b06144c08a829501720f6433e840103be18ec24186848173058c15a82b903ba04041f1844b0b06021c16880250776036c23f81090c5e1c9c32f864d0172088c10e42eb82c604042258115063a0f641ed810908fd07560378d1282c704041f18441085e021c26b843d05660adc0b18d211a1a0c5c2548d3082c70ad415c81dd0202112c2c18441085e021c26b82b307f20754099812f19be09a436081630d89077e2c186590c5e11fa0b1c3e30a260acc15b82b906960f446808d1b0c520c5c32c852681ff03fc65041098a26058c1c54101810e0ad415c81df03ba1cac20081150d120ee422583510e4a0a5415b810906721ccc1d885ff0e7e162c080863d05d61c6a19cc087022a1a241ec833907bd04261e281090769077e08a80870d121c941e4873907b20ed404381150d120f2439c83d90e66112c14a872507721b5c0ef871b06a21cfc080c2950b1604020efc3ff06a20b4415a82b705721aec39f81df0b1618f4313837d0aea1caa1e4c08708961c9421283c90e651096043833906821c6a19cc087022a1a2415b82b906fe15bc15a83388793117c39583c90e1d0ee615b82b90a1e14641bf873283bf12c439f4115822a0ebc043c3b908a2077c1e2849b01f211ec1688441085e10f421b842508fe09840cf8c1f010e18d21dcc45109360ae41dc847b0d02053415a82b706820cec33d44ad911e1c4a241c2b5056e12b425783390cf50406257810088a3114401082b300260adc6c38483011a2532241c42f087a12921bec34b06f9118615982b505dd11462508451084a1184241872d068e1cba241c341052a112c1ed88bf0e41118625783410e69114638a83470e2d0eee15b82b9078617141dd444b8e760ad415b888f06861c621a8c2b5057213a41a843db856a0ae427484eb08a10ebe217843d05660adc254848286a313ac25c431d856a0ae427484eb07b50bb615a82b7068a223c37d42eb895a0ce2168c2ed07220acc15a82d105d61c1a168c2d107260c72176c39105da0b4437f8395110a1c320eac2b703a90b461c882d107220bb4380431d8dfe0e4417643158a22162429542d1856a0ae4147421b89de086a0f5c10704a105e647a817919ee0c745c74179862a0cbc5cd411f85da009400d80210566004c15a86bf09ce047c6798b33184200bc0f585f702f208c465f847f0456364468241eb85661afc22080250da207a464e81f903a234245e881eb0db9047e17684e70d7e110401282b3056e0ae426a8c31186e047c36881e9180e074423086dd075e30f42258c1306a20b4437f4351804a004c1a8444b859e07ac620411f85da139c15a84d51856047c27e86bf0a4611fc115844b187d148e2738231181913561768809088200940f484d5056e0c3465244d588821b4435f842f056e0ae40fa81f903a211842918be117b22f1c5ed83af09aa2f7a291c6d10d7e074423081f5004a004c15b82b90a46339468f8d25075e0d4469645238da21afc0e886dd088200940f481eb88820094217801309be21bc067411f85da1afc2208025085e0adc15c8b3d167207ac36881e9023e2ca40e88b4508c20ebc26a8b4083d72c6c0f58231165907ae15c8b3d05da1afc2208025056a07c459481e903d6077411c870108c20d2c37f44fd806200f458d44e7885e004c25544d58a9a137a269cbe106da3492225c44b1b2112e636b81dd0e55128615a82b7111d126e15b82b91221124e1c8895a890b12a44a6447f856a0adc37a834308fd0e2606e83888907199c4a6447f911e1bb223dc3e903bd11d6252894c87130ad415c839d0711118615b82b90dba238c38144518da60774393444f893614b2222cc4703f232ba212c4250e6e164439d44258b16163439a43df8e360d0439c43db8cea077433e41df856e0ae40ef43d987d604221e4c2b5057203741cf8388821304243d943b587c60f3c399438b84c60f6a1c3c1a5176e07dc604437b8a8614dc2bf437381f60f7c135808708210dc61e483df07b21e3a19ac483090a15fa180c30512990b466108c3706da2eca157c937089e309c2248c24850b134c26a8444847733945e7837319a908d6248825483c30b9c219830a8137026c04b830683b7114c30a4029858e00a41624147828e30a2041c083092606aa0d2c1a503f2080464d41a5979e07d45e1417f89de08d208dc2611aad028e2f58d4680db10ac21d84de80cf019c57580a3064e2bba033c11b12e2019c544813300d9046e051832b15dd028e03380a3151101b614d806705122a22033c0670056053c12d806d134a2bcc0c0817f023638144b841819c0a04d20bfc17f05361d5c3ac825f112905fe579806d134a07dc4fa8a4a828738643b888cb0ed501b6033802b1b6a2bca033c067055e292a033c32315de05fc042806d00ce2a244db8a290476050a033c29b029e0a24033828a828701b44d2817f010a0a6c0a78a89026a050a036c32315de1164036417f86462bbc03689f112e101b61918aef00da028e5608af280db2bcc4ec82af149600f4229832315de2a240bf830105a207d40de81810b8e178c2eb806d047606940ed8d81084a2b7456581e1098e0ed4051835e82ff05fc4ec82af14962a241918aef15e6115401e845312e21774514823b0362076c56e84c709bd05fe4ec82af14962a240fa8af3007a114c1918aef0576) (ReplayFast.packedGroup 6 0x1c45d8869702e21aac25881cd01262c84012857a820f0ff40ba817300e22ec434b801f053207240e381070d26061c34d859504162c9c3548c96820f007c0e380b982ea05c41fe801f05321a6c4388609029203441188218815302440b9816f086210fc04ac8d3028102460ba817300e22ec410740638122018c0ba817300e22ec400f869b0cda19c4355822f045a12c405c811a8123018c0ba817300e22ec434b406382ea05cc0388bb1003e110c011816f02ca05c4083866f0dca1b641178871189e31a45fa86010bbe025436f86e70962072c04980910db62c8c01780630b5a16842cf82d3015231cc63a82d71b25041e0d081068173180428b85150bbe072c049809101710686469817b82e609ac0b78431087e050625288de820f05d40b98071176219fc1078173003e1a0c0b88c4f096219ac33c8b2310e2050402786010a2e145405c85df0122072a05cc17302de2fd40ba8c6902e2313c0b28c7b16461194226802f0b56109c2d485d303ae2122038c01f00e202e40cd81a102e6068a05cc17b020e02e41f186e282f702e4038849f00e2041c0ea81a9034205d40b7817302f6237c60c8c9919d204bc5e681f90d7907560d08071003e05cc0cd81a3834601c424f80b88353041c05c8071003e06a433c86770a26050434141a9820e068405c8071003e06a436c8dd50bea19640ea86f2835301c40b781730352234c0e141a98172103c3018647034206a20d1c17b18f9041e0d1817502e6094408388d283470684038816f086210fc0b984a311bd068605c807102ea05cc13c8283043a07ac33c40b980e205d40b986f70172097c13b86eb03d61a1a05cc071003e110c0ba843102e61b3405c86eb033631a40e886d518fe08cc26c40b9919a088c37b801f02ea05cc12881070d0e057c14f860101721cc41ff82210daa094c2878299046e1d042c784eb0c7612c439e40718d1a1a6c3568239034219c4038840f0c06191c0ba817104d2086c10886930d4a09bc05c869680e3103c30085f50c1217040af868d00e21a5c05c86a510ae1a820d0c6ad04721a6c2c4826d0d2e0a4c11182a10c0217d434680718a2619b403882310d2501c600f817502de05940b8817303a231a46028c51192e090459381a3030e068401780710b8d0a4e13686970d5a08e434d817502e21a34134826f04361a4a137c225052509b60ba817303d508e634d817502e608e413d8251020e19c2134c44302ea05bc2188762846705d40b88233043508e611c869a844305d40b8817304a609442b68220847b313c5f781b518a9083e107823d0d2e09f433b423d84ca099c338420f8d1a1af41358672804b0094350420d82de05c4107420b847a082c106865484c70a4442782888473098c34b422f845e19c41308696845f097c13b8676843b1a6c37b826d0db1052e31283b0803f004c11788d3043a1adc0a586130ace158c0998417013e1ae42218023086210fc21c83430d6a1acc19e839b003e364c17f422f8d720d0c6b686b4843b0d1c35c414b829610c421f84a4829708740b7814b183208bc345414b8d7208743458239036a05cc0b788df11a60d1c35b86b31b0e0e8c0a58cf0847308740b9868b18fa08be24e86b8843b1a2c35882710d5d08461eb8314841f08dc0cb41df841e08420eac585089d02e608880b8835f004c06686c91bee022405041a98a62157429741798026358c045810282c7095412884910ab5047e475878507ae239208ac465089a11da084cda10926134a080c36f06c6340205cc17502e6148412c408787860ef428d83fa80df13b41be402587ba1c42009c46100260b4408f83a70e0e0bb43854021925608ba00dc4eb045213fa009c01b056e0ae405c86e911c6004c39a80210e520ad415b82b90aea0402010c0250172006c37482b9056e238c39783cf00260acc0108cfd19ea34041f88549062233fa010c441085e137415b82b9061a346a009c01305720adc00d80b90dd2238c220842f056600843948d8709ae01bc69583231a01008605c802102c61c5a010c01301720ae415b801b0dd2238c39782d1088210bc17c80210e52045420a84d71a3d0086009802501720ae415b801b0dd2238c39783cf088210bc1598d1919ea0fbc26b806f0646348a009c0210026023405c82b9056e006c37488e30e5e128438b82f902121cd4159808707121ca41928cf4810f02e415c82b700361ba447184a10e2e042439a802508820acc15a8087129a06a46c64163856a0adc15c8574810f1cbc1e782d105660adc0bc80870e5204561cd870a821302e41a084a10e2d04061a08716817302e4217843d05660adc23a40b98042004c046801b01720ad415b888f004210f408081ab1a8504061a186e08173110421782b3056e135c03780b90932348c1868d1281730ad415b8343111e1c6a043c2b3056e0ae468c8cfd06322e8a029c0fd07aa09dc13740258e460ad415b83430959006e00d8101088210bc04384d70566009402981d4804b0c340128053893e1a8a012c2b700de348a00dc087020202e41d78239004a11040f683e3085e135c00d8021087a0aa41598437056a0adc15c81af031a04246908d271a1a34546578c8718c6130405482bd057e119c2408052821310bc21e82b3056e121401282b3057204cc6d78cdf04d209b434840b985d6058c15a82b903ba)) (q (ReplayFast.packedGroup 6 0xb449389cb007b014448b4005800a005c4ed893511fe00b4028844d122d00160358943018e005c489802d09ee23fc0028003022a376c10c8645007a243c2e78927002e244c01681eb00120b344ac890d1a9624fa035c06b018f00b40cc80c7005a1014204815187320e5443140c7805a101420480c590ba0e5c42c40a5805a25f4558845313b901ae27b802d02ae23fc00180a50cca01aa052c02f1bb5013e00b89c3123e29dc024c02d11fe001402784f2807310d426e402d80920654024802d01de05b40f5800900720b340ad4039814a26d401c8167018a031c6cf845305fa05420b3c02d018a0294204840b02da059c6d4819102a205ac0638d9f00c905ae204840b02d505b605289e882d70b7c17484291335059e0528ac682a302944a140c7814a2ac2016c02d03d600240ab81f101e5019601780651ab5029601681eb0012242c0248355126101960f18150809f195c0a8402d814a013c0f58009005a248c489891d0402243c0578daf069d00b60638167000a23fc024804f03d6002401680651326241c0778a4d0f9625ca032c167014a0314024804f04022a1c545850703de116c0a8816b14f500b647f816700a202940628049009e26fc4eb806b13b600b4283886d08b601944e5816b8b6a0db430b82aa818f031c20e806a818f23fc0b38361017e031c17d80510092013c11888990d5206fc52b4167814a27a454b8201009e296c4da80af03d600244c98daf130505460178816818b0d243bf85f3043502960ca8049809229dc024804f146e07ac00481570aee101c20584c9000a061410f889903d20074052821d0a9a12cc215845b08aa0c2c5318a73062e29aa052c049009e28dc264857702ae00140c2821f03d2003c0c1404f809e07dc0fa806b83d600242028407101a241c4c989f31295013e0e7816d009215c40ab815102ce02fc05280c514be084c12a8a970efe2a1c49184c1005a23fc00280f31246013c00181eb00121dfc54382b10a0e14944fe843b152601942d6816b00d62872062c0c5009229dc0f580090a9a2552062c16703f2029405f81cf03d600242028407032a083c1aa877f0a9a001410889d706ce244c016804f030e16c42dc89af0189059e0638907132607ac004890b039e260c0f58009007e04c42b881510512096403c808c818f26540f58009080a101c4c989f312bd012606388ff101a0884002816700762ac421186170b6a01244a14221818e20340f982f711fe1024203822114b6168c01d8d9f156201844a14221818e20340f981fd030a088c0f58009080a101c110899f1475088622e857702ae087c26481e9001e12aa0f7c1eb001235e426e84c91475031e06389e9018e07bc0fd8a9703d600240f8c13110e9031e00280c7044608740f5800903de1534202840707ea241c09981ff03e6252c4df84c909be11cc22d89e50662272a0f7c9e903fe26d2063c2230aee055c0c2821f018e07c40f580091326260c3e58a5a818f088c0f580091132242c4f189bf03de271a024c02d00ca031c024421d843a08844c881fb132908860ff820114bd08764e1898703fa271a0f8c1f113d1086e2038409041e168c57442198072376a024c04f0091084652681f913b5083e4da8a5b03f227a2105c43b085a12920f5c1eb061e082a0f5c48703d5082e1058321153d082e105832907ce25aa028c04f00a20122105c327061e2b5a0f5c407081635a418181eb155a0ccc4b141eb865a0cbc4bf41df87d210620ebcc4d175a06cc64641d586da334c7028cf0839b10342f841cb822214841e082550106356447141c9837631320a0c14101e5071e02d82f0835f31a460281b5193106a6044808b0281068e6af842b1b6d005603b80148147028c23880e68343032c0d74187805a01920a5c46908d901ae035859e80df052c037401380260a12070c01301c1040e009810282f7004c4a04165802637da0b0c0130d91052600988ec8283004c3e840278026009a09ec6050c0217b42fa81de825f05d40b7817117e207e4629411b82e22ee2083cd3d0519037e37c87090e09029e1e680a68173096c1c3409188860242054c4530279027611582d8812b131c1614093852e1222048c4f101bd01c61f2895680bf027402f402582be208200fc4430046364c08486fc802302a4048801102e6007c049819b18f210c421f84a5064e31f2008c02501260244038801f0886008c0b78431087e05cc00883ef07da129430c835f017202540cd88df18ea31c41b6812f17750256038802507de025205cc01f0e3a1bbc38f86690d41024e012817502e601c45d88d8701250246012817502e601c45d88d870152024412f8092812300940388d87012102a601280711b0e025635383470d55024e37383470dc9024637983470de10096048802502de10c421f8173012a19c2012c02502ea05cc0388bb101261a6c117815f02ea05cc0388bb10d2e03ec218843f094a1aac03185931a6a1a94304851907aa17fc1d98313033d024e03888d302ea05cc5d8816f086210fc0bd86d9045e0502031c5991bad009604880a90d4e0ff4338816102ea05cc0388bb10d2e03ec031801f053205bc0b8802517de30140e481c70d56164410580b90d25009605486a70ce205840ba817300e22ec434b80fb00c6041c338869b003e21c430085df0c1217040b0817502e6) (ReplayFast.packedGroup 6 0x7262cb85e0818b03140cc414b805a052c27a41bf96c6072460141b9837206fc5f942d185a2303a19ec45504161372140c0b704ad09d613a88ab05021dca19ccbbd180607e4635432b91e2190444342c188760b0213ac27504e61e2a142c847068620fa0e9cce30976338201bc03703a6342c1958b9084f724b4614407180e21e420e1c3470686214a0bbc1c302ed05b661481f5194102e605c816c843308643fc87cf04f61d2a100c201182d020619d833f096a0202094c129004905961a087ee816702cc0b2416b9aee0a140b543358af215ac28543339136132416bc0b701660b5c0f340b5880602d2197c85d054e20ca141c86b0682215213bc84d10ba0d1442f424b850609dc41e41ed849611e40f6426184c200b2196c3691a490bfe1ab8784858310b4251429788aa14f40ab84a484030a5c10081f517810a5e64b81f91795077e0ef874484bf0b0417f41df84e2097a00dc58f003504be2cc81de823704bc08d424d899e093201ec1850079080e14b8202865308045e2431f86520c7a178c01102c204d20dec2f103790a161b582851a010ca6190832719850886110822510450c7e66483231981059605b8024821f00440b2401d803a043c40340d38eb6034c3c442cf859e2f1c60981f91925034e3b6878b01a61d9a15bc75b106209ec42541bd837a33e415b431d927a2cd218cc7cd0fce08ac3d4430b8f6a0c2c3d3424389f2090a17fc2ff0cc61f6218bc4c701790c56044808b004d0c4e148805105150c363ee87e307321f9a185c27b0e850bfe13a82730ea50bf617e82ff10060e543fd42ff85fe0e4c3fe42fd8fee0bf43f94077808601da184c4290c310c161fb84110e8d0c0e07881a90c9d00f60be803c85ff0e6417ec3970fe10b9e3eb87510fee00243ff42798252083a0deccf9172106de5ae81b717f906c60de81b116dd05e6160875904f21d9209cc01102f204e2135c26b0eb104261ae8108843f0b9c10f424d849a02dc0f6425f84be09dc3ab42fb98f22e140d98c14800f001c08c42f98fea0be45b681b116b50be60db81bd17f50bde6b181368007358c6b28d6d00050bc6194830f06422e32176c3e702310bae177814b10c10b9e00a8d6285af0a6c01242a5854a06fc16b429988920a6216bc2a5036a31ea14cc465057d064616b8b1c823f00fc055405b823e06443e4878a809f016c027829905cd016e02d80dd05cd0b5e16b8b2485c331b460581b519750b7e0da81c116e10b6616c8b1703722c6216cc1b5037e2c8a152c2a517fd05de46f8177036e06f4600418980fa01fc0c442d783622cc2169c65b18ad0b4663781b119750b36248802c85870b0c25f41bb96be06ec5ff42c3863e34da0a1c14304ee0a0c135889c858309c413e827f0ef90afe3218000857b011c40c42b9848a079c21d81ac802b00fc00a4233846601f215bc30d17390ad6237850b09de0632070c08901c10ace29085008007000c17342b1816a137421484f4855300f402a426d8a7609b214fc39f1bf50a661cf80f2852b000c17042938b762322146c4470c190a161ba816a83ef07dc463426f993e07e45e941eb83d63102130c43304c101260248d9284db151c016426982960b8a130c43b09e909662c5858d11cd092627a802c8483153c148409381fa024a035c02d04b201ac27a423984920a22119c249004908be29c8545005908b628285090059088643c82271151040e4168102843f03ac012421d996a0c3465b41a79a7225320b1c07902c6069a03bc0770c61086e2cb8552825704ac0124219843209e413b8792843322ec141877683c7078c0004213807a0632108c0af004d083e04f802483ef089c43e41f180d607a20f7c86710ca0d1442841db83b607bc5cb81b3190507be0da81c116d507ae5f081f91951076e5ac8c2d03762fe20e3cbfd16ba06ec62241a5908e20fc1a2884483230f841e587828313042c013418782ca02820b6c1a51835045e1a18116824f02ac093802482d72f9c5ee836917a905a60b487e509321fa20b4c49d093e23ba0b3c23701ed05761838305091e0efa036c45500da128a001c003038d052e001814a82b7000c262415780060cd20a4c00306f5048e001860a80fb000c03e4115800605a2063c00311e501d60018074816b000c261405580060152055c0030699029600182c080d7000c6ef4051800637b2027c0030291012600180b4807b000c235402f800602aa016c0030afd0096001815c802f057c1308953024500260af827306120092002c003038e0b8a001c00308c601ac49340038006088c0f58009080a101c1f883f3000a13ec6cc4005802e0014017802d007a06242e685b31a9a029201ecab1002f0124002c0030446055c0788017132601444a54003802e00f400189931295000e0018325007a013c002800301de251c3de802d03b5000e002804f142e00f400280bf018e0454016800312c625fc0b588ff12ce13cc6ec8420800700b40018aad02d623fc4a78ac2800700b46a585c90b4a23fc00189ba818f00f406380bf00d6249c181892f022a0c4449f411583d61394004406b807a01ac48640c7800a013c077890e80d70c64198892f090e24fa028c1eb1186002201ec94503d600241668017005a01444978a9f13a6114c01e88fe80a307ac00482cd11fe005c028830d13950146186844d002e))) (q (q (ReplayFast.packedGroup 6 0x12442868618803702840478d6d1aca358c061801b08b621b200dc223003616740ad851f1be6027200dc10d039e0aec1c88d8b0ab207940078819073e04fc00d80c104ed006e3e3801b01f904fe0d8826c818735b407780c309b601fa061cd6d1aca021c22d82d9013b05dc08b40879ada01fe05c81208067028404b8d6d052201fc0198deb07d2153c180403380fe0a24148851d014202646b68d651ac603bc0ca803301da08dc1188223010e35e42a382eb0186091404e40c39aca0a24148851d1ac6098c6ac80c2810f01fc05080970462021c2ec8036810f028404b8d6d1ac6098c6ac815d037901fe1448291014235b46b28d63046e08c4043807f08ae36fc1cf813e818307bc1e380d48037057c00d83dd078e0d143c6401b8f3618b400d83d30ef1006e15086050bce1934102801b01821da20afc797001103f645980930b2a0a8430285ed01fa0d1419540fd91f6190444540d590c6214c412875f101e20dc32080d502be03f420f41c79072307c435413d80120fdc43f88c9117a2304101877a80131e6446280091205041e2d3809307ee22b2049c8b50f2223f447c888902be024a043c51d01da03bc6f58253073a104c1628429085617bc6d5806a80ff08dc6b28d6d052204cc6b180a101de0654019823100fe151c04e83f3012e3564043848b013607c42158e3880ff08dc6b28d6d052204cc05080971ac603bc0ca80330462099408b812105d201fc6ac8815020e00840dd81db00e204f40e3861102a612ec642407f85120a4428e826300fe0ab410a8dc70b6a01c43228421060909b63f5824b065209a617384eb0c5a13fc328864b0c4617a41bb864101821d32061c39107560bfc13488a101860e3c0af84e310ed0276148839104c636ac1088433087609b427184f506f20e7c1c182ff1142030c0d2828d01390cbe09e84bb1696134431b8c4c862700ac1988a90831303b40c48122858702cc16141338a8202d46f04129826604a4189856b0ae6154212fc065064e0cba0e8c787068e1e120bcc25f02f106e64498bb5037106be03284bb0fca227c44181d1035d0a4e60f8292853312ec14c430b85120a6c0d9834304c6156c2198055032d00760b78041095605ec216801c814f211441888430f52029c3ad417982f20c2a19dc4e1085a37740d942c38686100c0f842a382d20192133c7c104ce1d1a00cc01905c90a5e16184a6850705a467842079ac6359410342659ada0d42032cc1919a62cc40328c54845712541058296829b053c0a680b3113507361328242838708ac0e641078c66041a0d9c43506d1054e0d981b5175904f62268449189904860e1828281f702e412187b10f461d0c3d287a702a6162c07d815f0546306c304813d08fa0482152c191000216bc2e4833b054a33b219dc4f318350b7e1ab82d68377246c0dd82df123505964028347100504fe117813e822f045c0b28800803b01e400e407f8c1a35341564025804a02cc03f41e7868636ac0f3432f982a32545e4847d19cd054e60b8c9702a62f2a09fc6cb0bc204fa182cc4517ca07e465642e183ea0c840b6419f860a1f4c0cf874e84971ee415387be82db05b466a4179849605e214bc38d09ea0a5a117c38d04161b0c27a822e85a30b440b5429585160b820f8c29503e10ca63d382a70f5d0c4603881b085f70ba419d42e3979230540fc8c9483db25d45a6407f80fe07b213dc27b09f108462468daa82eb05d4108404f809e0b8a035c29b00d5049e01f8126827f0b0409f859d04910a0613581fe836f31fc0d98c1a836306c40db82fa84cb09f40ef82650ed509fe3da874307c21eba13dc27104ca09fc44e41e783d20a040f3427384f609f413987d284f71d3c13887788297186c3ea41498a8614dc0a5814884d709ec1888932816f07a40f380b71b15090e0ef882704d61e9a029c75d0f56217c419885b0b26014a0ffc243065d07f611887c483f702e40fd823103d106c60d882fa83f707fc0fd8c1b03fa2eda0ffccbd065230420fdc1ff03f62f3a1b4c18d032d07ce0f98cbc86cf0bbc712819686c702cc0f243619bc618fa1afc44517cd094e1d280f28153094c0548c28852b0a6c0f24207840e0a521abc1e5099e095a1a9c35311ae0f543c04353879e0f943c1423b847602e44204351919e0d1c468416182c205021a7c847068e211216cc53d043302d426e407186e20b6403841438432050c05d816a869b053409a432d865a00b21a5c3b7018d0d26499869f06a63162196c03d096d0c464ee8c5885c3079c05c425381521134688410185c204041968d0880e30dc403840bb878202ec12942e19a5a34341b28d2684a7094c12884cd0c1d0b661e783e50f290b5e27081e901ae03ca0fac1f519d504361e0810c82b7079c201815a85a3356405c41f5988e07d465742cd99ca32a40fa8c40856f0b5c0f4405b89b606e402d83f519d504765e7811d1715089e0b080f083ab075466e4225844e090c11582251119089e121887b044e22e213ac3230622333a114c381005907de0fb8199106e08a44124243833220cc114881e83e72f3c0f98c9a83ef07dc112822b112108861108199103a08a4418414b8706052a0a1c1430485064616c8190837309d415b41ad94160b340d6415185a206e417040c5833205440624343816607a2158c2b100590d0609680110351) (ReplayFast.packedGroup 6 0x74702801280430b8c458830509761d8200ec193032a08c400480ef001a0e7c1d48013013e02141c8801d02320abc0918021078a01141a58280808b021408c80b906c609341b040218ab2050c0108057032208f44ee8c1a804302e4675810d00e100760ca800901de0034009809f004236e453281fb0241002607781fd04b603bc111800d073e0ea4009809f010a0e440ca819305220a2414d851d024603e41238111018e00740388021055e0bbc02283550a820ac419b805b001207fc0e38baf063a12744ee82d2801322c418284bb0b4e0a4c0044045808a0a02010c35905f50076144829b001a0e7c009809f024604440638247021603e40768075052214740c9819504b603bc11183a9010a0e4400e82af05de0084038886105d6078401c85810a8e0a040cf831b067206d4698401d81da01d412d80ef075202141c882e9008601dc099882d004e01c400e82150c1a34c414c811a803b06640f786c705aa19ca006c00d00aa004c04f801d053a01b200ec013013e00741d0839100e601044398d7d11d20cd4215842d0436079c055817903e6018a039c013013e065c0c2817d00b203ac0934059832e0eb40788059067e0d4200ec2910512165c14d851d003a01b606d812703f9007614d806d032e0104055801c80db084c15486491b3501560068013013e240401f8055031e245403680ab112e053c2b5857304c6154c0bc822114b9015600689010026027c0cb818502fa087a00dc45b0591003611b80ed01de004c04281950036003403a82c70231006e0c98195046203b40778223002602141c8801b055e046410780f900aa136c0a680731762018c4498201035e021c1e28091032208f423282bf114a074425e812481231f9c12c819e810f2ec407c808514ca044c28d8557114a07442c0876e80e702141c8825b06aa0a24088806300e222c418284bb0526239a02dc1650c5a067a02ac01301da06540778085003604641078231013e0e4402a8063017202cc0f2811100e6016a031c75b0f5220c44228d9d1081015600980ed032a03bc0428119041e03e41188247051204440538353008b051c1f98323060900c605c81a48043002c009401b9ba2004e00d864f014235b4078809700260e940108dab0bb210ac16481a68043004c1d2801b074e008432780f11ada35946b18459005a00c412080e31b16082c0f68284806337ac071402180260e9400d83a70c9e028404c809701e235b46b18145004201146ee81750856098c0dc8307052d00863278d61040e028404b8d6d0042136c09783008043008418c895c8027006c32780f1014202646b680131b5610cc21582651b762182009c0550142026404b801b0c9e03c46b68d651ac60e4422c819700260ea41cf802d0c3a011c0ba826301062d34121808f036e2e2a009c01b0c9e03c4050809900aa11640cb8d651ac600c40b8801311d20ad403185971b4e0b0414888b68063015405080990036193c0788d6d1aca358c1d58459005a065c23880870676085c0ee80a301760a442a28030810f098c043405580360e4413283a9073e028404c80970c9e03c46b68d651ac6015401d8ddd0852218202ac1970c3a011c0ba8263010605dc0478b4d007201540488de0811f090c3d587af0e8635cc3d34087969a0692041c26304a101fe57281c113a901ce1f98558806b06140be87c51b360152018c18502fa055c039402180fe0084018803480ff02a401081bb03b6184424e81d680e7151429c832c80db039c0bf83aa807b1f7424e88da807310a401c4013922a115403686490a7a14cc0398197007a140c0c2801302fa055a039c3ab10da13746a381b280df1f146cd82b704c5000662c8073126600042d685d10692082407f4063856a072402a405782f21ebc13f8c1f0f4d00de26d80b509ba14d421485ef049100ce1ee8746805b136c22a8d6d05b1006e07680ef046208dc0ca81930142358c6b280330036094c1ce8207006e36ac108808300fa10cc215843b092213d412a802d03d2104c2cc800f02f224242fd4037873a358c1c88037078a104c02b84db13fa362c03181770f861f743dd87df00de1f8202bcd6d1aca358c02b84971b7e01fc0ad81cb1b160fe203fc2510172012c0dc88291062211c405819b038a0c9463840579ada35946b181770096056c6c5817919de0cbc3f2404b81721ea201bcd63083237ac2b1859b02f2095c069811d19d5006e05080991ada006c01b8dab0866218413240378022028404b809901de006c02580271ada35946b180ed044600dc03f8057017202f426d853f0a6a131c17584dd075617bc11440579ab2030405b84350996218402b407f878a0e440d28329073e0bbc4308177115e10d40a485e0806f00440508097013203bc00d804b004e358c076807f006e21b418b84dc806f115401b407f9ada021c6ac810d02d60c443f5401b8142025c0478d6d1aca358c076822307220aec00d83c5013a01fc2ec8dab00fa10ac21d8491039609540e781e9001e0b2c1cf8093033207bc06a82a70eb220d4101881a8127024c06182690495030e061827304fa09c43ba83450295030e67888f70279024e3f58093020e0a9c13e877680ff0274077807f0182362c05b896903c903062ce83f50396056a04ec45b09b614fc10c401b814235946b180ed003636ac03e842b0876)) (q (ReplayFast.packedGroup 6 0x361c1f5839d06b605a469540178002028404b8d6301320bc417b8dc306aa00046b1818b00d2038a009c1411bf610e400c40038002000c1d48167019a032c00680010752059c06580cd041a061a006c3410013049c6a7810e8007000400188cd000a033406581a1030e036400a80a4800b0c0c00040038462064c0ca800301d229f40028001019603340c384311b75000e0008003011602240048619086206a40a0820f05d220b430f40098006027c00082f5074a03b40918279025604e402f8d67022e04842db82710bf5000e000829f0142193c6b18137069a094c006800101420d346b181371ada00240ad8245050e000c1f840098142025c0008d63026e35b4004886f07e2148400181ab04220982004c00101420d346b181371af2193c6b6807d051601a408b81210672054c0df40038a42025c00082b306ba0dfc04d848b086601aa000c00302b2028400081d9047d001604f81268007000c00080f50c9e197408f80f68007000c0028dd10012001400088090006005c6e18d83004e004a00bc005013e047a009c237000220246fd80f31b06035c16f8195037208ec26d88d5020a0b3c1a74009800a000c6e88005046e00044048003001208e400980e9041d004e15c807902e6000414888d5051214746fd8141020a01040318869006a07aa004c009161202bc05682628013000414888d50512096c11b88091bf603cc6c1810501ae213c0c982d71ab2226c084842d007a002411780131a0d001611b80011012000c6b680a10c9e358c0ca8dc3003a00840128017008e0af4164801b019e05dc21480b1000a0a3c31c81b9005d005e00e80010142358c40480210c9e00941288dc3017e06546b682370006088c0dc8017005a136c0bb88d50fb5005e00b88d900462e2c0db830c802f05dc01787a90fba1d243f287cd0f8605b42c9836f002d0076000829111aa0994001c00105e60bd41118809046e00ec001808500860f9c04f80ab1bf603cc01980d101ae079470a861908b60a2405c801d03320a9407d8031005d00ce0218001101203cc6e18d8301b200cc0418d4505ad00c61ca87ac805f0b340e987b080470be401140259b5608d403e4023859a023a001c0010142370c17a8047019e008c04b809902ea358c3278d6d00760bcc4ac8dbb085210ac0018dab022a098c0bb85650836045a010cdc305ae02bc21d8dab05bd004e5a18c61114e0182006c5470b39002e09085b7038607da000c013013e0004505821f0026000403c886900160cfc00683a101ba0e7c1ce80f11416027c11881950ab608cc012842b08761374018400d8042004c000800d1b361f1404f80278ab6058c21d82b68043004c000807902e600340bd804101e203646cd87c5013e0c2a006c1fd007e0e94009809f000201e44348a0b024600bc01c823901da002c7198195004e00dc70a855b105a0abc007811108760034010403f80260004505809f024601e4434802f0072002c4d840398026000404f8a0b0016010c01bc0ed02e638cc4168188806b1504158400b8026000404f800b0067282c03c855b0bb610cc027402f94161414284822d049e06b2004c8a311021e040ce88dc800300040ec8012800300041d3839d0026027c004802787ce07f404289f10232002c532820b01c60e341158deb025e02a4120818d004307ec010400983fa00041d383a50026027c0048d9b1ba2009c0208d7d011a10b403d806f056e06e4110821c804f03c406c8d9b03fa027c0cb830b036600d411082b700720544025400983fa00041d383a5073a004c04f808501da06540c9800b1ba20abc08c820f001a0024010812f052205e41414021818e09ac029400d8b3600e420c82e5010200da004c01301da06540428001074a027c1ce81fd0326374408c820f0016002412382b706c610d421d83c105ca357444782c3082616641688179054500260a38323196631340fc8bec8003002400989f100010026004801300020f9c04f8197030a05f4006811f006500360048197030a05f4009809f001a0e8410f87c500b10036009809f0012065c0c2817d043e2402004c01300020f9c04280ef023203b41078391046208dc0c98009073e08ac006401d82f202e400e400d87ce02a404f8021001a027c05c81990c5a038c05c83e7010a04645d8808f04160124135882b0eba0dcc42e402187ce021408c824105220a24123854b022202a4063816b00e20a044588d0d168e078c1554009846e08c4009800101de027c1c8800900c60cf405c800d84160ada004c231002600041f3808501de0464076820f072209041488289048e152c088806306a60d7a000c01300420024006839f07520764020816f013e05ec03d818f007603c406c8a0f1b361f144398d7d085210b4430804900de0adc00080c90106089412e807107e632e2010c013001a0024010804505de027c019803f01d601d4017819702e201740134045853a0d9a019c7c506cd00860098009013e065c0c2817d043e010c1848034803b2ec41214009801203bc006839f0752004c04f8085072208c40ca8193003a136c1998bb1008a046417780950066008429f80370a6a0ac419b805503be0734133405584ea2f340ea806480670abc121808f032208f44ee8c190532305a010c02100aa09cc0ef825d039a00ca02ac25f064e0c841378bae808b) (q (ReplayFast.packedGroup 4 0x20b414e85790cc2017c16d8d5f1872004c285800b063d004e14d80ef020209742fd400f8442181c65e400d80060024000812d1ac900260008003029e003409a808502aa15cc14d857d0ad60a74078823f0012065408c8dd105d206046dc8661067e154c14a8120801b000c0008005010a022c006800302aa05640008009025100360c186210231002604289f105d900166b280038006000400a8009000a0334065800d0025001607880f7000a10e41c24009802a000c000800f019a032c0748009002735b434e8186801f000c000800f0116005404480130032141c26d8d870756027c00b801101c20b741a84019802e000c000800f01160054044801301da02140fe809f032a01441b180b90f52202c423882911c220c200bc0030002003c04580150112006c00940158002005c04580150032032c0064019919a001200ac001002e0224045801901960d0400a8d4f01de029400881608033000c00b80011ba202240458019028237ec0b384310886137400f401b81da09e200cc0ed0002005c04580190022083c71981028033005c13c8000802f0004050864f012e026400b88cd044d005e00080a1012e358c04c82f11ada000c00780ef034204c420b80de801f000c00b80010142025c6b1809905e20bdc6df8dc306aa0b1c014800f04ca) (ReplayFast.packedGroup 3 0x9000a245400680010196000c0be81850ae615ac0cb80ef046e136c0038daf067a155a003c4db082a019c48a829b029e15e409d854907da36d4700802b000e361418982fd04ba0d9403f4005801a0044001829b053a0004004882f019605f40c281550ae615ac0028085141636bc18a8555009a20b4071800b032e08dc077841700ce003c0a2830d1252039417089170321003e02f82db14fa068c06281f504f60c3c66d400b8006000400480cb001a00142b9856b1b5e155414e857900160654285800e8017002400080051bba10b4215803b001a000c2b9856b019636bc2aa80e302aa05f40c28011062a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18680 : (runProg 6 (evenMask 217) (s18680,get4 s18680 0) p18680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h58 h68 h72 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u84 (R u72 Z1214 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1225 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1227 72) 84) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5412 u86 86) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1305,Z6264,Z1305,Z1305⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7200,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3614⟩,⟨⟨(R u65 Z238 65),(R (R Z5610 u36 36) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1519,Z6502,Z1519,Z1519⟩,⟨(R u49 Z2719 49),Z7451,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4176⟩,⟨⟨(R u15 Z634 15),(R (R Z5847 u106 106) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1891,(R (R Z6706 u58 58) u116 116),Z1891,Z1891⟩,⟨Z3096,(R Z7758 u58 58),Z3096,Z3096⟩,(R Z4568 u36 36)⟩,⟨⟨Z889,(R Z6098 u58 58),Z889,Z889⟩,⟨Z2218,Z6984,Z2218,Z2218⟩,Z3264,(R (R Z5150 u36 36) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5515 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1393,Z6314,Z1393,Z1393⟩,⟨(R u49 Z2516 49),Z7252,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3703⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R Z5709 u36 36) u96 96),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R Z1628 u24 24),Z6548,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7596 u58 58),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨Z692,(R Z5986 u68 68),Z692,Z692⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z6768 u68 68),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z3166 127),(R Z7814 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4660 u106 106)⟩,⟨⟨Z1037,Z6140,Z1037,Z1037⟩,⟨(R u76 Z2278 76),(R Z7015 u58 58),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3318,(R (R Z5315 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1470,Z6414,Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z7286 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3794⟩,⟨⟨Z478,(R (R Z5744 u96 96) u120 120),Z478,Z478⟩,⟨(R Z1736 u36 36),Z6594,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2932 49),Z7648,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4400 u90 90)⟩,⟨⟨(R u15 Z728 15),(R (R Z6026 u58 58) u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6874 u68 68),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,Z3216,Z4730⟩,⟨⟨Z1095,Z6186,Z1095,Z1095⟩,⟨Z2345,(R Z7104 u116 116),Z2345,Z2345⟩,Z3456,(R (R Z5352 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z5572 u90 90),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1503,Z6454,Z1503,Z1503⟩,⟨Z2594,Z7390,Z2594,Z2594⟩,Z3880⟩,⟨⟨(R u79 Z551 79),(R (R Z5776 u36 36) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1813,Z6660,Z1813,Z1813⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7724 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4484⟩,⟨⟨(R u15 Z762 15),Z6062,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,Z6915,Z2135,Z2135⟩,(R u63 Z3247 63),(R (R Z5112 u90 90) u120 120)⟩,⟨⟨Z1260,(R Z6222 u116 116),Z1260,Z1260⟩,⟨Z2364,(R Z7166 u58 58),Z2364,Z2364⟩,Z3538,(R (R Z5377 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1343,Z6280,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7226 u58 58),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3618⟩,⟨⟨(R u72 Z275 72),(R Z5634 u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6514,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2733 113),(R Z7486 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4188⟩,⟨⟨(R u79 Z648 79),(R Z5869 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1922 u102 102),(R Z6713 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3116,(R Z7762 u58 58),Z3116,Z3116⟩,(R (R Z4578 u36 36) u120 120)⟩,⟨⟨Z935,Z6106,Z935,Z935⟩,⟨Z2237,Z6990,Z2237,Z2237⟩,(R u63 Z3268 63),(R Z5155 u36 36)⟩⟩,⟨⟨⟨Z35,(R (R Z5522 u36 36) u90 90),Z35,Z35⟩,⟨Z1401,Z6330,Z1401,Z1401⟩,⟨(R u113 Z2525 113),(R Z7256 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3733⟩,⟨⟨(R u1 Z426 1),(R (R Z5715 u36 36) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,(R Z6560 u116 116),Z1659,Z1659⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7626 u58 58),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R Z4300 u86 86)⟩,⟨⟨Z705,(R Z5994 u68 68),Z705,Z705⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6813 u68 68),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z3199 u58 58),(R (R Z7841 u58 58) u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R Z4684 u120 120)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z6156,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u76 Z2288 76),(R Z7034 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3325,(R (R (R Z5330 u36 36) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5549 u36 36) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1481,Z6428,Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R Z7290 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3830⟩,⟨⟨Z484,(R (R Z5750 u96 96) u120 120),Z484,Z484⟩,⟨(R Z1761 u102 102),Z6608,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2947 113),Z7683,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4414 u90 90)⟩,⟨⟨(R u15 Z741 15),Z6034,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,(R (R (R Z6882 u58 58) u68 68) u116 116),Z2083,Z2083⟩,Z3220,(R (R Z5078 u36 36) u86 86)⟩,⟨⟨Z1142,Z6194,Z1142,Z1142⟩,⟨(R u38 Z2350 38),Z7124,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3489,(R Z5359 u86 86)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R Z5579 u90 90),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1507,Z6462,Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z7412,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3886⟩,⟨⟨(R u76 Z594 76),(R Z5784 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1846,(R Z6672 u58 58),Z1846,Z1846⟩,⟨(R u63 Z3024 63),Z7728,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4504 u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6070,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2141,Z6936,Z2141,Z2141⟩,(R u127 Z3251 127),Z5123⟩,⟨⟨(R Z1285 u90 90),(R Z6232 u58 58),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2377,(R Z7170 u116 116),Z2377,Z2377⟩,Z3572,(R (R Z5381 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5431 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1364,Z6288,Z1364,Z1364⟩,⟨Z2477,(R Z7237 u58 58),Z2477,Z2477⟩,Z3633⟩,⟨⟨(R u15 Z314 15),Z5648,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6526,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2744 113),(R Z7577 u58 58),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4260 u86 86) u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z5962 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z6730 u58 58) u68 68),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u63 Z3127 63),(R (R Z7767 u58 58) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4621 u106 106)⟩,⟨⟨(R u84 Z998 84),Z6124,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2242,Z6997,Z2242,Z2242⟩,(R u63 Z3272 63),(R Z5174 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6342,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u113 Z2529 113),Z7267,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3758⟩,⟨⟨(R u65 Z441 65),(R (R Z5729 u96 96) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6568 u58 58),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7631 u58 58) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨Z716,(R Z6006 u68 68),Z716,Z716⟩,⟨(R u38 Z1943 38),(R Z6837 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z3203 u58 58),(R Z7851 u58 58),(R Z3203 u58 58),(R Z3203 u58 58)⟩,Z4706⟩,⟨⟨Z1081,Z6164,Z1081,Z1081⟩,⟨Z2318,Z7047,Z2318,Z2318⟩,Z3355,(R (R (R Z5337 u86 86) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5561 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1494,Z6436,Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z7321,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3863⟩,⟨⟨Z512,(R (R Z5765 u36 36) u120 120),Z512,Z512⟩,⟨(R Z1787 u36 36),(R Z6618 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),Z7693,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4432 u36 36)⟩,⟨⟨(R u79 Z750 79),Z6042,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2095,(R Z6900 u58 58),Z2095,Z2095⟩,Z3224,(R Z5086 u86 86)⟩,⟨⟨Z1236,Z6202,Z1236,Z1236⟩,⟨Z2354,Z7132,Z2354,Z2354⟩,Z3498,(R (R Z5368 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5586 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1511,Z6486,Z1511,Z1511⟩,⟨(R u113 Z2636 113),Z7434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R Z4126 u86 86)⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z5817 u106 106),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6684,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z3057 127),(R Z7732 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4538 u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6082,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2149,(R Z6943 u116 116),Z2149,Z2149⟩,(R u127 Z3255 127),Z5137⟩,⟨⟨Z1290,Z6246,Z1290,Z1290⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7187 u58 58),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3579,(R (R Z5397 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5509 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1388,Z6302,Z1388,Z1388⟩,⟨(R (R Z2504 u80 80) u104 104),Z7246,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3642⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5659 u96 96),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6534,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2767 38),Z7586,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4267 u86 86)⟩,⟨⟨Z683,(R Z5970 u68 68),Z683,Z683⟩,⟨(R u38 Z1931 38),(R Z6753 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3140 63),Z7804,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4644⟩,⟨⟨Z1023,Z6132,Z1023,Z1023⟩,⟨Z2254,(R Z7008 u58 58),Z2254,Z2254⟩,(R u127 Z3293 127),(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1447,Z6406,Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z7279,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3765⟩,⟨⟨(R u65 Z450 65),(R (R Z5736 u96 96) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6584,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2860,Z7639,Z2860,Z2860⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R Z720 u80 80),(R Z6016 u68 68),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z2024 u104 104),(R Z6858 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3212,Z4720⟩,⟨⟨Z1085,Z6172,Z1085,Z1085⟩,⟨Z2330,(R Z7067 u58 58),Z2330,Z2330⟩,Z3417,(R (R Z5341 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5566 u90 90) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1499,(R Z6446 u58 58),Z1499,Z1499⟩,⟨(R u113 Z2574 113),(R Z7361 u58 58),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3873⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5770 u36 36) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1798,(R Z6626 u58 58),Z1798,Z1798⟩,⟨(R Z3013 u90 90),Z7710,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4470 u96 96)⟩,⟨⟨(R u79 Z754 79),Z6054,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2130 u106 106),Z6908,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3228,(R (R Z5104 u90 90) u96 96)⟩,⟨⟨Z1248,Z6214,Z1248,Z1248⟩,⟨(R u38 Z2359 38),Z7147,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3527,(R (R Z5372 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5598 u36 36) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1515,Z6494,Z1515,Z1515⟩,⟨(R (R Z2673 u20 20) u36 36),Z7440,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,(R Z4146 u96 96)⟩,⟨⟨Z618,(R Z5839 u106 106),Z618,Z618⟩,⟨(R u38 Z1873 38),(R Z6698 u58 58),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3091,Z7744,Z3091,Z3091⟩,(R Z4558 u36 36)⟩,⟨⟨Z882,(R Z6090 u116 116),Z882,Z882⟩,⟨Z2189,Z6972,Z2189,Z2189⟩,(R u127 Z3259 127),(R Z5144 u96 96)⟩,⟨⟨Z1296,Z6254,Z1296,Z1296⟩,⟨(R (R Z2399 u102 102) u106 106),Z7193,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3593,(R (R Z5402 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5413 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1310 u58 58),Z6272,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7201 u58 58),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3615⟩,⟨⟨(R u65 Z239 65),(R (R Z5614 u36 36) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1520,Z6504,Z1520,Z1520⟩,⟨(R u113 Z2727 113),Z7459,(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R Z4178 u120 120)⟩,⟨⟨(R u79 Z645 79),(R Z5863 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1918 u102 102),(R (R Z6708 u58 58) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3100,Z7759,Z3100,Z3100⟩,(R Z4572 u36 36)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z6100 u58 58),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2223,Z6987,Z2223,Z2223⟩,(R u63 Z3265 63),(R Z5152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5516 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,Z6318,Z1394,Z1394⟩,⟨(R u49 Z2517 49),Z7253,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3713⟩,⟨⟨Z406,(R (R (R Z5710 u36 36) u96 96) u106 106),Z406,Z406⟩,⟨Z1629,Z6552,Z1629,Z1629⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7604 u58 58),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨Z694,(R Z5988 u68 68),Z694,Z694⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6782 u68 68),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z3177,(R Z7817 u58 58),Z3177,Z3177⟩,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨Z1038,Z6146,Z1038,Z1038⟩,⟨Z2285,Z7023,Z2285,Z2285⟩,Z3319,(R (R Z5327 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5546 u36 36) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1471,Z6416,Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z7287 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3799⟩,⟨⟨(R Z480 u12 12),(R Z5746 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1754,Z6596,Z1754,Z1754⟩,⟨(R u113 Z2940 113),Z7650,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4401 u90 90)⟩,⟨⟨(R u15 Z731 15),(R (R Z6028 u58 58) u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6876 u68 68),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z3217,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z1096,Z6188,Z1096,Z1096⟩,⟨Z2347,(R Z7106 u58 58),Z2347,Z2347⟩,Z3460,(R (R Z5353 u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z5573 u90 90),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1504,Z6456,Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R Z7394 u58 58),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3881⟩,⟨⟨(R u79 Z555 79),(R Z5777 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1814,(R Z6664 u116 116),Z1814,Z1814⟩,⟨Z3018,Z7725,Z3018,Z3018⟩,(R Z4486 u106 106)⟩,⟨⟨(R u15 Z768 15),Z6064,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2137,(R Z6916 u58 58),Z2137,Z2137⟩,(R u127 Z3248 127),(R Z5113 u90 90)⟩,⟨⟨Z1277,Z6226,Z1277,Z1277⟩,⟨(R u38 Z2365 38),(R Z7167 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3553,(R (R Z5378 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5421 u36 36) u87 87) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1355,(R Z6282 u116 116),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7227,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3619⟩,⟨⟨(R u72 Z284 72),(R (R Z5635 u106 106) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6516,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R (R Z7487 u58 58) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R (R Z4254 u86 86) u87 87)⟩,⟨⟨(R u79 Z656 79),(R Z5954 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z6714 u68 68),Z1923,Z1923⟩,⟨(R Z3119 u116 116),Z7764,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4580 u36 36) u120 120)⟩,⟨⟨(R Z941 u20 20),Z6108,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2238,(R Z6991 u58 58),Z2238,Z2238⟩,(R u63 Z3269 63),(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5525 u90 90) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1407,Z6334,Z1407,Z1407⟩,⟨(R u113 Z2526 113),Z7260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3735⟩,⟨⟨(R u65 Z434 65),(R (R Z5716 u36 36) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6562,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z7627 u116 116),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z706,(R Z5996 u68 68),Z706,Z706⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z6817 u58 58) u68 68),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z3200 u58 58),(R Z7842 u58 58),(R Z3200 u58 58),(R Z3200 u58 58)⟩,Z4692⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z6158 u116 116),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R Z2289 u106 106),(R (R Z7035 u58 58) u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3327,(R (R (R Z5333 u86 86) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5550 u36 36) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1490,Z6430,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z7291 u58 58) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3858⟩,⟨⟨(R u76 Z486 76),(R Z5762 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1762 u106 106),Z6610,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z7686 u58 58) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4416 u90 90)⟩,⟨⟨(R u79 Z747 79),Z6036,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,(R (R Z6883 u58 58) u68 68),Z2084,Z2084⟩,Z3221,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R Z1153 u24 24),Z6196,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2351,(R Z7125 u116 116),Z2351,Z2351⟩,Z3493,(R Z5362 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5581 u90 90) u120 120),Z194,Z194⟩,⟨Z1508,Z6464,Z1508,Z1508⟩,⟨(R u113 Z2633 113),(R Z7422 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3903⟩,⟨⟨(R u76 Z595 76),(R Z5785 u36 36),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6674,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z3025 63),(R Z7729 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4510⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6072,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,Z6937,Z2143,Z2143⟩,(R u127 Z3252 127),(R Z5127 u96 96)⟩,⟨⟨(R Z1286 u90 90),Z6236,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2378,(R (R Z7171 u58 58) u116 116),Z2378,Z2378⟩,Z3574,(R (R Z5390 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5432 u87 87) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1366,(R Z6290 u58 58),Z1366,Z1366⟩,⟨Z2492,Z7243,Z2492,Z2492⟩,Z3637⟩,⟨⟨(R u15 Z317 15),(R (R Z5653 u36 36) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6528,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7583,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4262 u86 86)⟩,⟨⟨Z669,(R Z5964 u68 68),Z669,Z669⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6731 u68 68),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u63 Z3128 63),(R Z7768 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4624 u106 106)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6126,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2243,Z6999,Z2243,Z2243⟩,(R u63 Z3273 63),(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5535 u90 90) u96 96) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1429 84),(R Z6346 u58 58),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2530 113),Z7268,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3759⟩,⟨⟨(R u65 Z446 65),(R (R Z5733 u96 96) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7632 u58 58),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4330 u36 36) u87 87)⟩,⟨⟨Z717,(R Z6008 u68 68),Z717,Z717⟩,⟨(R u38 Z1944 38),(R Z6843 u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3208,(R (R Z7852 u58 58) u116 116),Z3208,Z3208⟩,Z4708⟩,⟨⟨Z1082,(R Z6166 u58 58),Z1082,Z1082⟩,⟨Z2319,Z7048,Z2319,Z2319⟩,Z3357,(R (R Z5338 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5562 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1495,(R Z6438 u116 116),Z1495,Z1495⟩,⟨(R u49 Z2551 49),(R Z7331 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3864⟩,⟨⟨(R u15 Z524 15),(R Z5766 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1788 u36 36),(R Z6620 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2992,Z7695,Z2992,Z2992⟩,Z4456⟩,⟨⟨(R u79 Z751 79),Z6044,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,Z6902,Z2107,Z2107⟩,Z3225,(R Z5087 u86 86)⟩,⟨⟨Z1238,Z6204,Z1238,Z1238⟩,⟨Z2355,Z7135,Z2355,Z2355⟩,Z3500,(R (R Z5369 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5587 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1512,Z6488,Z1512,Z1512⟩,⟨(R Z2669 u20 20),Z7435,(R Z2669 u20 20),(R Z2669 u20 20)⟩,(R Z4134 u90 90)⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z5818 u106 106),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6686 u58 58),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z3063 127),Z7736,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6084,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2151,Z6944,Z2151,Z2151⟩,(R u127 Z3256 127),(R (R Z5138 u36 36) u96 96)⟩,⟨⟨Z1291,Z6248,Z1291,Z1291⟩,⟨(R (R Z2396 u102 102) u106 106),Z7190,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3585,(R (R Z5399 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5510 u90 90) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1389,Z6306,Z1389,Z1389⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7247 u58 58),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3644⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z5660 u96 96) u120 120),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6536,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R Z7587 u58 58),Z2768,Z2768⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨Z688,(R Z5978 u68 68),Z688,Z688⟩,⟨(R u38 Z1932 38),(R Z6759 u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3153 127),(R Z7807 u58 58),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4648⟩,⟨⟨Z1025,Z6134,Z1025,Z1025⟩,⟨Z2273,Z7011,Z2273,Z2273⟩,(R u127 Z3296 127),Z5188⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5540 u90 90) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1452,Z6408,Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z7282 u58 58),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3767⟩,⟨⟨(R u65 Z452 65),(R (R Z5737 u96 96) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,Z6586,Z1712,Z1712⟩,⟨(R u40 Z2871 40),Z7641,(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4368 u87 87)⟩,⟨⟨(R Z721 u80 80),(R (R Z6018 u68 68) u116 116),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z2025 u104 104),(R Z6861 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3213,(R Z4724 u120 120)⟩,⟨⟨Z1086,Z6174,Z1086,Z1086⟩,⟨Z2342,Z7071,Z2342,Z2342⟩,Z3418,(R (R Z5342 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5567 u90 90) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1500,(R Z6448 u58 58),Z1500,Z1500⟩,⟨(R u113 Z2575 113),Z7368,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3874⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5771 u36 36) u106 106) u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1800,(R Z6628 u58 58),Z1800,Z1800⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7711 u58 58),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4474 u36 36)⟩,⟨⟨(R u79 Z755 79),Z6056,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2131 u106 106),Z6912,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3229,(R (R Z5105 u36 36) u90 90)⟩,⟨⟨Z1256,Z6216,Z1256,Z1256⟩,⟨Z2360,Z7158,Z2360,Z2360⟩,Z3528,(R (R Z5374 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5601 u96 96) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1516,Z6496,Z1516,Z1516⟩,⟨Z2700,(R Z7441 u116 116),Z2700,Z2700⟩,Z4160⟩,⟨⟨(R u15 Z621 15),(R (R Z5840 u106 106) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1874 38),(R Z6700 u58 58),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z3092 u58 58),Z7746,(R Z3092 u58 58),(R Z3092 u58 58)⟩,(R Z4560 u36 36)⟩,⟨⟨(R Z885 u20 20),(R Z6092 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2191,Z6980,Z2191,Z2191⟩,(R u127 Z3260 127),(R (R Z5145 u96 96) u120 120)⟩,⟨⟨Z1299,Z6256,Z1299,Z1299⟩,⟨(R (R Z2400 u102 102) u106 106),Z7197,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3596,(R Z5404 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5415 u86 86) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1311 u58 58),Z6274,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7216,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3616⟩,⟨⟨Z247,(R Z5615 u36 36),Z247,Z247⟩,⟨Z1525,Z6510,Z1525,Z1525⟩,⟨(R u113 Z2731 113),Z7484,(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u79 Z646 79),Z5864,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1919 u102 102),(R Z6710 u58 58),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3107,(R Z7760 u116 116),Z3107,Z3107⟩,(R Z4574 u36 36)⟩,⟨⟨Z917,Z6102,Z917,Z917⟩,⟨Z2224,Z6988,Z2224,Z2224⟩,(R u63 Z3266 63),(R Z5153 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5517 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1395,Z6320,Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R Z7254 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3718⟩,⟨⟨(R u1 Z414 1),(R (R Z5713 u36 36) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1630 u24 24),Z6556,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7607,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,(R Z4294 u86 86)⟩,⟨⟨Z695,(R Z5990 u68 68),Z695,Z695⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6791 u68 68),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z3197,(R Z7836 u58 58),Z3197,Z3197⟩,(R Z4672 u106 106)⟩,⟨⟨Z1048,Z6150,Z1048,Z1048⟩,⟨(R u76 Z2286 76),Z7027,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3320,(R (R Z5328 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5547 u36 36) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1478,Z6418,Z1478,Z1478⟩,⟨(R u113 Z2540 113),Z7288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3800⟩,⟨⟨(R Z481 u12 12),(R (R Z5747 u96 96) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6598 u58 58),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2943 113),(R Z7651 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4404 u90 90)⟩,⟨⟨(R u15 Z732 15),Z6030,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z2038 40),(R (R Z6877 u58 58) u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3218,(R Z5076 u86 86)⟩,⟨⟨(R Z1100 u24 24),Z6190,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2348,(R Z7117 u58 58),Z2348,Z2348⟩,Z3465,(R (R Z5356 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5577 u90 90),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1505,Z6458,Z1505,Z1505⟩,⟨(R u49 Z2598 49),(R (R Z7396 u58 58) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3882⟩,⟨⟨(R u79 Z556 79),(R Z5779 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1815,Z6666,Z1815,Z1815⟩,⟨(R u63 Z3019 63),(R Z7726 u58 58),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4498⟩,⟨⟨Z811,Z6066,Z811,Z811⟩,⟨Z2138,(R Z6931 u58 58),Z2138,Z2138⟩,(R u127 Z3249 127),(R Z5114 u90 90)⟩,⟨⟨(R Z1282 u90 90),Z6228,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2366 38),Z7168,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3563,(R (R (R Z5379 u36 36) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5424 u87 87) u90 90) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1356,(R Z6284 u116 116),Z1356,Z1356⟩,⟨Z2454,Z7233,Z2454,Z2454⟩,Z3620⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5636 u106 106),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6518,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R Z7488 u58 58),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4258 u86 86) u90 90)⟩,⟨⟨(R u79 Z657 79),(R Z5956 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6716 u68 68),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R Z3122 u116 116),(R Z7765 u58 58),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4584 u36 36)⟩,⟨⟨(R Z969 u87 87),Z6110,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2240,Z6993,Z2240,Z2240⟩,(R u63 Z3270 63),Z5167⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5529 u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6336,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u113 Z2527 113),Z7263,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3739⟩,⟨⟨(R u65 Z437 65),(R (R Z5725 u96 96) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6564,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,Z7628,Z2806,Z2806⟩,(R Z4310 u86 86)⟩,⟨⟨Z714,(R Z5998 u68 68),Z714,Z714⟩,⟨(R u38 Z1941 38),(R Z6824 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3201,(R Z7845 u58 58),Z3201,Z3201⟩,Z4696⟩,⟨⟨(R Z1074 u86 86),(R Z6160 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2295,(R Z7036 u58 58),Z2295,Z2295⟩,Z3351,(R (R Z5334 u86 86) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5559 u90 90) u106 106),Z88,Z88⟩,⟨Z1492,Z6432,Z1492,Z1492⟩,⟨(R u49 Z2545 49),(R Z7292 u58 58),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3860⟩,⟨⟨(R u76 Z496 76),(R Z5763 u36 36),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6612,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2955 113),(R Z7687 u58 58),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4418 u90 90)⟩,⟨⟨(R u79 Z748 79),Z6038,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2086,Z6884,Z2086,Z2086⟩,Z3222,(R Z5082 u86 86)⟩,⟨⟨(R Z1154 u24 24),Z6198,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2352,Z7126,Z2352,Z2352⟩,Z3495,(R (R (R Z5363 u36 36) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5582 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1509,Z6472,Z1509,Z1509⟩,⟨(R u113 Z2634 113),Z7423,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R Z3911 u86 86)⟩,⟨⟨(R u76 Z601 76),(R (R Z5786 u36 36) u120 120),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6676,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z3037 63),(R Z7730 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4524 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6078,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,Z6941,Z2145,Z2145⟩,(R u127 Z3253 127),(R Z5128 u36 36)⟩,⟨⟨Z1287,Z6242,Z1287,Z1287⟩,⟨Z2384,(R Z7172 u58 58),Z2384,Z2384⟩,Z3575,(R Z5393 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5436 u87 87) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1369,(R Z6292 u58 58),Z1369,Z1369⟩,⟨(R Z2501 u104 104),Z7244,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3639⟩,⟨⟨(R u15 Z320 15),(R (R Z5656 u96 96) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6530 u58 58),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z7584,Z2750,Z2750⟩,(R Z4263 u86 86)⟩,⟨⟨Z671,(R Z5966 u68 68),Z671,Z671⟩,⟨(R u38 Z1929 38),(R (R Z6747 u58 58) u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z3137 63),(R Z7793 u58 58),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4636⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z6128,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2245,(R Z7000 u58 58),Z2245,Z2245⟩,(R u63 Z3274 63),Z5183⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5536 u90 90) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z1430 76),(R Z6348 u58 58),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2531 113),Z7270,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3762⟩,⟨⟨(R u65 Z447 65),(R (R Z5734 u96 96) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),Z7633,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4338 u87 87)⟩,⟨⟨(R Z718 u80 80),(R Z6012 u68 68),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u40 Z1978 40),(R Z6844 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3209,(R Z4712 u120 120)⟩,⟨⟨Z1083,(R Z6168 u58 58),Z1083,Z1083⟩,⟨Z2326,Z7049,Z2326,Z2326⟩,Z3359,(R (R Z5339 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5563 u90 90) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1496,Z6442,Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z7351,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3866⟩,⟨⟨(R u15 Z531 15),(R (R Z5768 u36 36) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1789 u36 36),Z6622,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3002,(R Z7696 u58 58),Z3002,Z3002⟩,Z4466⟩,⟨⟨(R u79 Z752 79),Z6050,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2108,Z6906,Z2108,Z2108⟩,Z3226,(R Z5102 u90 90)⟩,⟨⟨Z1241,Z6210,Z1241,Z1241⟩,⟨(R u38 Z2357 38),(R Z7136 u58 58),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3505,(R (R (R Z5370 u86 86) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5591 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1513,(R Z6490 u58 58),Z1513,Z1513⟩,⟨(R (R Z2670 u20 20) u36 36),Z7438,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z4140⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R Z5832 u120 120),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6692 u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z3068,Z7742,Z3068,Z3068⟩,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6086,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2154,(R Z6945 u58 58),Z2154,Z2154⟩,(R u127 Z3257 127),(R Z5140 u96 96)⟩,⟨⟨Z1293,Z6250,Z1293,Z1293⟩,⟨(R Z2397 u106 106),Z7191,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3589,(R (R (R Z5400 u86 86) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5511 u36 36) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1390,Z6308,Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z7249,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3651⟩,⟨⟨(R u79 Z344 79),(R Z5662 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6538,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2769 38),Z7592,(R u38 Z2769 38),(R u38 Z2769 38)⟩,(R (R Z4274 u36 36) u86 86)⟩,⟨⟨Z689,(R Z5980 u68 68),Z689,Z689⟩,⟨(R u38 Z1933 38),(R Z6762 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3154 127),Z7808,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4654 u106 106)⟩,⟨⟨Z1027,Z6136,Z1027,Z1027⟩,⟨(R u76 Z2275 76),Z7012,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R Z3316 u96 96) u120 120),(R (R (R Z5313 u86 86) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5541 u90 90) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1465,Z6410,Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z7283,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3773⟩,⟨⟨Z455,(R (R Z5740 u96 96) u120 120),Z455,Z455⟩,⟨(R u38 Z1729 38),Z6588,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u40 Z2876 40),(R Z7642 u58 58),(R u40 Z2876 40),(R u40 Z2876 40)⟩,(R Z4374 u90 90)⟩,⟨⟨(R u15 Z726 15),(R Z6022 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2027 u104 104),(R Z6869 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3214,(R Z4726 u120 120)⟩,⟨⟨Z1093,Z6182,Z1093,Z1093⟩,⟨Z2343,(R Z7081 u58 58),Z2343,Z2343⟩,Z3420,(R (R Z5345 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5568 u90 90) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1501,Z6450,Z1501,Z1501⟩,⟨(R u113 Z2576 113),Z7375,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3875⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5772 u36 36) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1809,Z6654,Z1809,Z1809⟩,⟨(R (R Z3015 u90 90) u106 106),Z7721,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4476 u36 36)⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z6058,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R Z2133 u106 106),Z6913,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3232 63),(R (R Z5108 u90 90) u106 106)⟩,⟨⟨Z1257,Z6218,Z1257,Z1257⟩,⟨Z2361,(R Z7162 u58 58),Z2361,Z2361⟩,Z3531,(R (R (R Z5375 u36 36) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5604 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1517,Z6498,Z1517,Z1517⟩,⟨(R u49 Z2706 49),Z7442,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4168⟩,⟨⟨(R u15 Z622 15),(R Z5843 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1879 38),(R Z6702 u116 116),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3093 u58 58),Z7755,(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R (R Z4562 u36 36) u106 106)⟩,⟨⟨(R Z887 u20 20),Z6094,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2212,(R Z6981 u58 58),Z2212,Z2212⟩,(R u127 Z3261 127),(R Z5147 u96 96)⟩,⟨⟨Z1300,Z6258,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7198,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3602,(R Z5406 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5416 u86 86) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1341,Z6276,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7222,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3617⟩,⟨⟨(R u38 Z267 38),(R Z5625 u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1536,Z6512,Z1536,Z1536⟩,⟨(R u113 Z2732 113),(R Z7485 u58 58),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4186⟩,⟨⟨(R u79 Z647 79),Z5868,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1920 u102 102),(R Z6712 u58 58),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3113,Z7761,Z3113,Z3113⟩,(R Z4576 u36 36)⟩,⟨⟨Z934,Z6104,Z934,Z934⟩,⟨Z2236,(R Z6989 u116 116),Z2236,Z2236⟩,(R u63 Z3267 63),(R (R Z5154 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5521 u90 90) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1398,Z6326,Z1398,Z1398⟩,⟨(R u49 Z2524 49),Z7255,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1631 u24 24),(R Z6558 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z7622 u58 58),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,(R Z4298 u86 86)⟩,⟨⟨Z702,(R Z5992 u68 68),Z702,Z702⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6807 u68 68),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R Z3198 u58 58),(R Z7839 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩,Z4680⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z6154,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u76 Z2287 76),Z7032,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3324,(R (R (R Z5329 u86 86) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1479,Z6426,Z1479,Z1479⟩,⟨Z2541,(R Z7289 u58 58),Z2541,Z2541⟩,Z3823⟩,⟨⟨(R Z483 u12 12),(R Z5748 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6600 u58 58),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2946 113),(R Z7677 u58 58),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4406 u90 90)⟩,⟨⟨(R u15 Z737 15),Z6032,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R (R Z6880 u58 58) u68 68),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,Z3219,(R (R Z5077 u86 86) u96 96)⟩,⟨⟨Z1141,Z6192,Z1141,Z1141⟩,⟨Z2349,Z7123,Z2349,Z2349⟩,Z3488,(R Z5358 u86 86)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R Z5578 u90 90) u120 120),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1506,Z6460,Z1506,Z1506⟩,⟨(R u49 Z2610 49),(R Z7397 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3885⟩,⟨⟨(R u79 Z557 79),(R (R Z5783 u36 36) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,(R Z6670 u58 58),Z1817,Z1817⟩,⟨(R u63 Z3023 63),(R Z7727 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4502 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6068,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2140,Z6935,Z2140,Z2140⟩,(R u127 Z3250 127),(R Z5117 u36 36)⟩,⟨⟨(R Z1283 u90 90),(R Z6230 u58 58),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2368 38),(R Z7169 u58 58),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3566,(R (R Z5380 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5427 u87 87) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1363,Z6286,Z1363,Z1363⟩,⟨(R u40 Z2465 40),Z7236,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3632⟩,⟨⟨Z300,Z5646,Z300,Z300⟩,⟨(R (R Z1550 u86 86) u96 96),Z6520,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),Z7567,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R u79 Z658 79),(R Z5960 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z6729 u68 68),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z3124,(R Z7766 u116 116),Z3124,Z3124⟩,(R Z4588 u36 36)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z6118,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2241,Z6996,Z2241,Z2241⟩,(R u63 Z3271 63),(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5530 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z6338 u116 116),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u113 Z2528 113),(R Z7264 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3756⟩,⟨⟨(R u65 Z440 65),(R Z5728 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6566 u58 58),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7629 u58 58),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4314 u87 87) u90 90)⟩,⟨⟨Z715,(R Z6000 u68 68),Z715,Z715⟩,⟨(R u38 Z1942 38),(R Z6834 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z3202 u58 58),(R Z7848 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩,(R Z4700 u120 120)⟩,⟨⟨(R Z1075 u87 87),Z6162,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2300,Z7043,Z2300,Z2300⟩,Z3352,(R (R Z5336 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5560 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1493,Z6434,Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z7296,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3861⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5764 u36 36),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1765,Z6616,Z1765,Z1765⟩,⟨(R u113 Z2956 113),Z7689,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4423⟩,⟨⟨(R u79 Z749 79),Z6040,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2089,(R Z6898 u116 116),Z2089,Z2089⟩,Z3223,(R Z5084 u86 86)⟩,⟨⟨Z1235,Z6200,Z1235,Z1235⟩,⟨(R u38 Z2353 38),(R Z7127 u58 58),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3496,(R (R (R Z5366 u86 86) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5584 u90 90) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1510,Z6480,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z7432,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3927⟩,⟨⟨(R u76 Z607 76),(R (R Z5787 u36 36) u120 120),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6682,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z3051 127),(R (R Z7731 u58 58) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6080,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2147,Z6942,Z2147,Z2147⟩,(R u127 Z3254 127),(R Z5135 u120 120)⟩,⟨⟨Z1289,Z6244,Z1289,Z1289⟩,⟨Z2390,Z7177,Z2390,Z2390⟩,Z3578,(R (R Z5394 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5447 u87 87) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,Z6298,Z1382,Z1382⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7245 u116 116),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3641⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5658 u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6532 u58 58),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R Z7585 u116 116),Z2753,Z2753⟩,(R Z4266 u86 86)⟩,⟨⟨Z676,(R Z5968 u68 68),Z676,Z676⟩,⟨(R u38 Z1930 38),(R Z6749 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3139 63),(R Z7796 u58 58),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4640 u120 120)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z6130,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2248,Z7007,Z2248,Z2248⟩,(R u127 Z3291 127),(R Z5184 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5538 u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6404,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u113 Z2532 113),Z7278,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3763⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7635,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4354 u87 87)⟩,⟨⟨(R Z719 u80 80),(R Z6014 u68 68),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2015,(R (R Z6847 u58 58) u68 68),Z2015,Z2015⟩,Z3211,Z4716⟩,⟨⟨Z1084,Z6170,Z1084,Z1084⟩,⟨Z2328,(R Z7052 u58 58),Z2328,Z2328⟩,Z3413,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5564 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1497,Z6444,Z1497,Z1497⟩,⟨(R u113 Z2573 113),Z7360,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3868⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5769 u36 36) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1796,Z6624,Z1796,Z1796⟩,⟨(R Z3012 u106 106),Z7708,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4468⟩,⟨⟨(R u79 Z753 79),Z6052,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2109,Z6907,Z2109,Z2109⟩,Z3227,(R Z5103 u90 90)⟩,⟨⟨Z1247,Z6212,Z1247,Z1247⟩,⟨Z2358,(R Z7144 u58 58),Z2358,Z2358⟩,Z3517,(R (R Z5371 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5597,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1514,(R Z6492 u58 58),Z1514,Z1514⟩,⟨(R (R Z2671 u20 20) u36 36),Z7439,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z4142⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R Z5835 u120 120),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨Z1871,Z6696,Z1871,Z1871⟩,⟨Z3071,Z7743,Z3071,Z3071⟩,(R Z4550 u96 96)⟩,⟨⟨Z864,Z6088,Z864,Z864⟩,⟨(R Z2162 u58 58),(R Z6970 u58 58),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u127 Z3258 127),(R (R Z5141 u96 96) u106 106)⟩,⟨⟨Z1294,Z6252,Z1294,Z1294⟩,⟨(R Z2398 u102 102),Z7192,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3591,(R (R Z5401 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5514 u90 90) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1392,Z6310,Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z7251,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3697⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5669 u36 36) u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1627 u24 24),Z6540,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u38 Z2773 38),Z7595,(R u38 Z2773 38),(R u38 Z2773 38)⟩,(R (R Z4276 u36 36) u86 86)⟩,⟨⟨Z690,(R Z5984 u68 68),Z690,Z690⟩,⟨(R u38 Z1934 38),(R (R Z6763 u58 58) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3165 127),(R Z7811 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4658 u106 106)⟩,⟨⟨Z1032,Z6138,Z1032,Z1032⟩,⟨(R u76 Z2277 76),Z7014,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3317,(R (R Z5314 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5543 u36 36) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1469,Z6412,Z1469,Z1469⟩,⟨(R u113 Z2536 113),(R Z7284 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3774⟩,⟨⟨Z459,(R Z5743 u96 96),Z459,Z459⟩,⟨(R u38 Z1730 38),(R Z6590 u116 116),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2912,Z7647,Z2912,Z2912⟩,(R (R Z4384 u36 36) u90 90)⟩,⟨⟨(R u15 Z727 15),(R Z6024 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2028 u104 104),(R (R Z6873 u58 58) u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3215,(R Z4728 u120 120)⟩,⟨⟨Z1094,Z6184,Z1094,Z1094⟩,⟨Z2344,Z7102,Z2344,Z2344⟩,Z3452,(R Z5348 u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z5569 u90 90) u106 106) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1502,Z6452,Z1502,Z1502⟩,⟨(R u113 Z2577 113),(R Z7387 u58 58),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3876⟩,⟨⟨(R u79 Z550 79),(R Z5775 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1812,Z6656,Z1812,Z1812⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7722 u58 58),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4482⟩,⟨⟨(R u15 Z761 15),Z6060,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2134 u106 106),(R Z6914 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3237 63),(R Z5111 u90 90)⟩,⟨⟨Z1259,Z6220,Z1259,Z1259⟩,⟨(R u38 Z2363 38),Z7163,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3536,(R (R Z5376 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5605 u96 96) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1518,Z6500,Z1518,Z1518⟩,⟨(R u49 Z2707 49),(R Z7443 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4174⟩,⟨⟨(R u15 Z630 15),(R (R Z5844 u106 106) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1887,(R Z6704 u116 116),Z1887,Z1887⟩,⟨(R Z3094 u58 58),Z7757,(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R (R Z4564 u36 36) u106 106)⟩,⟨⟨(R Z888 u20 20),Z6096,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2217,Z6982,Z2217,Z2217⟩,(R u127 Z3263 127),(R Z5149 u36 36)⟩,⟨⟨Z1302,Z6260,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7199 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3613,(R Z5410 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18680 ok18680)
