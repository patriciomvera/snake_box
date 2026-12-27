import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s26042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158389325852) (lf 57349) (lf 57349)) (node (lf 129753983303820) (lf 7822203205952626606120) (lf 129753983303820) (lf 129753983303820)) (node (lf 1098999269653250196) (lf 97867675353126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905641238713)) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 66524279119913) (lf 8265069181109560524844) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101304993) (lf 103365233573926) (lf 15101304993) (lf 15101304993)) (lf 3293443)) (node (node (lf 1499287) (lf 7084306408210998558736) (lf 1499287) (lf 1499287)) (node (lf 1153027620096901280) (lf 1080983764853276724) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16175145189) (lf 8707709980683172020280) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 417827) (lf 783720896249823260) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 107761535320076) (lf 131405532717255) (lf 131405532717255)) (lf 16175194349) (lf 3391869))) (node (node (node (lf 1597579) (lf 1080971124227833896) (lf 1597579) (lf 1597579)) (node (lf 30240126951443) (lf 7896044225443127574568) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120967253) (lf 1622086) (lf 8120967253) (lf 8120967253)) (lf 16846119099)) (node (node (lf 94567463469188) (lf 1116999922454822970) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916399648923) (lf 954858784151732270) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 108863999754296) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 1946378259) (lf 9150359758868735950864) (lf 1946378259) (lf 1946378259)) (node (lf 1026937276495052932) (lf 9150512904345811009594) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 7748542341442337062972) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 127005338427527) (lf 1080959575597105180) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438002440724053245970) (lf 7453331359479384997900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880275) (lf 89619861569552))) (node (node (node (lf 122887) (lf 1080971124496269356) (lf 122887) (lf 122887)) (node (lf 64325524299827) (lf 8855392010868080934952) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126020867820241098) (lf 103366441533496) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1007727)) (node (node (lf 1187857) (lf 1080977171206242382) (lf 1187857) (lf 1187857)) (node (lf 35738222026797) (lf 7896161322331974303790) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676933) (lf 120959433146436) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 85837127663781805736280084) (lf 1116971880478572560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15570878660) (lf 8855446067257749012544) (lf 15570878660) (lf 15570878660)) (node (lf 132507057873069) (lf 8707809066472044118084) (lf 132507057873069) (lf 132507057873069)) (lf 3440993)) (node (node (lf 127555698237606) (lf 963875879145439260) (lf 127555698237606) (lf 127555698237606)) (node (lf 5704933397) (lf 8707809035685718540300) (lf 5704933397) (lf 5704933397)) (lf 136905641205973) (lf 954870333050617872))) (node (node (node (lf 145138219270148) (lf 107214866432052) (lf 145138219270148) (lf 145138219270148)) (node (lf 100617327796375) (lf 864785690750517292) (lf 100617327796375) (lf 100617327796375)) (node (lf 794717) (lf 127556637229126) (lf 794717) (lf 794717)) (lf 8658034753)) (node (node (lf 14161436819) (lf 1117015865977405536) (lf 14161436819) (lf 14161436819)) (node (lf 4094009373) (lf 1116994970222805044) (lf 4094009373) (lf 4094009373)) (node (lf 16577781959) (lf 7453313365971596410930) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 1318945) (lf 8855391997673941401616) (lf 1318945) (lf 1318945)) (node (lf 7315480589) (lf 91268860657676) (lf 7315480589) (lf 7315480589)) (node (lf 16175194343) (lf 8707908158857985982556) (lf 16175194343) (lf 16175194343)) (lf 3441009)) (node (node (lf 8633913991695816810658) (lf 1117024657037197340) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 111060607123476) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247) (lf 107214061027356)))) (node (node (node (node (lf 286739) (lf 774711505823563816) (lf 286739) (lf 286739)) (node (lf 1360147563759878158) (lf 837761893560385576) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 5839052823) (lf 111061815083046) (lf 5839052823) (lf 5839052823)) (lf 1153058410315284664)) (node (node (lf 1140957189) (lf 1116999922186387510) (lf 1140957189) (lf 1140957189)) (node (lf 12416639145) (lf 8855392013067104190508) (lf 12416639145) (lf 12416639145)) (node (lf 942115) (lf 6936777503711955402790) (lf 942115) (lf 942115)) (lf 3211529)) (node (node (lf 12282159239) (lf 8043537100045640073232) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 8707746009480191049784) (lf 136905372803241) (lf 136905372803241)) (lf 3211591)) (node (node (lf 1368103) (lf 864785690750451740) (lf 1368103) (lf 1368103)) (node (lf 1695889) (lf 120955675049996) (lf 1695889) (lf 1695889)) (lf 17248952557) (lf 3539325))) (node (node (node (lf 1089541) (lf 94568939159596) (lf 1089541) (lf 1089541)) (node (lf 92487031319405306755432466) (lf 9150422822457658785832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 1900648) (lf 51133398278219) (lf 51133398278219)) (lf 7852630077)) (node (node (lf 5301739535) (lf 981890282822516800) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393243) (lf 1116988373152989230) (lf 138001394393243) (lf 138001394393243)) (node (lf 8929278100447367282850) (lf 127555697705016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 12550627475) (lf 8264925050528321617936) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 8855446063959214129210) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 9002920938456868274236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342675)) (node (node (lf 8486285992611741450374) (lf 116553870114844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211795902611) (lf 7453367388276404027404) (lf 118211795902611) (lf 118211795902611)) (lf 16309182643) (lf 878296495001272336))) (node (node (node (lf 2617368583) (lf 837765199141748782) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299797) (lf 9150548923247225389096) (lf 64325524299797) (lf 64325524299797)) (node (lf 1126020317460381850) (lf 107764756545596) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105583)) (node (node (lf 87970662170764) (lf 1008922877850550356) (lf 87970662170764) (lf 87970662170764)) (node (lf 33539064438813) (lf 8855401021365870575662) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 111063962566726) (lf 7047274567) (lf 7047274567)) (lf 3408175)) (node (node (lf 270363) (lf 8855256889685120040976) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 9150666037728258162766) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080994218402152620) (lf 9003002007648207601732) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539297)) (node (node (lf 32438747504683) (lf 1116998268757737500) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 8707908114877520871436) (lf 64327135158341) (lf 64327135158341)) (lf 1117027414004498644) (lf 981891930814890000))) (node (node (node (lf 2885787659) (lf 116559171977268) (lf 2885787659) (lf 2885787659)) (node (lf 1107986675685277846) (lf 1080958476085526572) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241820701) (lf 120959835799626) (lf 6241820701) (lf 6241820701)) (lf 17249018097)) (node (node (lf 29139004465157) (lf 783705503086903312) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685099180) (lf 1008911876090232884) (lf 12685099180) (lf 12685099180)) (node (lf 1908841) (lf 8560181060790966075442) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 4362346513) (lf 783718697226534940) (lf 4362346513) (lf 4362346513)) (node (lf 7315628045) (lf 107761535320076) (lf 7315628045) (lf 7315628045)) (lf 16040943791) (lf 3539313)) (node (node (lf 1417261) (lf 6862963506918730334248) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 7231970434992514236436) (lf 121510330785941) (lf 121510330785941)) (lf 9150697582724241866934) (lf 107214597963804)))) (node (node (node (node (lf 1204357) (lf 864783498371137576) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 1008898681950601256) (lf 131403384971407) (lf 131403384971407)) (node (lf 135254360342726) (lf 134151559610406) (lf 135254360342726) (lf 135254360342726)) (lf 2056315)) (node (node (lf 1946263557) (lf 927848738104918074) (lf 1946263557) (lf 1946263557)) (node (lf 136902151184553) (lf 9150548925446248644652) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990885) (lf 9002857875967457067046) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 12416458901) (lf 6420241635954756255760) (lf 12416458901) (lf 12416458901)) (node (lf 1614019) (lf 8855392018564662329398) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 7305793462074738245692) (lf 7315742795) (lf 7315742795)) (lf 3391821)) (node (node (lf 56628540203047) (lf 981879282806915100) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974497) (lf 6789203536828359393292) (lf 1974497) (lf 1974497)) (lf 7986913395) (lf 3506559))) (node (node (node (lf 1409392645) (lf 927836092177694764) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 8265006128515753967656) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 103366038880306) (lf 121510733439179) (lf 121510733439179)) (lf 14020102023849557459004)) (node (node (lf 11745239183) (lf 1080969474624847936) (lf 11745239183) (lf 11745239183)) (node (lf 138001260044443) (lf 8264979110216524578862) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258181) (lf 108864268189756) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 14698373275) (lf 837748699420852240) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 9150512907644345892928) (lf 15503909063) (lf 15503909063)) (node (lf 7315742765) (lf 9003056046445689634876) (lf 7315742765) (lf 7315742765)) (lf 3359067)) (node (node (lf 3825541159) (lf 136347495333916) (lf 3825541159) (lf 3825541159)) (node (lf 133605092909203) (lf 8707745985290935238668) (lf 133605092909203) (lf 133605092909203)) (lf 8121131109) (lf 878301992559493136))) (node (node (node (lf 11208417415) (lf 963865988708352046) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 129754989428796) (lf 53332555816989) (lf 53332555816989)) (lf 140754267586798)) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 35738221977629) (lf 864791188308672564) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 120960372670546) (lf 7986798631) (lf 7986798631)) (lf 3227955)) (node (node (lf 1288047087359016974) (lf 8855274904083629555728) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1053955576127045770) (lf 8855419056655101018196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 8707773038774536716358) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 102816082665643) (lf 1008922871206674460) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852499029) (lf 103364025614356) (lf 7852499029) (lf 7852499029)) (lf 8121147479) (lf 1080971122617221136))) (node (node (node (lf 11476770955) (lf 119859854393396) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558581) (lf 8855256905078282829868) (lf 35737953558581) (lf 35737953558581)) (node (lf 123160135155924) (lf 129756465823826) (lf 123160135155924) (lf 123160135155924)) (lf 17248952513)) (node (node (lf 14295408787) (lf 864770297587531792) (lf 14295408787) (lf 14295408787)) (node (lf 1441222253865304120) (lf 1117005965339246644) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 13282196222757368004648) (lf 9002920932959310135346) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408193)) (node (node (lf 1581217) (lf 864783491727163420) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 120955675049996) (lf 1695823) (lf 1695823)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 59927477723149) (lf 7895981175048344272936) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 8117450179329202356244) (lf 134705007206597) (lf 134705007206597)) (lf 8121131065) (lf 107215269134364)))) (node (node (node (node (lf 1204359) (lf 981877088682983464) (lf 1204359) (lf 1204359)) (node (lf 130853629116558) (lf 8264961092519480180776) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108003719927611542) (lf 1458226) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846315739)) (node (node (lf 774698310208405636) (lf 1008908582051905594) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 108863597101106) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 12349259924) (lf 7600833256674315042832) (lf 12349259924) (lf 12349259924)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 8560172059089269456956) (lf 16846266603) (lf 16846266603)) (lf 3408207)) (node (node (lf 127005338443943) (lf 837765192095219740) (lf 127005338443943) (lf 127005338443943)) (node (lf 131956429406352) (lf 7453313345080875483148) (lf 131956429406352) (lf 131956429406352)) (lf 16577896691) (lf 102265520676922))) (node (node (node (lf 13221601413) (lf 1008900885470511148) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376418857106) (lf 8265069178910537269288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139035) (lf 115460666966066) (lf 138003542139035) (lf 138003542139035)) (lf 14020102020550485573692)) (node (node (lf 11745222791) (lf 963883583041880142) (lf 11745222791) (lf 11745222791)) (node (lf 1126003273486385306) (lf 8855301942174068244526) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15906709733) (lf 129754989428796) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 51129237020685) (lf 963849490866274320) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630405) (lf 9150539929242110165056) (lf 1630405) (lf 1630405)) (node (lf 7584194605) (lf 7748542345840383574084) (lf 7584194605) (lf 7584194605)) (lf 3539291)) (node (node (lf 128105521160359) (lf 1080966172666970140) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 9002902897670079692812) (lf 1744981) (lf 1744981)) (lf 7852564533) (lf 878307490117713936))) (node (node (node (lf 2751602695) (lf 1116988376039227438) (lf 2751602695) (lf 2751602695)) (node (lf 101717107957927) (lf 7822203208151649861676) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 127556503011396) (lf 6241869853) (lf 6241869853)) (lf 1056865)) (node (node (lf 12013723795) (lf 1008926176385433690) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 927843783054671924) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 1269911) (lf 8265006115321614434320) (lf 1269911) (lf 1269911)) (node (lf 7315480645) (lf 8855446081551400173658) (lf 7315480645) (lf 7315480645)) (node (lf 7449960527) (lf 8707854105766852788298) (lf 7449960527) (lf 7449960527)) (lf 3309929)) (node (node (lf 129205167038635) (lf 1080981565829988380) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852433429) (lf 129752305074196) (lf 7852433429) (lf 7852433429)) (lf 16712130791) (lf 107213658325020))) (node (node (node (lf 11476885643) (lf 131954482479156) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 7896071249239915102252) (lf 66524816023607) (lf 66524816023607)) (node (lf 15034196180) (lf 129757942218856) (lf 15034196180) (lf 15034196180)) (lf 3187075)) (node (node (lf 3691175955) (lf 6420223621556246741008) (lf 3691175955) (lf 3691175955)) (node (lf 106115557171361) (lf 981902372551442484) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175145191) (lf 8560280139982768406578) (lf 16175145191) (lf 16175145191)) (lf 3522881)) (node (node (lf 15101075617) (lf 981877083783626780) (lf 15101075617) (lf 15101075617)) (node (lf 13893198023) (lf 93467883945996) (lf 13893198023) (lf 13893198023)) (lf 1657395039200723052) (lf 3506553)) (node (node (lf 130303739125901) (lf 9150359772062875484200) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269653364932) (lf 9003001981259928535060) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775554745) (lf 117660831105052))))) (node (node (node (node (node (lf 90117) (lf 131952334995484) (lf 90117) (lf 90117)) (node (lf 1062952877763674252) (lf 8264925063722461151272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 101166210285606) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 15944059559947) (lf 981884785264377910) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023593) (lf 8855364991469339918380) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589652128) (lf 107763280150566) (lf 140752589652128) (lf 140752589652128)) (lf 3326211)) (node (node (lf 1761431) (lf 7600815242275805528080) (lf 1761431) (lf 1761431)) (node (lf 140750441906336) (lf 1080987063388209204) (lf 140750441906336) (lf 140750441906336)) (node (lf 16712016101) (lf 9002857885863061717048) (lf 16712016101) (lf 16712016101)) (lf 3293509)) (node (node (lf 1368227) (lf 94561490010140) (lf 1368227) (lf 1368227)) (node (lf 1071970524325265550) (lf 108861046964236) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16175194345) (lf 3416479))) (node (node (node (lf 1335443) (lf 1116985077504344104) (lf 1335443) (lf 1335443)) (node (lf 63225610018867) (lf 8043618178033072422952) (lf 63225610018867) (lf 63225610018867)) (node (lf 189122443133012) (lf 1654858) (lf 189122443133012) (lf 189122443133012)) (lf 1130536563082215610)) (node (node (lf 94567664820356) (lf 927847087293972544) (lf 94567664820356) (lf 94567664820356)) (node (lf 138001394393267) (lf 963865983540690990) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 111063023042616) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 3959660571) (lf 6862972500923845558288) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 8117477222917199183932) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 127005875298439) (lf 1116988373152940060) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020455122562727954) (lf 7748479264659274694668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880243) (lf 107212047613968))) (node (node (node (lf 188423) (lf 1116987276527599660) (lf 188423) (lf 188423)) (node (lf 64324987412501) (lf 9150539916047970631720) (lf 64324987412501) (lf 64324987412501)) (node (lf 990912328639266970) (lf 120958627840056) (lf 990912328639266970) (lf 990912328639266970)) (lf 1720445434587955310)) (node (node (lf 1224996691971784716) (lf 1117005970372755534) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026781) (lf 8265096203806836424750) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 127556503011396) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 85837127663781805736280076) (lf 7084369458605781860368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 9002956971651933814852) (lf 132507057823917) (lf 132507057823917)) (lf 3473761)) (node (node (lf 127555698237606) (lf 981890277923356700) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995625029) (lf 9002956940865608237068) (lf 51132995625029) (lf 51132995625029)) (lf 1117027414004498644) (lf 963859940119330832))) (node (node (node (lf 145138219352070) (lf 105564055535668) (lf 145138219352070) (lf 145138219352070)) (node (lf 135801968418983) (lf 954857684640104492) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 129755660517446) (lf 6510321693) (lf 6510321693)) (lf 8657969249)) (node (node (lf 7748434236364146507923) (lf 1117024662070427760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187757) (lf 927847081589604404) (lf 106115557187757) (lf 106115557187757)) (node (lf 16577781927) (lf 7305793456577180106802) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 2214830097) (lf 9150539902853831098384) (lf 2214830097) (lf 2214830097)) (node (lf 7315628101) (lf 93467883945996) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 9003056064037875679324) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 8633859947400709554314) (lf 6420241649148895789096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726246480931749908) (lf 120956211920916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577781975) (lf 10939170844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369915904040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1360147563759845390) (lf 864783491727261736) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 135804116164807) (lf 120957419880486) (lf 135804116164807) (lf 135804116164807)) (lf 1121531563521933496)) (node (node (lf 24740957921293) (lf 864793393975787578) (lf 24740957921293) (lf 24740957921293)) (node (lf 136901614297257) (lf 9150539918246993887276) (lf 136901614297257) (lf 136901614297257)) (node (lf 106994141370981130044981282) (lf 7231952430489609371686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 14429642887) (lf 8264898028930557345808) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 16175145129) (lf 8707773031077955321912) (lf 16175145129) (lf 16175145129)) (lf 3260743)) (node (node (lf 30239724216359) (lf 927836086473162780) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079631) (lf 127552744914956) (lf 16175079631) (lf 16175079631)) (lf 17248952553) (lf 3359103))) (node (node (node (lf 106501) (lf 819749701120606252) (lf 106501) (lf 106501)) (node (lf 102816619585683) (lf 7600923341861002149928) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696388745191374922) (lf 1933420) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 7852499005)) (node (node (lf 5301985295) (lf 981891934036115520) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 7822239238048180518958) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 129754720993336) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 14698111123) (lf 8855220860888101011472) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 9150666026733141884986) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 8560280145480326545468) (lf 1941613) (lf 1941613)) (lf 3424597)) (node (node (lf 8486322021408760414342) (lf 117653515960348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361361107) (lf 7748515293456293724172) (lf 133605361361107) (lf 133605361361107)) (lf 9224480056519836713138) (lf 89619861766160))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 4765048839) (lf 4765048839)) (node (lf 11363464596172608782356) (lf 8265123222106065813544) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1810525) (lf 111063291478076) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 3422724115) (lf 1080980471888609364) (lf 3422724115) (lf 3422724115)) (node (lf 4094124077) (lf 8855446057362144362542) (lf 4094124077) (lf 4094124077)) (node (lf 7047274535) (lf 120959835799626) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 221207) (lf 9150404794865009737744) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 8265105231896812109908) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302050988) (lf 8707908145663846449220) (lf 131957302050988) (lf 131957302050988)) (lf 3162467)) (node (node (lf 90068884532267570048622626) (lf 954876376337989660) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734814781461) (lf 9003074034455920082956) (lf 46734814781461) (lf 46734814781461)) (lf 134706416615636) (lf 1008895936393117712))) (node (node (node (lf 5033517067) (lf 116561319460916) (lf 5033517067) (lf 5033517067)) (node (lf 1107986675685179542) (lf 1116987273641361452) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 127556905664586) (lf 6241820701) (lf 6241820701)) (lf 17249018081)) (node (node (lf 46732801187861) (lf 79168327090192) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886450348) (lf 1080969471201902644) (lf 12886450348) (lf 12886450348)) (node (lf 66528037642281) (lf 9002902918560800620594) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 6509830161) (lf 92362466721820) (lf 6509830161) (lf 6509830161)) (node (lf 1495254456089526340) (lf 108861046964236) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 16040911055) (lf 3178869)) (node (node (lf 33538124898317) (lf 7084324435803647606824) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470319301) (lf 7748479269057321205780) (lf 134704470319301) (lf 134704470319301)) (lf 2039929) (lf 102265520603164)))) (node (node (node (node (lf 1335429) (lf 878307491728326696) (lf 1335429) (lf 1335429)) (node (lf 96218677297294) (lf 1080956277062271016) (lf 96218677297294) (lf 96218677297294)) (node (lf 118211594469526) (lf 1392682) (lf 118211594469526) (lf 118211594469526)) (lf 1007707)) (node (node (lf 3020136461) (lf 954870335869190202) (lf 3020136461) (lf 3020136461)) (node (lf 16711688377) (lf 8265123224305089069100) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 127554758180906) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 101165808402580) (lf 774698304234946576) (lf 101165808402580) (lf 101165808402580)) (node (lf 1630403) (lf 8855401025763917086774) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 7453367414664683094076) (lf 7315742763) (lf 7315742763)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 1008900880973791260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 7305712370893166362636) (lf 1843345) (lf 1843345)) (lf 7852679251) (lf 3539327))) (node (node (node (lf 4630618117) (lf 927848737165393964) (lf 4630618117) (lf 4630618117)) (node (lf 837769598262853778) (lf 8855301938875533361192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 107764085456946) (lf 138003542139091) (lf 138003542139091)) (lf 14020102023849557327932)) (node (node (lf 13892722831) (lf 1080971125838446656) (lf 13892722831) (lf 13892722831)) (node (lf 846779546229620890) (lf 8855274920576303972398) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7852630117) (lf 115461338054716) (lf 7852630117) (lf 7852630117)) (lf 3522847)) (node (node (lf 981886983751221386) (lf 864770297587728400) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14430036103) (lf 7896161332227578953792) (lf 14430036103) (lf 14430036103)) (node (lf 7584194661) (lf 7453376426261984362564) (lf 7584194661) (lf 7584194661)) (lf 3391835)) (node (node (lf 7046766631) (lf 1080963973643681820) (lf 7046766631) (lf 7046766631)) (node (lf 8929188018558074372242) (lf 9002893890470824935436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8121131093) (lf 837759150552727568))) (node (node (node (lf 13355901063) (lf 963877534318641198) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 9150593959243499175976) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 134153036005436) (lf 6241869909) (lf 6241869909)) (lf 2105473)) (node (node (lf 10403094675) (lf 1080981571400237142) (lf 10403094675) (lf 10403094675)) (node (lf 4362575925) (lf 963870381587218484) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 134154512400466) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 1319067) (lf 9150422809263519252496) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 8855446078252865290324) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 9002920943954426413126) (lf 7584211047) (lf 7584211047)) (lf 3178857)) (node (node (lf 96218878664843) (lf 1080980466318344220) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241820693) (lf 107762072190996) (lf 6241820693) (lf 6241820693)) (lf 8121147447) (lf 1116982327450206224))) (node (node (node (lf 13624254603) (lf 123156241842228) (lf 13624254603) (lf 13624254603)) (node (lf 31339772813353) (lf 9150404810258172526636) (lf 31339772813353) (lf 31339772813353)) (node (lf 123160135155924) (lf 127558113624156) (lf 123160135155924) (lf 123160135155924)) (lf 17248821441)) (node (node (lf 14295408773) (lf 1008885487810871312) (lf 14295408773) (lf 14295408773)) (node (lf 11806492703664571351072) (lf 963886874261880884) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 13282196226605860044840) (lf 8117513246216660074546) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3440961)) (node (node (lf 1843361) (lf 927833887449874460) (lf 1843361) (lf 1843361)) (node (lf 1504245711217672206) (lf 127552744914956) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1974385) (lf 3424633)) (node (node (lf 1351139265865949196) (lf 8043555127638289121320) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 121510330671253) (lf 9002893894868871446548) (lf 121510330671253) (lf 121510330671253)) (lf 8121032761) (lf 113260637044764)))) (node (node (node (node (lf 1597575) (lf 1008898686447255592) (lf 1597575) (lf 1597575)) (node (lf 1071952929991475342) (lf 8855256902879259574312) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510272597) (lf 1507384) (lf 6510272597) (lf 6510272597)) (lf 16846315707)) (node (node (lf 79174300680324) (lf 1008913531397734458) (lf 79174300680324) (lf 79174300680324)) (node (lf 11585104750433446281242) (lf 9150666019036560490540) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892547) (lf 129754318340146) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 12349341846) (lf 7895981161854204739600) (lf 12349341846) (lf 12349341846)) (node (lf 11953940565910645915652) (lf 8265006138411358617658) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 8707746011679214305340) (lf 15906726091) (lf 15906726091)) (lf 3457359)) (node (node (lf 127004935774343) (lf 864786790262095900) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728595) (lf 8117396131735627300876) (lf 1728595) (lf 1728595)) (lf 16846332147) (lf 107215269134371))) (node (node (node (lf 13221666949) (lf 1008900880973979692) (lf 13221666949) (lf 13221666949)) (node (lf 33538930286643) (lf 8855364989270316662824) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 120958225186866) (lf 138003407855819) (lf 138003407855819)) (lf 1056891)) (node (node (lf 13892706439) (lf 981897979403911246) (lf 13892706439) (lf 13892706439)) (node (lf 1126002723126591642) (lf 7822347324439237607470) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443580645) (lf 134153036005436) (lf 16443580645) (lf 16443580645)) (lf 3506473)) (node (node (lf 51131384569877) (lf 981863889644191760) (lf 51131384569877) (lf 51131384569877)) (node (lf 15637995717) (lf 8855401031261475225664) (lf 15637995717) (lf 15637995717)) (node (lf 7584194605) (lf 8117477227315245695044) (lf 7584194605) (lf 7584194605)) (lf 3318163)) (node (node (lf 12349415590) (lf 1116994970222805020) (lf 12349415590) (lf 12349415590)) (node (lf 6241820755) (lf 7748542315054057996300) (lf 6241820755) (lf 6241820755)) (lf 7852433461) (lf 927831143100301328))) (node (node (node (lf 2751602693) (lf 1116999921649516590) (lf 2751602693) (lf 2751602693)) (node (lf 135802102669491) (lf 8264925065921484406828) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 129755526299716) (lf 6510321749) (lf 6510321749)) (lf 1056833)) (node (node (lf 14161207443) (lf 1080983768276009050) (lf 14161207443) (lf 14161207443)) (node (lf 33538661785629) (lf 963872580610506804) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 134155988795496) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 1269903) (lf 8855301925681393827856) (lf 1269903) (lf 1269903)) (node (lf 5033730061) (lf 9150666044325327929434) (lf 5033730061) (lf 5033730061)) (node (lf 7449927759) (lf 9003074068540780544074) (lf 7449927759) (lf 7449927759)) (lf 3285391)) (node (node (lf 129204227498123) (lf 1008926169741606940) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045637) (lf 134150351650836) (lf 64327672045637) (lf 64327672045637)) (lf 16712130775) (lf 94568939094044))) (node (node (node (lf 13624369291) (lf 878304194132918326) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136297) (lf 8265006130714777223212) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 134155988795496) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 5838921751) (lf 756683905725431824) (lf 5838921751) (lf 5838921751)) (node (lf 141300197728441) (lf 1008923970718318644) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712016103) (lf 9003001997752602951730) (lf 16712016103) (lf 16712016103)) (lf 3547567)) (node (node (lf 1335331) (lf 1008898681950502940) (lf 1335331) (lf 1335331)) (node (lf 13893197967) (lf 97865930522636) (lf 13893197967) (lf 13893197967)) (lf 1657395039200723048) (lf 3187075)) (node (node (lf 130304812884109) (lf 783718697629237288) (lf 130304812884109) (lf 130304812884109)) (node (lf 990909030104334484) (lf 9003074038853966594068) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775456441) (lf 119857706909724))))) (node (node (node (node (node (lf 90119) (lf 131954482479132) (lf 90119) (lf 90119)) (node (lf 129754989961356) (lf 9150368779262130241576) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839151175) (lf 103365233573926) (lf 5839151175) (lf 5839151175)) (lf 1153058410315284712)) (node (node (lf 1140957195) (lf 981891933365026870) (lf 1140957195) (lf 1140957195)) (node (lf 106115288719529) (lf 7896161321232462676012) (lf 106115288719529) (lf 106115288719529)) (node (lf 843877) (lf 108862791794726) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 12282159251) (lf 7822176171160722800656) (lf 12282159251) (lf 12282159251)) (node (lf 140750441873568) (lf 1117015860944044084) (lf 140750441873568) (lf 140750441873568)) (node (lf 15638241449) (lf 7453367412465659838520) (lf 15638241449) (lf 15638241449)) (lf 3342661)) (node (node (lf 1400995) (lf 819749693805658140) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 111060070252556) (lf 1843407) (lf 1843407)) (lf 141303419347177) (lf 3441021))) (node (node (node (lf 1597587) (lf 1116999921246863400) (lf 1597587) (lf 1597587)) (node (lf 63225878470707) (lf 8264979106917989695528) (lf 63225878470707) (lf 63225878470707)) (node (lf 189124053827668) (lf 1720402) (lf 189124053827668) (lf 189124053827668)) (lf 8255348845)) (node (node (lf 1171471) (lf 927848738507571264) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 1008901980485484590) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 115461069619256) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 6107144219) (lf 7084333429808762830864) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 8855392020763685584954) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 8560199080687033729084) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 6715398561535624495238) (lf 102258474123292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 8560136003903971360780) (lf 120410953392339) (lf 120410953392339)) (lf 16846315731) (lf 756694357259911184))) (node (node (node (lf 319495) (lf 95668450787374) (lf 319495) (lf 319495)) (node (lf 64325524332597) (lf 8265105207707556298792) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126020867820241050) (lf 127555697705016) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105595)) (node (node (lf 9731956877) (lf 963886881576763476) (lf 9731956877) (lf 9731956877)) (node (lf 4362575931) (lf 8855392014166615818286) (lf 4362575931) (lf 4362575931)) (node (lf 1099008067021611204) (lf 129755526299716) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506477)) (node (node (lf 85837127663780156267462668) (lf 7822239221555506102288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6107553867) (lf 8265096221399022469198) (lf 6107553867) (lf 6107553867)) (node (lf 131957302051044) (lf 8560280149878373056580) (lf 131957302051044) (lf 131957302051044)) (lf 3490145)) (node (node (lf 15570763945) (lf 1008911876090232860) (lf 15570763945) (lf 15570763945)) (node (lf 64327672045651) (lf 8560280119092047478796) (lf 64327672045651) (lf 64327672045651)) (lf 136355885498596) (lf 963877532305375248))) (node (node (node (lf 145138219352068) (lf 107215269134388) (lf 145138219352068) (lf 145138219352068)) (node (lf 828762948696850582) (lf 963864884029063212) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 134153707094086) (lf 6510321693) (lf 6510321693)) (lf 8657969217)) (node (node (lf 1220629) (lf 756683904920027152) (lf 1220629) (lf 1220629)) (node (lf 105565801365676) (lf 954868679756480564) (lf 105565801365676) (lf 105565801365676)) (node (lf 15503777959) (lf 7748515314347014651954) (lf 15503777959) (lf 15503777959)) (lf 3440955)) (node (node (lf 4362346525) (lf 9150666003643397701648) (lf 4362346525) (lf 4362346525)) (node (lf 6241689613) (lf 1146892) (lf 6241689613) (lf 6241689613)) (lf 16175194287) (lf 3482023)) (node (node (lf 8633913990596238000266) (lf 774711498374479912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785989) (lf 127553281785876) (lf 121510330785989) (lf 121510330785989)) (lf 16577781943) (lf 13086654492)))) (node (node (node (node (lf 1106053) (lf 819747502097350696) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 954855485616848936) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 127554489745446) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186360)) (node (node (lf 1946296333) (lf 878307492936286266) (lf 1946296333) (lf 1946296333)) (node (lf 16711622839) (lf 8265105209906579554348) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 7453313359374526644262) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 14429905047) (lf 8855193839290336739344) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 8855364996966898057270) (lf 614467) (lf 614467)) (node (lf 16712016041) (lf 8707854095871248138296) (lf 16712016041) (lf 16712016041)) (lf 3342663)) (node (node (lf 56628003282983) (lf 954857684640038940) (lf 56628003282983) (lf 56628003282983)) (node (lf 15101190289) (lf 129751768203276) (lf 15101190289) (lf 15101190289)) (lf 1153054011731837160) (lf 3383707))) (node (node (node (lf 172037) (lf 837764099630121004) (lf 172037) (lf 172037)) (node (lf 133603213631667) (lf 7822284270745919422504) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696388745191374874) (lf 1998964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 7315628093)) (node (node (lf 9731956875) (lf 1008911880586788928) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109995) (lf 7084387489496965791790) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 134152767569976) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 12550627467) (lf 9150368766067990708240) (lf 12550627467) (lf 12550627467)) (node (lf 14430101703) (lf 8043708263219759530048) (lf 14430101703) (lf 14430101703)) (node (lf 7584194667) (lf 8707854098070271393852) (lf 7584194667) (lf 7584194667)) (lf 3178841)) (node (node (lf 8486322024707295297670) (lf 123151745187868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410819158163) (lf 8117450174931155845132) (lf 120410819158163) (lf 120410819158163)) (lf 2007157) (lf 107212047810576))) (node (node (node (lf 11208351879) (lf 878307492130979886) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950966136882) (lf 8855419032465845207080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510321755) (lf 120958896275516) (lf 6510321755) (lf 6510321755)) (lf 2056431)) (node (node (lf 5570207763) (lf 1117009268907638868) (lf 5570207763) (lf 5570207763)) (node (lf 4094124061) (lf 9150666020136072118318) (lf 4094124061) (lf 4094124061)) (node (lf 7449927751) (lf 127556905664586) (lf 7449927751) (lf 7449927751)) (lf 3506479)) (node (node (lf 221199) (lf 7822257235954015617040) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 8855401042256591503444) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307833233580) (lf 9003056050843736145988) (lf 130307833233580) (lf 130307833233580)) (lf 3195235)) (node (node (lf 90068884478223274941366282) (lf 963886874261880860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 1212436) (lf 64327135158293) (lf 64327135158293)) (lf 136355885383892) (lf 1008913528579162128))) (node (node (node (lf 9597722763) (lf 117660831105076) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 7084369473998944649260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761885) (lf 129755928952906) (lf 761885) (lf 761885)) (lf 17249018049)) (node (node (lf 10182981046450943836164) (lf 819734300642738192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 1116998268757737524) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 7748542335944778924082) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 6510092321) (lf 819747494782369820) (lf 6510092321) (lf 6510092321)) (node (lf 1495254456089526284) (lf 111060070252556) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16040911023) (lf 3309941)) (node (node (lf 59927477723179) (lf 7600833269868454576168) (lf 59927477723179) (lf 59927477723179)) (node (lf 117112149942421) (lf 9002857866071852417044) (lf 117112149942421) (lf 117112149942421)) (lf 8658034805) (lf 107214866432028)))) (node (node (node (node (lf 1597573) (lf 954870334661230632) (lf 1597573) (lf 1597573)) (node (lf 130853629149350) (lf 7084369471799921393704) (lf 130853629149350) (lf 130853629149350)) (node (lf 135254360342678) (lf 103365502009386) (lf 135254360342678) (lf 135254360342678)) (lf 1007675)) (node (node (lf 95117487743115) (lf 963877535123947578) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 8855419034664868462636) (lf 16711622825) (lf 16711622825)) (node (lf 1876131) (lf 103366038880306) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 10738647188) (lf 6862963493724590800912) (lf 10738647188) (lf 10738647188)) (node (lf 1663171) (lf 8855419040162426601526) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 7748515319844572790844) (lf 7181262891) (lf 7181262891)) (lf 3490125)) (node (node (lf 100617059377319) (lf 1080958476085461020) (lf 100617059377319) (lf 100617059377319)) (node (lf 1974417) (lf 7748434228663000907788) (lf 1974417) (lf 1974417)) (lf 7852679219) (lf 89619861889040))) (node (node (node (lf 4630683653) (lf 981879287706239020) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376620322978) (lf 9150449844055423057960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439131) (lf 108863597101106) (lf 121510733439131) (lf 121510733439131)) (lf 14020102023849020457020)) (node (node (lf 11745222795) (lf 1116998271643877440) (lf 11745222795) (lf 11745222795)) (node (lf 1126003273486450858) (lf 7822284274044454305838) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315693637) (lf 120958896275516) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 51129237069837) (lf 927820693310439440) (lf 51129237069837) (lf 51129237069837)) (node (lf 15503777927) (lf 8265096213702441074752) (lf 15503777927) (lf 15503777927)) (node (lf 7584194661) (lf 8707755023276515573828) (lf 7584194661) (lf 7584194661)) (lf 3473755)) (node (node (lf 7046897705) (lf 864793387331960860) (lf 7046897705) (lf 7046897705)) (node (lf 8929206032956583854226) (lf 7453376395475658784780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8121131061) (lf 878304191582781456))) (node (node (node (lf 13356032135) (lf 981880387217866798) (lf 13356032135) (lf 13356032135)) (node (lf 11437512781245968695318) (lf 9150666016837537234984) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 761947) (lf 111063828348996) (lf 761947) (lf 761947)) (lf 1056889)) (node (node (lf 12013707411) (lf 1117010368419266646) (lf 12013707411) (lf 12013707411)) (node (lf 35738221912093) (lf 1008906378532012084) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 129757136912476) (lf 16040927463) (lf 16040927463)) (lf 3375413)) (node (node (lf 1319063) (lf 7600923328666862616592) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 9150666041026793046100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 8707809069770579001418) (lf 7584211023) (lf 7584211023)) (lf 3211625)) (node (node (lf 129204361732267) (lf 1117009263874179100) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852433477) (lf 108861583835156) (lf 7852433477) (lf 7852433477)) (lf 7986667575) (lf 1116999919636250640))) (node (node (node (lf 11476787339) (lf 123158389325876) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 8264979109117012951084) (lf 66524279136309) (lf 66524279136309)) (node (lf 15034196186) (lf 129757136912476) (lf 15034196186) (lf 15034196186)) (lf 1157561459784024256)) (node (node (lf 116558232961156) (lf 1116971880478375952) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441222253865304096) (lf 1008922871206674484) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 13282196226605860028456) (lf 8560235103986494619698) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3473729)) (node (node (lf 12953329809) (lf 954855485616750620) (lf 12953329809) (lf 12953329809)) (node (lf 1504262753983479822) (lf 129751768203276) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 13577380161132323242088) (lf 3449251)) (node (node (lf 103915460059277) (lf 8264916056523206393896) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206549) (lf 8117513229723985657876) (lf 134705007206549) (lf 134705007206549)) (lf 113643749955258445950943288) (lf 113262784528412)))) (node (node (node (node (lf 1204363) (lf 1008913530189774888) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 1540156) (lf 8120885333) (lf 8120885333)) (lf 16846250203)) (node (node (lf 774698310208405636) (lf 1080966176089964602) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11585104750433446215706) (lf 837765192095268910) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892515) (lf 103366441533496) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 12349341844) (lf 8264916043329066860560) (lf 12349341844) (lf 12349341844)) (node (lf 15369674949) (lf 8855301948771138011194) (lf 15369674949) (lf 15369674949)) (node (lf 15906726059) (lf 9002893916859104002108) (lf 15906726059) (lf 15906726059)) (lf 3490127)) (node (node (lf 100617059360903) (lf 954858784151683100) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 8707691942095406694412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16443662547) (lf 105564055560256))) (node (node (node (lf 107762072780933) (lf 1008913530458210348) (lf 107762072780933) (lf 107762072780933)) (node (lf 64325255864371) (lf 7896161319033439420456) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 127555295051826) (lf 120410684874907) (lf 120410684874907)) (lf 1056879)) (node (node (lf 13892968591) (lf 1008919577168183374) (lf 13892968591) (lf 13892968591)) (node (lf 1548349) (lf 8265069182209072152622) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 111063828348996) (lf 15638241477) (lf 15638241477)) (lf 3162411)) (node (node (lf 51131384569869) (lf 1008885487811067920) (lf 51131384569869) (lf 51131384569869)) (node (lf 1908935) (lf 8855419045659984740416) (lf 1908935) (lf 1908935)) (node (lf 7315693613) (lf 8707773037675025088580) (lf 7315693613) (lf 7315693613)) (lf 3375457)) (node (node (lf 127555698237606) (lf 927847081589604380) (lf 127555698237606) (lf 127555698237606)) (node (lf 5704933445) (lf 8117477196528920117260) (lf 5704933445) (lf 5704933445)) (lf 112434528969722038816768052) (lf 927848735286345744))) (node (node (node (lf 145136608657412) (lf 107214597963828) (lf 145136608657412) (lf 145136608657412)) (node (lf 101717107859607) (lf 819749693805723692) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 134153572876356) (lf 6510321749) (lf 6510321749)) (lf 8658034801)) (node (node (lf 12013756563) (lf 1117012567442522202) (lf 12013756563) (lf 12013756563)) (node (lf 4094074925) (lf 1008908577555300404) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 134156257230956) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 1237135) (lf 9150449830861283524624) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 9150666047623862812768) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 9003002015344788996178) (lf 7449731119) (lf 7449731119)) (lf 3375473)) (node (node (lf 102816082649227) (lf 1080987063388209180) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 103364025614356) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743) (lf 107213926793244))) (node (node (node (lf 13624500363) (lf 864791194952532022) (lf 13624500363) (lf 13624500363)) (node (lf 35737953542185) (lf 8855301941074556616748) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585337444088905760) (lf 134156257230956) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3219847)) (node (node (lf 1237139) (lf 6715371526736136437776) (lf 1237139) (lf 1237139)) (node (lf 106115490054304) (lf 1080981565829988404) (lf 106115490054304) (lf 106115490054304)) (node (lf 15638257833) (lf 7231970454783723536440) (lf 15638257833) (lf 15638257833)) (lf 3178821)) (node (node (lf 319523) (lf 1080956277062172700) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 101164465455116) (lf 16040714439) (lf 16040714439)) (lf 1657395039200706664) (lf 3219847)) (node (node (lf 103365704237196) (lf 7084333443002902364200) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098999269653364884) (lf 93469628776486) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956283625) (lf 119859854393372))))) (node (node (node (node (node (lf 155655) (lf 136352529055772) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 819747494782468136) (lf 1433647) (lf 1433647)) (node (lf 7986667603) (lf 107763280150566) (lf 7986667603) (lf 7986667603)) (lf 9445854497302812360888)) (node (node (lf 15944059559941) (lf 1008913531129298998) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953526455) (lf 8265096202707324796972) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 120957419880486) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 14429642899) (lf 7895963147455695224848) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 1117024657037197364) (lf 1597507) (lf 1597507)) (node (lf 16712081641) (lf 8117450199120411656248) (lf 16712081641) (lf 16712081641)) (lf 3162439)) (node (node (lf 1466531) (lf 837764092583575580) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 115458116829196) (lf 1974479) (lf 1974479)) (lf 16175177961) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 783720904101576748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 8855274917277769089064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 1802332) (lf 1794139) (lf 1794139)) (lf 7852630109)) (node (node (lf 3154255887) (lf 954870336271843392) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393259) (lf 1080959575597154350) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 120958627840056) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 6107389979) (lf 7822203192758487072784) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 8855401027962940342330) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 8707773033276978577468) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 8486322024707362447522) (lf 105557411659804) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 7305793435686459179020) (lf 133605092925651) (lf 133605092925651)) (lf 16846315699) (lf 774708755769425936))) (node (node (node (lf 581639) (lf 819750800632234030) (lf 581639) (lf 581639)) (node (lf 64325255864341) (lf 8855401018067335692328) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020867820175514) (lf 134152767569976) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105591)) (node (node (lf 10805715085) (lf 981901280086278228) (lf 10805715085) (lf 10805715085)) (node (lf 4094124085) (lf 9150539919346505515054) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 134153572876356) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 85837127663781805736230924) (lf 7896026197850478526480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5302214667) (lf 9150566958536455831630) (lf 5302214667) (lf 5302214667)) (node (lf 1080994218402152620) (lf 8707854102468317904964) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3514795)) (node (node (lf 1400875) (lf 1080969471201902620) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 8707854071681992327180) (lf 51132995624981) (lf 51132995624981)) (lf 136355885498580) (lf 981874338628845584))) (node (node (node (lf 1138699) (lf 113262784528436) (lf 1138699) (lf 1138699)) (node (lf 1107986675685277862) (lf 1008900880973856812) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761941) (lf 115462277578826) (lf 761941) (lf 761941)) (lf 8657838145)) (node (node (lf 29139004465171) (lf 774698303697944592) (lf 29139004465171) (lf 29139004465171)) (node (lf 12886450362) (lf 963875879145439284) (lf 12886450362) (lf 12886450362)) (node (lf 9076870068535266164902) (lf 7453376416366379712562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473723)) (node (node (lf 6509830173) (lf 774711497837576220) (lf 6509830173) (lf 6509830173)) (node (lf 7315431437) (lf 103363488743436) (lf 7315431437) (lf 7315431437)) (lf 16040943823) (lf 3506545)) (node (node (lf 8633913991695749628042) (lf 6715389554328785485864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206611) (lf 134150351650836) (lf 134705007206611) (lf 134705007206611)) (lf 16577650871) (lf 100066497314844)))) (node (node (node (node (lf 1138821) (lf 837761900606865448) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 963862685005807656) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 129753513033766) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410180968632)) (node (node (lf 3020038157) (lf 927843788759089210) (lf 3020038157) (lf 3020038157)) (node (lf 12953526441) (lf 8855401020266358947884) (lf 12953526441) (lf 12953526441)) (node (lf 1925349) (lf 8117396146029278461990) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 12416376981) (lf 9150341744470226436112) (lf 12416376981) (lf 12416376981)) (node (lf 680003) (lf 8265096208204882935862) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 9003074058645175894072) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375437)) (node (node (lf 30239724199943) (lf 963864884028997660) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174932113) (lf 134149814779916) (lf 16174932113) (lf 16174932113)) (lf 1990771) (lf 3408255))) (node (node (node (lf 565253) (lf 864785697394393132) (lf 565253) (lf 565253)) (node (lf 133602945163411) (lf 7896071247040891846696) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765696388745191309338) (lf 101167015591986) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 14020102023849557459036)) (node (node (lf 9731956871) (lf 1008913531800387648) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109979) (lf 7822257252446690033710) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 107764756545596) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 14698111115) (lf 819734300642934800) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 8855365002464456196160) (lf 13893165191) (lf 13893165191)) (node (lf 7584194667) (lf 9003002003250161090620) (lf 7584194667) (lf 7584194667)) (lf 3277145)) (node (node (lf 1384489) (lf 131948911951900) (lf 1384489) (lf 1384489)) (node (lf 120410953375891) (lf 8560172032700990390284) (lf 120410953375891) (lf 120410953375891)) (lf 7852679221) (lf 819744752043212816))) (node (node (node (lf 13355835527) (lf 927848737299611694) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 9150566937645734903848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321755) (lf 127555966140476) (lf 6510321755) (lf 6510321755)) (lf 2023663)) (node (node (lf 5570453523) (lf 981902379597906006) (lf 5570453523) (lf 5570453523)) (node (lf 35738221977645) (lf 837769590141796404) (lf 35738221977645) (lf 35738221977645)) (node (lf 7986798663) (lf 134153975529546) (lf 7986798663) (lf 7986798663)) (lf 3162419)) (node (node (lf 188431) (lf 7896044212248988041232) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 8265123246295321624660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302001836) (lf 9003074065242245660740) (lf 131957302001836) (lf 131957302001836)) (lf 3309923)) (node (node (lf 90068884532266470469812234) (lf 981901273039798300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241820741) (lf 97866467393556) (lf 6241820741) (lf 6241820741)) (lf 2023543) (lf 1080953530431176720))) (node (node (node (lf 10403029131) (lf 119857706909748) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 8264961094718503436332) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 127557442535506) (lf 123709890978005) (lf 123709890978005)) (lf 17248952545)) (node (node (lf 10182981059645083369476) (lf 837748699420655632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441187618913452064) (lf 1080977167783411764) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 13282160193960349040680) (lf 8560199075189475590194) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375425)) (node (node (lf 1319057) (lf 837761893560287260) (lf 1319057) (lf 1319057)) (node (lf 1495254456089477132) (lf 115458116829196) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 16040714415) (lf 3252619)) (node (node (lf 59926403964941) (lf 7822194198753371848744) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470319253) (lf 7748515297854340235284) (lf 134704470319253) (lf 134704470319253)) (lf 8121131113) (lf 105564055535644)))) (node (node (node (node (lf 1138823) (lf 963862690173468712) (lf 1138823) (lf 1138823)) (node (lf 130853629149326) (lf 7896026211044618059816) (lf 130853629149326) (lf 130853629149326)) (node (lf 135254360244374) (lf 107763548586026) (lf 135254360244374) (lf 135254360244374)) (lf 8255135803)) (node (node (lf 95117487743109) (lf 981891933633462330) (lf 95117487743109) (lf 95117487743109)) (node (lf 1116998273120780456) (lf 8855446056262632734764) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 107764085456946) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 101165808402580) (lf 7084324422609508073488) (lf 101165808402580) (lf 101165808402580)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 8117450201319434911804) (lf 16040960235) (lf 16040960235)) (lf 3359055)) (node (node (lf 96218610196615) (lf 1116987273641295900) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079569) (lf 7231952416195958210572) (lf 16175079569) (lf 16175079569)) (lf 7718199347) (lf 94568939282476))) (node (node (node (lf 10000375941) (lf 1008900880973791267) (lf 10000375941) (lf 10000375941)) (node (lf 1089971177395601554) (lf 7822347321140702724136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 111062620389426) (lf 121510733373595) (lf 121510733373595)) (lf 14020074998952721350716)) (node (node (lf 13892706443) (lf 1116999922857476160) (lf 13892706443) (lf 13892706443)) (node (lf 1126003273486450842) (lf 8265006131814288850990) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852564549) (lf 127555966140476) (lf 7852564549) (lf 7852564549)) (lf 3309863)) (node (node (lf 33537050976269) (lf 954842291477315600) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 8855392024062220468288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 925805) (lf 9002902928456405270596) (lf 925805) (lf 925805)) (lf 3490139)) (node (node (lf 1333122668064743462) (lf 1008908577555300380) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8929206034056095482002) (lf 8707754992490189996044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528305913909) (lf 864780748316999696))) (node (node (node (lf 891803995751956615) (lf 1008913530592428078) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11437512781245968597014) (lf 783720896652492844) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6241869853) (lf 115461874925636) (lf 6241869853) (lf 6241869853)) (lf 1056881)) (node (node (lf 14161191059) (lf 1008926174237950042) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 864793387331960884) (lf 4362575917) (lf 4362575917)) (node (lf 16577798375) (lf 134155183489116) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 1319055) (lf 8043645186436697161744) (lf 1319055) (lf 1319055)) (node (lf 6241738821) (lf 9150666042126304673878) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 9002956974950468698186) (lf 7584210991) (lf 7584210991)) (lf 3260777)) (node (node (lf 102815948431499) (lf 981902372551442460) (lf 102815948431499) (lf 102815948431499)) (node (lf 5704818709) (lf 127553281785876) (lf 5704818709) (lf 5704818709)) (lf 16712130803) (lf 92369915805724))) (node (node (node (lf 13624270987) (lf 131952334995508) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 8855274919476792344620) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832845012) (lf 134155183489116) (lf 14832845012) (lf 14832845012)) (lf 3162371)) (node (node (lf 1237015) (lf 6346436645261274316816) (lf 1237015) (lf 1237015)) (node (lf 1441222253865271328) (lf 1080980466318344244) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 136905372803303) (lf 9002956961756329164850) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 15100813457) (lf 963862685005709340) (lf 15100813457) (lf 15100813457)) (node (lf 1504262753983447054) (lf 134149814779916) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 1657386792662171752) (lf 3473785)) (node (node (lf 130304812884139) (lf 8855211866882985787432) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470204565) (lf 9002956945263654748180) (lf 134704470204565) (lf 134704470204565)) (lf 136905775554793) (lf 116561319460892)))) (node (node (node (node (lf 1335435) (lf 1080956280485314600) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 7084387486198430908456) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967255) (lf 1605700) (lf 8120967255) (lf 8120967255)) (lf 16846250171)) (node (node (lf 94567664820362) (lf 1080971125435793466) (lf 94567664820362) (lf 94567664820362)) (node (lf 103916399648939) (lf 864786790262145070) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 107764488110136) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 1269787) (lf 8855211853688846254096) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 9150449853951027707962) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 7453376421863937851452) (lf 16040943819) (lf 16040943819)) (lf 3539279)) (node (node (lf 127005875364007) (lf 1008901980485435420) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 7305757406889440149516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443662515) (lf 131952334995523))) (node (node (node (lf 1105927) (lf 1080958479508570156) (lf 1105927) (lf 1105927)) (node (lf 33538661834773) (lf 8265096200508301541416) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855771) (lf 134152364916786) (lf 138003407855771) (lf 138003407855771)) (lf 1007735)) (node (node (lf 7600842263877932630150) (lf 1008919579315667022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222026805) (lf 9150512897748741242926) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 115461874925636) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 85837127537679366701088780) (lf 1080943082922737680) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1908933) (lf 9150566950839874437184) (lf 1908933) (lf 1908933)) (node (lf 892973) (lf 8117513256112264724548) (lf 892973) (lf 892973)) (lf 3408225)) (node (node (lf 15570641062) (lf 954868679756480540) (lf 15570641062) (lf 15570641062)) (node (lf 7852433491) (lf 8707773006888699510796) (lf 7852433491) (lf 7852433491)) (lf 136905641320661) (lf 954852740864573456))) (node (node (node (lf 1188972292932157444) (lf 102265520603188) (lf 1188972292932157444) (lf 1188972292932157444)) (node (lf 135802102669479) (lf 837764092583641132) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 120959567364166) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785)) (node (node (lf 14161240211) (lf 1080987068958376032) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 1080966172666970164) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 7231952437086679138354) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 87971266216078) (lf 8265096187314162008080) (lf 87971266216078) (lf 87971266216078)) (node (lf 6241738765) (lf 81373255860236) (lf 6241738765) (lf 6241738765)) (node (lf 16175194347) (lf 9003056058540317540434) (lf 16175194347) (lf 16175194347)) (lf 3408241)) (node (node (lf 6862972516324592599178) (lf 1117015860944044060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 107762072190996) (lf 64327672045589) (lf 64327672045589)) (lf 16577880279) (lf 95668450738204))) (node (node (node (lf 7453250302387237781643) (lf 954870335600754742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023605) (lf 9150449846254446313516) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821469) (lf 97867675353126) (lf 17248821469) (lf 17248821469)) (lf 3285391)) (node (node (lf 1237127) (lf 6862945479326081286160) (lf 1237127) (lf 1237127)) (node (lf 140750441906360) (lf 1008926169741606964) (lf 140750441906360) (lf 140750441906360)) (node (lf 136905372803301) (lf 8560136028093227171896) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 352291) (lf 1116985074618007580) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 103363488743436) (lf 13893165199) (lf 13893165199)) (lf 132507192107241) (lf 3375485)) (node (node (lf 129754989961386) (lf 7600842277067709333544) (lf 129754989961386) (lf 129754989961386)) (node (lf 1098995421161226388) (lf 1359910) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303956283577) (lf 123156241842204))))))
set_option maxRecDepth 524288 in
private def p26042 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0a398c78d0e611c5e3c687168dc31e3437046d98f1a1b62397c75b0e5d1d2e3bd874a8cef1dec33b47218ef61c82321c7930c851d463c786428e9f1e44321474d8f16190a245c74d09151d2e3a5848a8d671d4424546b18e9e122a0a8c6b102a11abe35781508d571acc0a846838d560542005c68300151a06340800a8cf719ec00546778cee002a351c16708fa1cfc3c186a3024605043c086150c661cf43c686e104860a6a73dc03b07e60c821d1c30f074535a61eb8d689cbb0c4472e4e7982f22eb26b6c3111ad938c60c28e309c570c5c715422f89ca08ba73bc16b1bd936ce3338db280d714540354ddb862a376a6f0c5a91bc136f618a8dbc9b37061c6cd4dcb862a372a3bec30b0ef9077e0c281de83c706140f141e1830a0782190c31106410d5618a8354869f0c541a7434d862a0d326bdc1871af506ae0c181aa834f060c0d341ad830606b20f2c18503c908ce0c38232846f061c11b43b7862e0eda0d2c183034935e605a8d78846b061c11a4239830e08e20f3c18503cd0cde189833686a30c541a84353862a0d4a1dac3170769395e1898e569ca30a347284da7830e369a6c8c1831b211dbe01d876e9ceb12ec2e24e73834a06ac26f82169ce335f40d584db068139be06b80f48d5b1ab40a84e6d81ae36147048ddc9cd700d418d4e698976143c733c4990b89399608181148db71dd436d476b8ed6089a731c5650b1939860658dfe8edb05c4181469d8d3a1db272fc04d1caa06a272ec4c10641396e0b9811a9cb301541a04e5780aa139419b4e55817202d4013431b86120c6a729c49b003606a2728c5dd1c9f0404134413797c632d409b8b88985f04b46174e4d877e0f641ea8bee87670c5c1d94e4b820638da724c1650586391e09181409c8b0f3469f4e4382ce1d240a086a98df61aa2522c421083a2912720c5610abe12a271fc10104c91dce3ba87729c7b136c2874e3b97f235241e58d5c9bff0c2401a80ef1bfe0c6a1d9c5a9076538e618b831107fd38de2f18331082d38d66638be70796334a719c173022d0ece07083b29c630c5429384a89c5f05cc2414e2d8a2601a424581cd0ea21b0e37686c29c57035c1da4e2989c6137c3284e2783a20ad2113c181044d38960f88b649c470c5c06b83b29c430c5c1d94e1f8992011c27880611c3b1d64345c73b0d15386e080826a9c33060c26d81a69c2f029c1054e158caa16d43194e13842a38462b6856909512efe0bf8069039d2ec61a0837d066d2eb6339830497532ea45d88bad06b22f1a5d8cba9177e0d5c5d84e0f89620c6a5dfc35d17532efc5de83631751383632586450c19382e32b86329c13040c20a4e078b36167c15d4d4786be0d6c6a34e0582a6056408a406b82fe01ac0e747038e761c0a701c15302b2046a34ec73b0d39380625f85c49bff1c1434fc6ed0d3d37f624b84990c4535f62728d7c9bf703ac0a04df98ce605e41804df78ce605e41814df58aae029c1044df38af237c63c087830ebd37be2ab85390af137b6331847c9bd705d41814de98b2a0f6406580ef044e1b3e36786989bcf17ec30186509bcb0f640774de380d60732367c77b0d9d047662d84b318b9046608c81550239378607083b69bbf0174307c60f0dfd3776189804f017a0cda117c2591af904160138105045e09a26edc073069d37663318db51b7e375e37786c78f1a1b1a6eac47d027e374e39f8dd18f061a8a6e7c1711b9b040c08d47078e0e1c5a051c51f0ae1027e04f800f014506a60c181a89b9701cc1a84d7d830635f26e4c52306a20d3400f86190951371e25d86010a1d37160a680c29b8704942174dc18aae15ea6dfc5570316082a6dec07306a536ee30c83ab088936e60b68db31b6f11f437b87458e8e1d126dac2771b6705b417b4db1806e36140134daf820205c4143811a9b5b187c2af86509b5718843284da989f618126d3c5a901c208da6d2c0b11b4705d4064477d89a6012c195468982de046a307c77d0d11182e30786470c151a6e33c86fc8cff1c0433f869b01d93686152815e9b3f179c08682689b3b16142bf86509b37169c31082389b33179c08684149b2f054439987830d5917de2fb85fd0ca136562b282189b2701c404c4d8b862a362a6c8c4db0372097402881aa9b1f04446c6c10f02bd362e293807d06a1361606980d102bd1dae367877b0ed51ad62788d850d6936262b783829b0f0d746134d73830e35ca35cccc106ba32f2342c6850d711c1e3c6875c8cf319e43834d858ef61d4a389c7650e251dbe188876e8d7b1dec35e47558206057a392c67f0e4919f633e87548e1319f4384476f89860fdc19046bf8ede1afa6c1c4cb09e136063a186938eca1a4a2a7c1070216009a2a5c54f091e152a082c109020a009a6bfc0ff01fa009a6bec055035535ee06a82369af319242e6c1d3042d171e2e684910b8d2c2e585827f04e209f450e4b0b9af22c2c1398a349af309d41408a149aef2d9461581ef182535ce06a859f046d342e080811a9a0b35cc68583671a0935ce1b0835b1a11311e0c18499045a06b211dc23b188e35cc6294c2f8c8a075c15c423b985e091411d8c3e9aeb306c1228c2c9ae708f46184c47988230be6238241185d35c6026805102bd35be1448101023135b601c83209ad700dc07a4d69877a0f3c5fa4d6783da304a6b2c16d05e5) (q (ReplayFast.packedGroup 6 0x3d562d384449ea7192c6cd82688e371c6c3a14f4981f63d227a8c7670af13d3e06a82329e9b043420b4f4b9d1618ca7a4c5d5043e095436fc6df0c853a3632c8e8c9e8f395410c4f45862e0c542214f43817a08627a0c5d504a93cfe08d811901e635fa79ec65702c614e40458e709e773b340a14f398d4e1ba2767c1230c2a3b3c0a14def8e8619046f74d93806e364a351c4650d453cde0818e2c94d70b8c5354f3583a23a4e05e8e928243039c0904f33831213a40e14f3180723972797cdd102853c466bf811a9e1b123c24f85c89da71ccc39f4e4d850e37e2583c2f5160b050c576c6a70ded2aa605480c294d73c440e8830302a6055c78649b18c9a3b5a4a0c94114d60e5c5828e4d15e22bb40b689b1128229ac1cb8b051c9a2aa4578c6711bd529ae4d88b071e5e2bb4332894114d60e3457885550a6e0b647694f2f94d639346fb4eb5838e0a76091829c94d72c1475a8b07160a26c45358aa995da118c16c8e8694d725044d8866308c611f439f87430eb61d8c0ba8e4d0606192429b85790c8215542ab863515e22aa416682e1016629aa796c103082d0a76166829c84c3098411b46af8d261aba38cc7330e313cae5c48b8106ae2e12794c3450e2e0dd2793c5df0ca13c961a28f238aba0dd2790c61b056e168e2d186509e3f19c41814f1d8aba082278dc54b171932f678d836506be32f278dccc106b6332a78ac61f05713bbe29b8ae1814e155c738494195c226c44a08eef160e0e2c5788941015239346fb8aed136202340b180c30d261bd4761c2d91d853bbe0468f1508da3bba78ace4d1bee0b645764eef9c9a37dc576866502c63b6c65a814d08fe3bba570c9b1160a118c4a0808d02c63c545708f151c9a3c66338876c9dc7058c78982cd1dc52b86576866708fa1d0c3498f17155215940b1866708fa1d0c3498f1715523a1c06182d505860294535ca6b1dae2b8278bc0a701853c564d88b0512822c1c2318e770e861d8c349873f1ba2198c046853702c63714061857905c20b3405280a70aa229ac5708ed715513c4e232865908f93c460e886450c920ae40ad8ed69e1f1d0c3b1873d0d8e155c6e081b31c2d3c3676b8f0b8c9a0ae214ec61505393c2632d8f0785ea18d4782c75b0de13c0e0e4829c9e031c743a74eff8ce63b4277ec16d1d0d3bee1d28e089df3084c10c856903c93bde0a68eda9deb1b1c3474ef383aa14a2778c0ab06ed3bbe75986f70d4e05940468143089638ba754c4651d513bb63388ed09dd718842244ed182e23b42090c12102813aa60b3808b1cee3aa43a1814d0d26030a774c54309513b9e04b8095004d3b962248447074a11e2089c15702ba044a771c12308ca059c39f8dd1011a050a770c16f01913b7e0538eda9dbb00dc04d4edb85ea3ab40614ed98aae3b4a76bc1d1042d3b566d382ba9da73acc74f85789d7714dc32b846d024a184c1a286351d7610ba768c28f06093b3e31a8ecd8d521e22765c1431d8b1a940614e4d9d8a2c147268aed02da0af42308e86824f049c2174ec982ae39fe0ae81149c9b39fc4a08e4d13613a36746847c9c9b3b14582816b0cb20af4232847d0e7e1d0c6e886931b8a022c7264dc59b8a050a73fc3951cfd3b1e26d81a89d8b0e4473f4ec38cb60bd2760c55506e93afe09284591d7b184c2174ebb8dda1e1a754c1671d5139367268a6a9d7304c431084468afb0a740e382168aef15f431e85769d6f059c23e4eb382ca3ac273fcb071cfe2c1433182bd0a6e1184759847d1d6b059c4d84eb38e7e1d0c3ad87631d5d3ac633282f49cff39fc4d84eaf8c6a19042bc4ead8d2a1bda755c0b1042d3aa673b8dd302853a1e3338e869d4f040408b4ea58ec615ea751c07301413a860a18dd308f93a7e37c87689d3b02c40644e9b8aaa15ea74cc47d1d2f1d143b34e958aca085a749c56f042d3a462ae820a9c9b1cfc3ad8dd10e7a1b8415e82e315c2048c30a829d028618d40e380810a56080271ace4d1c693a3e34b857a8d4b1a4c3524df19be218d2746c6351d171d6c39f4e89836630a2743cdb705e91b0e38186b08d671b0c3594e859956327c1b38b7c9d071a043584e818972143a73fc38507220e4c5788b07128202a42aa8e7d811a39ce29b865702c639c606185790d2f1a5c3b44e5f897238f2716c32d082d383e3098dc299272e2c66c81ef192537be3b185789bd3159410a46eb8dd61d226f2c0e10b5208e26f1c00d003203d26eac75b0c7137263a2847c9b6b18cc25986349b5300dc04c4d4782fe38b23c9c4bf0a891e460c18e728f1f060c738478d830237a23c5c1671ba91e0e0c18e5e8f0300b46f2477b8cae37ba3bac3611a8d1d960178e0e8e8f14546f1473b8cce36d239bc3151b911bee2ec8da8839705fc0e541cf82fe073a0e6c17f03990c96185832486570c2c195419382fa064a114c18104510e8618783a0864f0c2c193432986160ca21cec30f07390e7e187839e8d571bec35546f98df61be2375c6fb0dd51b7e37d86de8d2f1bec34b41518e8e0542353c7470d4d1c563a387148e3b1d1c38e46ed8e8e1cda34ac7470d29002e376800a8d1b1bb434646818e761a02393c73b0e4d1d8e3b287628e371d9438d46cb8eca1b2a395c7750e551b5e3ba86d68eb71e0c3c047338f061cca388c7830e211b8e3c186e28e9b1e343a646838f1a) (ReplayFast.packedGroup 6 0x1b3e0ca86ce8d731ae41ac836318d1428e29b8a7ca14302c4109509f85be29a284ec7630ae9426e2da827f1a05356e4f582c513d12db65b68c5506c22da25b6c36706b22db26a7c15302b603225e5cd4f1ab60d6c5e5509981b208da84bc53f13ed39861218e60a12b0b844b842278196089a849c96705b227aa848c01703c5145618685148b9b3e842e641999c2206626a3c1ef1a8d04162528104a0f3177c83c4dd782d2375a6acc44f1ab1098602882609db3199476c4edf82d23b7a351c2c70d451e36121878ca0ff0f5483f506d89aa41b2847c0dd1a45416e0b5905aa0ab114482a476b84861daa792c0ab1e4942360b48f169d530b847544e8782d63a1a034c1ef00d1422e33883049ebf06cc7af46cf82021b3a7cfc5df1f3d3e261668f889d870594761508982e637323b2c3090ec91d1e0bf87469acb199c6b25087a10e0b1416c87eaa10f222c16687eea10b004c00a8e409d4700e4751406980d2420e28981cca1030f5c18d507f896e0c6a83ec43106a541ee77c81dea0f3129c252854f004e0ccc20b50779b0a03d27a6c5e71e9941d626a84d70ca141ce2e98254a0e301c4036821686ef11f438d8376a0df198c29b8f7f1eb141b628b84b9095141ae027815ea0d306d4614506781520dca6ebc2ef1bae385a832ce2920c735c40d54d238b4608e2689cd1306c60d646914d139a2e0d746895061857e0b0c4d6505f857e0b0c4d5505d843e093a82dc0a71b0239da6dcc6671b714166054855506ed3d760bc8f5ca0af01ec21b8352a04719b4811457d823e056c2be5055824a413a829c167028141460b58f86a09f059c0a142278b2a089a826c4051f5928f651e841f147d412e2ce83b69f87167c2e2476b819616543b58fc2a093035407a5047872a027a822c49f09221532821c07103c5410612c8234a07f08dc15d44ed8a5a13b281ec02b1c3d40ee00e80f4a0731c741ba50379cae0d0272ec03b1cb940d62cf903381aa08e2192c6790e420e841cf8487068a0c927f7c48d1fdd40c62608e7aa05f123c190463d8c7a11f278ec0ab1e393a5e74b847c96672ccc77e8b4aa05b19942aa816920573a9417b50298cc639dc74bce970af5409e33282f09d4b3a9437a502582da199c309844f05a63ea478286329bc30c5c6f04ef78a360d32583c46d011a058c32b82d91dee2c1a795c62102620ae2783c65b0c263c1a65eccbd1e552f865af8be106b62f7a811c17105260c120dec18303794086334860c8d9f0a2413542298196165412180ef0d9e08a2623c259188e08da80fc4db20210e767eb839ca03b14742a4501b893206aa80cc51b06a1405e29b84eca02b125c0d450138a4e0d4a808c25903553d7e2658f5ea01f096411b500d8206104a805c07b00fa0ae27b9c5e71ee540260eb812d0565401e01b80f5200b00740505003886238aa2cbc165160d033e06785970745400625f85ca9fff12fc7da4ffd8a5607fa342c6850e093fee00b809c9ff3004400e809a9fef00741194e718a6e39c27fac49f04693fce26484ee9fe3183c18d405f805e0c6c307805e8d6708140fe851d03cd145628a86b300d53fbe24b854c9fdb125c2a24feb893e1512730c3e11cc13fa624f85c48d871b0c18d4fe7808e01827f2c2350466126400c81ac9fc701c40f34fdd808e3f727f0c52700fa079a7efc7050d1a01827eec68b00c13f6e06582431f861a7634e87809f8712bc1218fc29fb30cac24383a09faf1c943854fd5895e17bc70f4fd38156054233dc7090cf53f0e2ca8fc29fa3139402a81ac9f9f141c3024fcd802e06b27e5c01701353f260ff80a09f8f12f473d4fc586f2362a6dec4311b793f0e2f783d90b793efe2618fbe9f8316742e14fbf87e235b27dec51b0a893eee25e8d6c9f73167c11a4fb78b3a12ec2e44fb58b3a172a7d9c9a7058a26927d8c07103bd3ebe264804706553eb62cb80cf07413eae2ab85789f530b4c1774fa78c2a1d327d2c2c501f6175410f827104aa0bbc36c86ee9f47199476dc1691db53e860c2818304293e7e1d884189f3b19a4284858c8b47169c2d14f9b8c2a18d22e6c0271caa17327ccc08d02c6050a0ccc217043207540cc84a89f2f05cc08184830c8e105a7c9cf9315ad3e5628e85449e4702ac7914f9385be26d27a5c6470c9e1632789c44f0c2619640b38f1305be3d2a7c8c17105f93e3e098862108893e3633586089f1702b405780269d5b3ab417b4f898246185414d4f878cb2113c23e4f8582d62aa27c1c5d501f6095a7bec2911ef93e062368ece9eff3a2c31c4f7d8cda0c12767c2cd1d9d36c603881851b613dee29f8537152d3de62e982569eef306c2f98c289eeb113c23289909d3713ac74d4f73821a10626acc6131d1934ee5d487751a760d9c6ac40db81be036c0af4f71801a005c0504261988e09827a0c0fb1e813dbe28e81e2824f185c093494b84e2252a7b6c1691bea199436386ef05ed37be23685370cae059c7898def1d193bbe0b18657011a3bba6e2c1630d2a1a9c6e24f69811a3da27b5c0a91ed3058c7b3cf131b0336040614f658172067410c4f6381e203cc01346af8d5e030a7b0c3a508293d567aa812b04653d7e02281929e8715bc7a14f559b4e3d5411a4f5d8ce6120a7adc52503c93d660b38f129eaf184c31a4f1b813e3c6a79ccf390281277e230846d13bd))) (q (ReplayFast.packedGroup 6 0x1d9c376871d085e2f760a68374827304e409e8bdca2f713042a24b1b92e20b3450f49b7936e2c6a8bbccc317160d6c6665081805a4202130c0d904c144fe2959176874f177c1d350f78cba44fa778c55d1de141fe017907ea17b177c87b426b8bce09aa7cfc4e52179336e0838f9e976345a45d84b638be217cc66d41ed83da31420f7d17b07aa0f5c5f341ed83da07ba0f8c51f069907b60f881ed16c507be0f78b668a9312e42a4518b82b211125a7c45708c62d3a5fec07b087a04ca5b0cb6103d62ff2625cc4b16cd3a7e74f8be707b62f7a74fc3df07ba331a511c1250246288a26fc4df034d3a663318e990af1305674f916e83df07bc0f88c14a31342ac344518789ba0df42b84e7f82de39fa8c2ce9f1d6145b60b6816712e13a7e74f916c87a70f041e98d5c97eb0f641e883bf17e9312e624835b1895460e0258e829bff2dcc0d98b60981731cc0d98c0a98d712dc63d4c0998d606cc6044c79981e06cc63c43cb819a0f2c6ff5181980606d40d88c0c9807300c0d98c44a2ff12d42588c78a2fb137c0d4517b998e0f645ef4e899d122ffa802c0112009301e62c81b3180d45e662781b3180945d616191748703083c89440a38702028a642c047008a32124a1c5a9128545de25a811c9acf30746b38c2a9d4b19947528eb2a2eb048c2cb51738026007c05043c997ea0f245f85171824a1144829516f8cca0bda8b6c6650af145ae74f8eb0a2d30c4c1888340a2cf074c04a8200a1cb185409190e4a2cb184c09284590859439687286348dd73d64375829ca2c73d8423a513d825644f24ddc2c505b226ea897d12f22b50eae1d584789bab0b4c6ea9112a2c31b5c82e4ea1846e12946bf4d3d82b2057403f8d7e9a1705cc1448d0a9a7741cc0a5829a975305ac7504775975234ec3ba836906ca34f281cd0390ded3a8604684631d4137562368dd4a2bf06140fe515d85be24ca3a8c21f0ea21b8c7c441938096064a75ac6e11d692af605480a715793b3616f8ecca2b7145c2a251598eb618ba6b2c16d0cce3592866c6672199455e38d847c9297040472d494381c20ed2497c92f12862572497c94b04fe09e4497494b929625028aac65906ed454e16982d911d5251e2e88946a2a3035c1fc514f8026007c04d514d865e015a7e5c00d1f95452e10f8f38a293075c03f4b1b938a0b3458d514789ba0cda8a2c5371ab144f689e8448a28714dc74651418b3e08da89fc65f0cc22d0289ec447075a11e2830c0af00ad0afe15f9060a27717442e98b12a1570554855512f891a44ba89cd125037d41864e382cd163926de83089b705be2b72890c59f224144de0c28200a26b198c88d4bb1976213741a05133856e079a898c1671ba544be247857095a71744569509b85a6426a582c16505a22c1488942bf857e26bc1618ade857f0b4415f89b8a24b19343249124a25b0aec1734bcb8a6e2f2a895c51f06a142be037806d02bd36861078211215d07860f090ed1b410a8606e82a1046544a629081e2a24f087c7a051259c5206b286ac16721a9448e1fd84010b3a1712890d10107fd447e17582b8a23b06140c388a9217e222a766c61308b2049476641e18a42078286dc09321b5446e231878aa233062c7c151178c92193c7e74e7f9cfe3b8288ac10105121a22889c16505a20bca888c1830375443e24c849f0ae13b360a08a5f9d9a3852133c2d313060b0c52f410984d2099c08481a8874f0e9c20a50e788d6439a886c0ff0d111dde32e85b50a6e1ddc2fa510b9bca3662884c4d50a1d3ce67c482cd02463ce2883c01500420282882c2df131143fe14a90fea2070c5c1898410821b04341368d992203061c18b85a9095143fe324864f21fb1434306483d907220f425450fb82020a3434450f9830a060c85050f7874e382287ac289035936de0b6866708c236dc879c27d1f5143c605f815ea1df059c4784d6588c20b4c6b250cd82da0b4486650ed80ea078a875c7191e4943a6309812521cf18cc872cecd0281438e2dd894097f716ec5fd50e18b6a16cc50650df88ce16ec31c50c98eb619542d990c8a1bb0a7c0f050db85b619542da853f08da05147668638a1b3007400c80bea1af043413650d585be374a7a4c6150cb23d2284ec65f0b6a3dfe2328f5905be3dfa77cd09d1df1390e721847c97af2f5c63d90d3848630f236fc5d50dbe3e0a868c1530889433e0ac826ca19b118c6b250cb8cce35966db8d64a15f42bc0af50c988ce18e26eacdd50de134166c58b999a0a2e745cb83591731431e4ca82d114d143160988129076909ae086826a9eaf059416c82ee8e671ccc3784149824a3cec7ab4147a172111a0a2c1450292051a6e9c4651eb2374c0a346a38cb21a8a861ce571bba084a4a1c94304ea24ca028c0510355319650d827114252f566328bd5048630d2860c46f1eb931b662d8b7506b631b285fc13105751ae635c8c6d18b60d5c63a50bd80aa06a2859c051216542ee1b18b68a13b02d484e50af82b642bc10950b982620ba285bc6490c9e18327fdc3890ae129ce0068ffa94db29b4539827114fd30061218c00a16b1a2c36050b384ba06aa858c04700bd42be15280791df142b615281e494db09d413f8a6c9fbf01147ef509d80e2084a3bbd09d0eed42ae0ae80c8a15305d418250a78ade0e62852c0db076d31a6324864f0c09) (q (ReplayFast.packedGroup 6 0x273a923cee508e9491623281671d191c6e4fe871b14550a9e29282a703cd033e0678c568e371c6c7784bd397a63172921c5170a321942878d0af21e13fb62468feca4830cc4086c5e7021948fe1638d58a41b191c1824a0d9422108450651eb9c2212a428e8216a3533d0c89591a89fd3123c7f451a99b1608528bfc27f142544f61738204a1af0b9c04d8204a02f16741da4c59a2fe316c2568c589653488c5944beda02e2fa41ea8beca02f0f5c1ec8d1ca02b3d0c6c550038842106c5244e2589c2176c19b4cfb88f211d467cc43107fd33d689e847499e70c4c19891ea876302cc0568350820f0c4c1988107082a0ec42544cf1840a01c40ff4cef81620862568c53b08c63a6213dc27b15a133a690091a8993304040284c979c4a30aa61bc5e721ad1ca60b88ea68e1b076434fc61f0575163e9068e56873b0e747d7400b8782002a27fc2891fa113b60b7839889170f9c91f448986a60e8c80a448789fe46ba1d1d0131d260d3a187c07706f60d3a076c1ab1c32013410b403186ce325c1b08c3700622f3c19f830f06c20da43b7803b01da33ec67c84b3001233cc1f680d70642124467440ed8ede0cfc73d83f3095612448018c3d061e30e461f8009880a132418585ef077e164c0768009000e0cac33c87090ea613b4245403180620c3e19c8c9881db164c26484b3080a17bc1d090170e4500c61d18cf107ca0ee461c800b819a0c3c0188047080a163c244848706561c3434f868d001603b4041805c8b1f03340188047080a0e842c7872887470d841b483a300220074190848f19de30ec83e8c3699df0e8c0088321097a0ce467a83c118710e8e67783a3067e0ce467accf51879479e26185ca99eb00c461a8c39008e10147d780cd0e1a163e34f868d01da023402e43a399e20e8c1b0858e99e30da461d4cef87460d841b483c1187233a661d858fa47a30da1d1c36106d21244190800f07460f641e0858f19da1674678458f893e0d4c61c859d086233ea1d1c4910642003c24f858f06c20da4920833f067233e46778ce920fa0d441a9804719ea0dc421380cd080a479c1d1524189220c84007849f0b1e0d841b48c3b186e0d4c19c8427186a490483e8c38a48303341d18fd72415405e33e9016a47f167491ec431076946ae2ee91aaa477117c6dc5239851e3e42570c163011a2b8291bc2df0b6a18e275ac46d1d9e050c29586a11d6a07fa759c2c31d65050e09182cd0285052622c8148a3e319b48f851fb891e47ea7d9c3f10b8d26d67d982d3058e26d291ac6571ce148ce24885448b2f024c2cb523187e248be2618320881f103c19b45b185d20c0a299c5b10a6618ba7d1c65b024a11642cb4ed381523e8a217c47d1da610ba916c2e31bed48ae33882fea333090c6164e81a3323a0229fc0930a7e07ca914c5510411017e258805ea44f02c4850821702be15b40285225891a12642e55223858e1b526e4c6631b91488624b849f0472042290fc4a3092a153290ed211226d31ae2588c6a97870ef41ea8bc2a43712e490b8544a43314dc29f8a9aa42f125c247850ea42b126c249850ea427127424a850ea423128c24a8544a41f12842498544a41b36646be51839e9a3e7c135508f84fe0b4c2da824e855f39042c6413b8202194413682af211d04e609c8b5f02762dfa0bec17d2305482e2028faea41300dc05043cd819a0f342c983a2a40f13047de4d3b8072026a36ac275043e18542da8d3b0daa0932902c1730229480e338858c9a771b643708d3aa2c3087c7c480eb22c21b92900c5c10b7e12a28ffc56d0ca147f60468f3a825704bc09551fb893e172a79dcf3b0c650bf60ba82fca3f33c1417a51f78c8e38228face311d2547ce0988621056d47c614982fea3df176c71651e3862a12fc8f151ed80760c82095c12b004d47ae85e84a8a3d302342cb4eeb82623baa30cc6190c3a12a28f3cfd7064d479601c80730135478e28d84a8a3c319a48d451df87e641228eec3e91c55476e1f49002a3b3176c70451d788ca0b6474351d58cd638ba865c16d21953fae25f8feb1c01474e2ee8650a3a3062410c4ee98a823ba28e7c51d0a99404e03e9012a39b13fc27b84a8a39735c40d64f5b852639e220bc5e3082d0ea618b83a91ca92f7e1538f5a84532f7c1148c9697a72f4c1218c32a393168c11a51c78356097c32851c5a1c623342da886aa1c716cc87151c383ea027a665ccd519960d845c445a18b4a168432844198bbe19442d28418a383180473a51bfa032362c8dec0b5042d166e26d81aa8b33166c2cc8650a3770d6c5c751b98c02171a8dbc16305c2022c0a151b582d246ce16b82f49d2302ac74851b18aba062c70b51af8bb2175c25451ad8aaa15e25d6c2bd1bed05de0bb8baca3570a3470d51a98bb61812367c507204109562ee86ce8443088412a51a786960e0a032c2932111018e2ed8416800301940008062a34b335c1e78cc6a347138432851a18b6a46728cfc66b090546764a085bb1485412e200904b07f5466e0b482f49d5b3ab40614e9f9d3e2f8e6608cd707c22f8a8ccc48d092e151a750c18701fa0404750519782c60b840458148a2171934322858c9b3f442c6cf51958c8a192c3025193820209b28c8cf1d1e461c74366518f8972125c28c8de70a1d3a5e33181671d2d46361a285550cae14dc22a86130aea) (ReplayFast.packedGroup 6 0x11f423a873f1dd637441b5888c8b6302244268eef07121ee2183c8ab08da0224426834521d6383a112c225072222ca112c089109a3bbc1c987b8811302241128865011208943f88317062a0c1c77588ab024a184c2d888af0cb20b7c0b390e7114e11647218f1301ca16b471c45b181120e5c0448225062e0c541838eeb11561fc416f80bd114a3aec4594307860e0e4c04443078112089444687f10d4622ba112c4a5004a089453582390162006c24d83070b6206ac85082190c9237ac0fa8da48b6302c476892391dc219240fa8eaa853b205446584eb119908968838da48113022411285b10539190e288817c8b6316c4128801b0936190c0d587d9204648547444643851e39e4400831702e20c147be8647100e107c70487f88b6309442d88eed0fb116c600d849b035e06ac6ca839110020574811880706260c5c20f84130ff10a76112829d011115e612f81aa8ab705ac74c429d894a009418983170fd205c47b9828721161fe414e8a6b04720c1a14ec8050926128418983170fba151c29c8c63080a31c2112c0890af21c4c53585b1017a0894054889120460a744339223118508963898a6b0b62112c112829d82c6112c2528025204608e414e83071112217443d86550b6a185416691fc860f05c41438101241a09a214ec025062a0c5c08f81250246225c43d8449050e04047a94225817a29ac00d849b062a0c5c1288225023e049409188971122112481186110c8a193443088a11da21db416f86550ba6385413a85b503561e143bf82150ee61d340fb85f50aaa13a4731889e844b29ac0b186ab0e92408c11280f701f60a74811879b059a0c1c36a8f5910e90c1e7ac88e0853b0c4c18b84131129089625284930b8a1a0c0a886a10dd2089443082df1bf6050444980e51c7108963c480bd040e0c1c30a82cd02860a747c4821f044a219c4a086550ba63e6c6da86430ab6351a355ca6b02c61aac07b80fb20461cc44368895244623523cdd02301f603dc6fb82bd0e6221b444a86d511a91cc6189831708251c6643686a311291c4e2d88713011a02f441980a902c6129424984a109363dac41e83911082155491a47138b62008400a80990116124c2508311062a2e145c0854d06b22e32361c6a520a916c62d887cd072202f43de87130f4600543d48df7057a1f4425280250926128429c86c30a8e1f043d680f50b9603ac5fd47138b621f346fb82bd1cf209bc1c887d1017a1ef453587a30f6a1eb436187c10b76458414387b08d8711bc75d87c88b631e8c2d88a6b0f6a1a8c3d645b18e261f44338802109421b0c0f28e9502ae16c2361c6c30e7e3d643d146c38f461ea438c8317062a3bac3e481250896374436147138e26408c3ea471985b61eb2389c66308961e8c0b380bd0f7a11f43a2855506260c5c38987b50c2a1d3c2e985d10f623dcc3e247138f4629ac3d48317062a3bac3e481250cc6112c0b3847d0e7e37443d6844b05b61b0e049904e8af302242bc86c317b61b0c338876d20461f543618391094a124c18a83170e263bac2ac87ad0b8a16d463b4713857a1ec43da86d50f591b0e05e8f5d073118f62e283f888530c4418a83171d3e333c66b8cd30852231a2bcc0890042005404d85788afb19141814579a4aa18f42958493094215349078a6b0aca0e4436182bd03ee15f474a815b1e8a15e2361c6710aca29ac252801b0942126c78f922b02a6055c7a28d950c46471a2bec1630afa226c6ac86c3112e047c7a2457d817a15f445f870f8c2a49122bec123011a058c18a86c308da0dac30a8bbd0d420d1437088d90afa3d12361c659175118f692a8eed241d15e640087e50fda1ff40b5923e8ab3156422c846511b11566400844f0ff910ae215846b08ca2322215c7f708ba20021b6cec10e32370a044c089115e0e442bc436b811a050a044c6590f72496c225816b06d60224455847d0e7e374418b83151dd6223422581430fe10dae93187b88113496c22587b902d611ec05e88a501521e6c1838427068a22dc295863d06da0dac04484710cb23e1c30983b90e7a1cfc38b87310eb6419c1ba842b0c5e13342ac8593096e1b0a31ec70f0e261c5c3a1863d06e922de05e88a524b6112c3dc816b0af202a445b847d24c21cf245bc6530cbe398c28388b6a4c302f445283450e2e1cc41ba86411b861fc292fc021002a026a92dc021002a026c18883151979439e07585bb21cd204e455886505be41522bcd25b102602f445288b30aaa1ee492f926124ca1d9c29b8578a4cb02a434a80c324c702343f8526182c61fc292fc65d116e49762869168a4b722cc32b81af017a22942aa831106260c5418b925b068213a490a8537231a15ec8ea88ab0ebe112c775875b0fe222347cdc2cd1f35496e1cc80bd8ade0c4c18a80bd0705496625284930b95440e2ed9102a4af0c4c18b900ca4ab0c4418a87749b133e1477a8f1c89ef02f46c442af891a126427b82aea3c3141c8f04ea7851a3a9a636c5371d312db65b68c6ca4a70b644da4bdb82e219c41438304979f494c5ed8241179d494e11f8249187d34961ad8d248877194421d90b8a2c7458c23c5251897e47aa927c1d11bc949361bc9018a17316841da42a9a1720aa46fe524b850e38fa8a4c12d229149264b7922312d929d653a922314dd273e0b384511c85116e226846308b6)))) (q (q (ReplayFast.packedGroup 6 0x1bdc3fc86a722e11cc646790251ca209c444042f385e61fe446a84a509260c4418a886d0b8a0b7c2da869b96ce34741ad8d2885e71fe408b844b23e2089410e886d05e6394444042f38cb60b6418a8317043e09c444a8f571dd61bdc37888cf0d4e1d6c3098789048618ca162ceeb08e9045e92b869b0ff2045c34d82c50e620bca3d1c3110626141c1a047319002107c36c8806858b1cc4162841d0fed0b1639884a509260b1446685c30f821f5487187c8858b0bcc3988315062e11dc8f88eeb044a0b143f6478586260c5418b87848e6311bc39887fc8f0b35542028d508e63184c17986d9100e174432a8391100a0e4c1c287a30fea02a42aa83451e023b0236cd1f1044a0b4c3f2469b8e62045c179869b0e620b7c3d8808d07261eb234dc6d90e62107c08b869b0f091cc636c92570e622344210865f118a23440b3844b062a0c5c23a8eeb112a3ce41668f890c2a1ed2398c73107261f12398c39111a63bbc583808910a51b6692b8117062a1b643dc88d50e62231423788cf0f7a0e2c45c83451d762e84469808d072e1f121c5c0bd071a0e2c42987c51dde234a3dec2df10d91cc6398871385b21c4a398c3b9004a0c4400a87bd0e6203d45f44815a156046a3e4c311062a0c5c3e48d568fab0c4418983bd077e101469b47c186220c5c5e18bab077e2eca3dcc7b90db2045c16c8089044a19cc0bc91f110b63c7c6f588e31dde1f523dcc11705e51cc60128015062e0ee441246d9a4ae045c3dc87c1102a0bce17987310db120963de83bd01ea2faa40ac315062e209446691f1044a0b0c40a8892904b0c5418b841b11c247c411282c3102a226a3e0c44b062a0c5c46288d511a247c411287c10586225440aceeb08e51f068f882250cce1ef43e088cf102704944e747c182ce0c5418b8eeb112a048c72147bd86220c5c1e083d71a291ee692b844b062a0c5c34d87bd11a2233c0b38eeb112a18547c48659059a3ce43dac6e101ca1dfc71c85ad0c651ec618b87b1080a2dba3d8c31316d51e6e69c84051a651cc61ad831106260c5c398478586220c4c18a831711b23bac44d82cd05e61b641ad87319a2a101468846d986260c5c5cf840517451a86046905a8d37109c23a42f386260c5418b8d1f080a348214ec3451c1d045e92b87b1057a129401282f30d36231414e88cd0f3608dc1468116853b1ec417988c50bd6107c46491c50722124c25285c9004a0c5c3dc82371a16485414e87c1080a357a179c4a509261a842f582f30b8a38e2179c6a10e620c4418a83f505e61fe420f88010722483c40285b517950bce398802507ea1a8425282f31b5e08dc61f87310b6a1a82179c0e5057a089413f866102ca0bcc37986d7211d1a8615e844b062a0c5c3da826f0d4203943c282250db20a344038f570dee1a9c724878911423bac46e46d98f0a0894072826f057a112c36c87f902ca204c6e886f105dd204e18a83171c921e2444a8eeb119d1b6611282bd08960c5418b86d91e821fa40b282ef0dee1a9c724878910f63bac44246d9844a0af436c86ef0fe3196c178478982ca04940a04785894a006c24d82ed051e0a1c1498089104a06ac6bd888910b6062c63f46a18f6a09bc25284931c7217143508e510f0a0a4c11287d1119e22147a086d90dde3d5c3fe47858f6a38e42d684a5092617143508e5104de0af414982250fe2112c3ee87850f121b6c37c8f411eae1fe23f8c44b0fba1e2437c8f570fd11f76309865b0c651f4618a83171dd60b9a350ce39094a124c2e280250d411ed62528025062a0c5c3da823704723bac3de88d50bba1f44753817308e91f461fa8f8d08e91f261ad8d428f830c4418983151aa62ee41ad8d368f7b1ef41898c208f7b0c4418a8317080a315c633835b16dd1ed63cd87b48f730c4c18b8cf7080a33aa3dac73111aa39444408311062a408c112827119be2e441ad8ce08f370c4c18b8c39080a30d2398c7310f36495c436479b857a12940128021002a0c5418b879b0fca08dc11c8ea11dd621c407287b5024a396c6d78875044a199c4e747b586220c4c14682890682250490a841f072221d23cdc315062e1e6c3da84050f791ed618983150f6a339a3cdc31106260c5c672840519c51cc639887b10f35045e2258101022e05bc0b981710f82232474382248e63129401284930e6217143dc8237051a04623dcc4a509260c4418a83170b8a440c43687b9080a33943decb9506b633b23dcc31106260c546738ce30f6b0d6c5c947b187721ea60128311002a0c5c3d480f51c691ea61dc92588f3738e4435473187ea1a6a336c66d1bd51c4e8f882248dab408c11246aba3aa1712350c28d046d1a6e012801501e90bfe33682fe8d07155c2aa88c3017a216a2d8c69b0635101e32586450c110e3e080828d1cb5064e269819286d714ac6bb4225844a1fc2183c40708590896112920f071e0c1c1cb87b8860f0c5c18a838f044a483c1c588a5060e3bac4468089109a02ac2368163011a3b141b5438f844a483c295846d062a0c5c45786a10cb2059c1c787b9011a3b3c23e888d0e7e3bac6e88812844b089434186a10b620e3c45946a1915e059c32c846d0112213418a8317114a11f439e873f0e2e37443ad8f251e4622ac775888d02860d847cd4683844a22bc0b3865908da00841888015062a0c5c3dc809b0eea) (q (ReplayFast.packedGroup 6 0x10b41098fa1014a15446f490f9229e484490e8d77107e1f6c73e87a686db0d141b6442d8f5a10b48b947ad8f5a10b441381851aed1eb690f842d8f5a212c0c287df02ca10b432d82d903fa1f0404088550b2e3ad442447c1830a07fc0fe852b01020522216c7df0f5a2114173842d0b2e2152216c7ad109605943e086f10eb61bdc37686a70de61b6c3e482d90306049422c86130f8a38540a0842d10b2090c1cd91ab23b2211c7a088508f931eb4425818304fe09c442c91ab108d1f1622c87dc8f831eb442582d3030e060c177826f04e238fc42347bd88ca41ba3dcc081226d1ed62318efc8f5b061c0c187ad2496211a3d6d0230f591ec690991808f5b21643d68849244621122bec18515e248440ff41538566054c2be82b48f5b061c0c287ad05660ad40a9864506021ec43ef884505be129c24a91f10b8a314a3d8c8450b6a0a4c42c47ad85c6209c0c29173243e35da2cbc1310b2d1dfe14985c68c7313ac3bf46378c7218ec31b47a3a02a42823cdc90f120e1e2620f890a8f0b0adc159852520851dfe0b6855508551d460398edc8e3316042c485988e27291451e44b1896230a233fc0350cfd1b9629b881e8cff19fc18d46d99dba399236ac4d302f91a0e1ea83bf1a7d04e61e883cf0776350a09bc139026d18f61668f928b87059c0b2816312b1165e0c381850c420aea2acc16502c61eda252d14f22bd126e23c844289270b4c16c89a8885719948154429897215121abc6691cc50c5e3348fce862b07d45ef43118a1a070a183c08b03922de2139c66b21f90896092845705aa165a08bcd131a4e346c1ab8d2c817b0d8406140898e3a1bb41a28bdd1d7900961668e468037456439f4015a4ae006c1888317011210a48ea8801002a0fe41fd85ad01ca21d416f80bd11be00942ac88d9022e1a9c3c387dd0da9045e09286690f1205041128163052642a43e640258112006c21491d5017a237c00a880110ea0b7c18b831107f603941fc85ad094a009418a8eeb0882226c11c8e51110e087c7c486e50dae417413782731c1a142440e40bd8112006c21491d510ea200424d84a5004a0c5418b80bd0cae045c7758441113608e43088e51110e17543a841178112006c21491d5002a195c05e880110ea0b7c18b831107f216b424d855911b204943098e0b0f0e1dfc37683070e99005600a80250112006c21491d5119210ac08b4429803612940128493002a1a0c2e480f5238a38147a284288113126c00d84a509260c4418b841b083e022431e88cc85e709cc88c40898936106c00d8311062a0c5c17987f724ba0fe41fd87d90b5a03943f285c30db2022411287e11ca60a4c8d587e904e6062c6478c8d06ae322a36cc315062e05b4879827d0de6409436b87fd049e3bac10e87ed1ca2087c3f445c3857a1b62179c71305e6006c18b83110b860fe42d683fb01ca1aae22881670cb243a22e1c2f302ce126c20d87a3228a232a179c1670b860bcc33386d48b87126c20d801b06220c5418b83f9118e3bac2208893080e0a4c146822510d63e9443f42f38b5a006c252849306220c5c2e583fb01ca0bcc23285c285e7059c24d88711ba63dfc040852b05e5170e07285ad062a0c5c7a28441023e184482986a70f0e18ca24dc01b06220c5418b87f9093623141fc83fb0b5a039443685c311a2059c35584650cb20b7c87488cf1dd6225481a8f391ca2087c44046ab89362314341c31700360c441fc84a5092617122e1c31700360c441fc84a509261aaa24dc7f9003612942498315062e0ee424d88d11eba05cc2418225233e194c322816511aa11042e188cf05b211ac2d983d321d1126e1dc87f9004a005422f811781ea006c18883171ad22fc41e08d3e804315548c2401b8f36495c38c81170f62006c46f80bd004223842e887ad22d213a490a911510ea221c13a87768043008400a809b24ba207405e916921f613a44439023044a199413b857b0ed21be48b781651001006e3d892570e32107c00d88e324ba21e441090230f09006e92b8719083e045c24d86830cc6112c92f9169018a13a4811801b044a15ec0b68dc90ecd1a0e92b8719083e201a24dd2570e32107c08b844b0042005404d9169018a13a474b801b8712006c24d85510aaa155c341884f24ba43ec0d582188f630e543d6d25f022d1ea664f8ca306b232aa38cc79b11a21fe418a831708ea3bac38c479b822e008400a839301351cc616c8efc89430f5465f4313852a046208bc11705e6124c250854506220c4c39883408f0b36dc1124731822e161c1794713857a1c4a1c6c20504020b8c0f3438b8cca15ea05ec5550aae22fc05e885685e70c44189831707160bcc1c683610e622eaa1c5c313062e0e2c3c2835b178210145db4731880a2e9a1c6c31106260c5418b879a85e70d9c1ac82f287170c4418983171a82101469a42f386260c5418b8bb5080a2eea08bd257022e1ea4462411785e60af408b88d507161fe4468865508960c5418b816708ea3bac44a81230c2a2ea43e283951d1a14dc469438b8caa0af4225846f0ff2233c309812507161f140b1808d1e7616d4436438b872e234c75d838d1171045e17982bd0896045c468846f0ff2233c1c5812511720d1475d8e0f11a61ce41cb86a91f321f1208bc11705e6408c112816d057a087443687d1119e1cc411e82431f52) (ReplayFast.packedGroup 6 0x10bc4e7853d0a621d34073c5af0ffa0d2407480e7099e05f20e4c5970f8e114409281bd057a0b8c3db87ab0cce432c7898247139d050e26881430f420c1c3e5414383920b2c00f801302861a9417687e3037a0af429584090d221d6c30a865908c218d2204c16b085a029c0618643011a1022321c1830c851a9614c82e70379190e2c38e888c2f10b405381bd057a09c417786f70d2a1ee4061414389a2050c3ff44098fde3bb43eb43078d461eaa0e4c30709a206f415e842d0f421eec3e587a702ce048c0e491911e3a0d0c36686c90e8a1c747e986e31de23c0c31d86110c2e11f43e3844b08be102422087bf074a1f0a183c4d1085a0c1c45e88390ffe07240b1808b1e3a3bd478b4307803e004c04c82cb0c8610b40c287f3060e20c2321c1bd05320b9421686430fb61a943668e911dda20240c587df10551a9634a808d1f09190e21681c9011e36220c9c1bd057a10b40c188ad117a196c76f919b01021bdc377871d0d8e3c8c7788e9100560d0c0c98e89067e161c5b6419383263f7435b459188c23bf2268c391059723043e788030596134444e8143811a058c21680a701861a446e8846d028513460b181bd085a165c17188db107e049422c808b236e1a9478b42cb90ee1f3c4018163085a15743cf81bd057a0b9c45885970cb60b2c46d8edf0dee1bbc378861308b2020c04386a70dda1c74363875b0e9a18cc31a81211b6a3afc7788e9109a2164432147e3813644da28ac42d0aba1f8c0b181bd057a0bac173886303d20a642cb865b1d8621bc37b86ef0de2184c22c8f070dda1c74363874d0eb618cc2598ebf1de23c7426785910a292206403811490ff014c835487d8a0613ec254487b88b2465a43cc6631d6d21d60468dc48c63195c2da827f0c623c14813487181163b6a436c07d0a4e078a435cc53048630c2433c0bb004d1f5630a87d4885f04940b3842e90cb0fbc7db44d9893a136c26c8057004d0ac630c82b102652186324815f1ae2040440390710359022622a8555011121760b38ad082ab11bc24181551ec1216e2308c6c8bfb16741f58e2089eb136c0c184f3897617f42fb85990a4a12a2242c4f5090a13ca42cc02d00c1215e26e91a2802b00548f54855802a4942157c015055d214e00a8f46890f00542434851802a33a2427c0152401186600a861882570054095484d802a46ba425c0152399212600a8ee8908f00547884845802a34f2421c01520d9173600a85cc908300547c54199802a066241ec0151ec520ce00a8db0905f00547084827802a3b9a412c0151e7d1e0e00a878290430054720481d802a384a403c0151afd153e00a854e804f005401344a9802a12a2317c2d91eae3c1431b43a388aa155429b86570c2602243c3862e83e3362c1d181f1237920162d28433076d20068cc8c188a13060c2848e888ffb061c0c18c008ff316ec22e86328fc312443f04639850618e2341c3d10d050a7622a829c8717155c1c547f785da494a270c2d91f45088607c822083c336840f04105894e0412207c4e1081d1ca614387288feb05a48b7431580e20c523f6c015040e10b472a47e9859a43923f3c65b1ba91f960b38e428fc3126489041e18a42078228ac17f0a2904162f081048fb311a45a743d387b20f4a3e0c0bb229915f674990c283632ffc0d88c1a8a13129c24a86010b8906f60de81e9030a487c6b3444f889e1194284444f8ff6113c3ff450988b2235a180c6110c26185488e42cb8cb6466c76187a0837b06f460e82d305b21f8a0dec301059620bc2be81bd052a14220dec18503fe06f4284c2cb10c6129c24a88b50b8a1f820dec495094606f428485448afb0b2c3f782df10c50c0618082cb210e30721cbcd8108f90c061658301072e1fbc16987e2894b0e4423a4397885a0b2c0c28301094a1fb42be818b0b2e0b6441788a908b21f040fe859703061f6464384950946151423a8397229d1f660c18c0e8f830b2c16c882f030a3ff22bec87d05b21f9a252c81105b21f5a180c2cb085a0c042be818b094a2022180c187030a0ad430887ed0b2e21f441588830fce059422c83008afb060c60244a58b2e204440c87d70cb605943e043019f461f6478442cb830e0614252857d24721fa440482cb056a191418042cb894a15f43f4842d0fca48e4404818b030e060c41682cb1052087c64447e5892a128c2528af10afa151c3ef87e48fd3125425184a515e215f42a387e88fdb061c0c18185056a0acc32590ce8fd306146b347e5830a359c41544a5a47212923f0c5b519751f5609190e6894b12943ea47d98a56020410147d59bee1f542168495094606143ec85471ace20243d3883f0cb23c3c7ac87da8fb319c43ec830110111f663ec8c1c8fbf061c0c1924a8fb30b2c0c3801f0306061400982b505660264325815916c209b421687d905c2062c3f34301885a129c24a818302e247c418088430b8a20a414385b51056062c60847d990120b843eb47d5983a21cc16f87fe85971f5441482cb10bd1f5616382dd10591f4608180628f9b060c74447c98cc615547478f848f8b151c6bb47ad8cb646d2010c16900411a3e2aa80a924690d1615e87ad068a02340b1868f11763e8c45147ad8f761f1c75d87a08d1f15540548ed3018622a4794868e868b1fcc3fd87ef0aaa02a41a2816920723ac2216c1850306))) (q (q (ReplayFast.packedGroup 6 0x36a2468c5e504d1233e0b8908a919b135c26d91ff062a37a2465c15d1b220862464c0792159209605a8824918f05c46d78e03117123162058650918714a4254487d917206ea30fd079020e336a1d5c3ab08e9186e30f861b10f9230683a8dc6917f00dc08c44b7896e44fc63e48bd897616642e248bb97aa42c45e948b989b6472a45bc5990b420ffa45ac64f0c921822418c6511b5a20c2459c61b057522c642686048a8f490c2a348af81b21d32456c621217d22ae4268316915312fc38c85ca914f12fc7f48546914b42bc05048a38b323802450c55f109e445a44fce650bd1227643f8336913739640d648998b42388244bc1c5037e225627f8340912712348e548919b3e395a130c2610575223e83b8515051e0462446cb5d16522c5a389c01d017d145638985149117040c73290af107a35aa444cd710349221e32582a304d9221606380c502bd220e2f2865090ef192c151826890e7085410b804d10b921be02681aa90d702e441e811490c73d0c1cc485f9afa0d0242ece2903550f761ee83c2907f0f0c1f08e3a906b1464418c61b095120b679385e3095120ae572834515e920a649b8963128a488c4a648099282107c573480386820e1c72b47ff82ba055c08d47fd9d56192485447fb82e241da3f9c8571bb91fbe06d8e208bcb17942f084a88fd7081c21681dd054a1eda3f1c12b088d1f7e103842d0ada15a44278c688fa7148c32847cf8bf217fc32847cb9b4e40323e3c5e90ca11f1628e84a88f87194415d85a30bd11efe03a80be8f771eec2f985f11a611eee68185ef19fd1e16921854c83bf01c43c281de8af3138c2bc42638b46098c92184a88f73126c23947b7900e057a33fca35083e28ba2aec1b91c79001e1eb90810cfe1c14003855c8f673a4c1cc47b185ae42523d7c0d50e991bfe260854c890b41fc2f784850dfd08c611884a88f570e0c1cc47a784b23f4204ed0af01391e96810860b097e21323d0c4bf0a991e7e06a80268c5b189c3168cba8f3b130c1f58fb48f3315547524797848e30b23caca6d14ba298413c89408efb1864220477b9f1e3f822a7c54f0825185e42786168e9b168c11b443f887e194233ec619088d121633e84848e5b12e47de46e78202057a371c01d025e366c22446cb85d60ad2364c295129516a60b780b102bd12be4358bd087b707740968f0b042d0f26260801481c303842d4900e878b12bc6c14243896e39aa113c243044d0f0e1e483c317ee0f6c5f743c387860f145f943c987922fe2361c07902bd1ade1f78ffe8d4b04c415c82b71b16440477546a18b06162c32846819616281c4a082791415145628a8a428c87048c30a8f3a8c6b16848524617909a1822004c4af0011183e210841d15f5176657a841f15e5173e248850e8b73107c4a045af896e39822aec68d10b11566019831a8a7b06e480f41e5803a0792298c60f10b114568018a5289a310142678fd71f59133e202877c889f273420f89d4885f0cfc2c642cb808e0b2a204c5d90bae193c4248f9c86d711846dc4349824a02a46cb829c868b118486543018ce2168217acf9f1e990b2e20280cd08461cb433c87211fb1094e05b80bb107907261f68e5c832712ec3008fc282fb26b422c8afe8107022c7b3401380260e1c041417b86d23312074c6570a6e3eaa041c17b01d205f404187a482fb060c0df817b0f9e064c13781bd057a0a3c3db90270dea1d8c0be842c832705ec074911103061ec43d2417d89d20e2a0bdd14f16ca023c046921d0fb503a60de902301d1050e0b580c2824314dc60a40e9a29e487417540e788c61a8204cc55710b9012e1d284128027012c0098099085a1e847ac87430ec61dec3d381c90f561a8c3d940998096004c216806b8aae007e0b5885a8027012c03585730026453c90e40138ae6125400f84a3030a004c04c87c50fb501ae216804b0aae01ac07387bb0f961ecc055865701d210b40bc87ab0fbe1ebc10f92231f121f4c3738f7d0d9636fc3d240e9824610b405581bd057a061c0c185590f6e0bd437b86ef1fa61b1c7d380f70416173c129826d0f5d039e2168eef0095020e90987cc80d7012c2cb842d00d63bbc32b81bd057a10b43e387a70c26116429c8df10ef501ae0258597037a0b8c1a2404b837a0af426882cb028603a40be804b11321ffc2cb82e302c6235c45688730c26064c2278f090a56185a025c1e9085a029c0de82bd02d60d241b580e705c6217c447855d08ca3d648aa873d0e7e1b1c38b8dd11e4604847b58e910106021c3cc842d02f6012c34086c100d63c72073c16b085a029c0de82bd0f3a228c445855d0b2e22a428a812508a23d6432c830101ce35621b5c1bd057a1ed21a4c1bd057a1fac2cb82e30fde113c77e417d81d2050c268842d02fa20e444c87ff0116165c0b18f1711ae1a44092844f060f37448db417d803e004c04c80e9028606f415e818502d605f43ed87eb0b2e1fec1b58d5882fb05ac216817d060e022c78b86930e863d62183c82d0b2e20d20bec16b085a029c0de82bd024a11440be88310f2e15744148f590cb2356430980e7a2aa3c4c39e842f139e14443a685b901cd05f60b581bd057a10b404586c31e2d03a60a184d1037a0af421687a10f761e543e587b302ce02ac2ae85970f8e049422881c90f4e1eac7ac86591ab2184c8aa8f130e7a) (ReplayFast.packedGroup 6 0xa0c53389831226475c53042839aea3072131c1b11d8e136c7018b6104c61ecc0d884db04c6143c25d84bd1a72380c5b08e5f1d8e166c0c181191b260a0c19e8f4d14da01f441e42839836236c60f8c2d0be20f54172828303ba20f459c426383623b1c2cd84db1932046c0ab850104c60cfc69f42638aca136c0c18585002a098c2f08e4e9a7f380c0d884db16c2326408d815702323b1c2b282171b2634f61c38cda89ef0bac46d407d80fa13da69cc9cf02e2046c07f8daf0b3606c22ecc5d9128134de51282e89a6b012c23a44bd897a38f2699c093011e2392698c5e5106134b678a84a89a530ffc200840b22c503b626d80ec9a4f194442b85e8998f005c0998d70845308a46634d21805e017268fc33d1e991c1e8d6870720b120be2cf882e99f33b1c00c922080a335f4028806289c736646be84110826138c0284417a30606947cf81a70216105a11ec23d183132766ba8c9c963f14ec84b49bb8e9a369c06a83fc857f2e5415f89bb09d62c7a5dcd16f05ee43dc5ae4b1f99f20b3458f449389262ee45724d118bfe16646884d1b9f1e0b9a4ddcb95057e13ac4dd4d15a48610a23ecc7d913a1344e0958b0a9a23188c3e74d0398ba09046194bcf979e12ba67fca2d0b2228fa67cc9bb139133de33a9242995311dc41fc12b08910f7e2468e66878f32a45e643c3907e0f0c1ef83c699db177430245258a4a213a675d2430f2533a63e9834c99cf41f424f923c81b710fc06d4ce5830e1f34405cc7f101503768a080d981ba03640af47978f2e306a671cb790bde45da670c4752095337e6108c25209a30625c0cbf917ed05ee66f8b8102f6330266fccdf06c60d945c64cdf99aa2e261b38b8899b7362c5b64cd39aee0a7c46d45239fda21c228fc51f0a46379c90b4ccf99f21002662d10f0b311f4e28f87d2986b07a461a4737a2561cda3cbc797179932a61248c2c993747ec3c94c979f2a07f2647d1d310b932360e882e699170eac1ff4239977a08e2644cf6f03d5149629285210f9d321e2ee924290e317fc4384c7f90022f32636c6411e11319e335860498af490c2a2435b983e0d6c6114c3fa3e611d239bc7370ca130ee8958351069e18743e74c398cd60e62570c65d15c1067e0ea819e986b21b46bb45cf8932173a618c8051bcd13de27b8398981f303c8d24c1183fa14742144c0f87aa0f446604549918615225b1cb63195217bc65646eb92fe294c3758a28806700cc5b24c019eca17320cfc19f09512fee3c9851d03f92fe624f923297ef10041ff846f076d2fce7cf84e50af926961dc89a497e309642d184e697bb0c9434c4b79998e46ec66748718bf2490c42743c997d60f2242ac2d510e11f5616387d48ff319643fc401597d6005216ecbeb10a90b062dd8bdc84cf0b0413342cf85ba2de2160c2cf05812fbe28d86fe9143158445048538a3210a240ecfa110a514fe170853e8fc3127c3f0419997d60662207cbeb10390a8e2d382a287b702d41ed405380a6103a5f5d0f900252fa621883e5091e0d4c00e849107692f7e271865097bb0b348b04bd18cba3a6a5e5d2411e9914ce32e85329787118c74b49b58caa48da461c517231d139e2a183950026212441084e68463118423689d0825304a411847f7872a004c461463d8fee18f44da4bbb97760b4c16c89ac91a3090461d426591a2060c13244478892111c1f2847887bb08045de81e6878f0f1c1ee8d429783005c0d44bbd84020a7c1024bbb95d20b7c4e24bb985be26fa5dbc1d7057508c60de82310571031e06388be901b202c40682711021289600e812d207d181e3348606943f15043d24a15946a285450f9223141510660818418943328645088a5324462892148c29105cd2bb65768144976b11e43ba4bb39b161dd25d5c6550b6a17d25d3ca1105be25ea5d1c6190b5508c60ec8231056d2e8621c8474905720ac2498ae4973f127c29288dd0ca1230e41088c2940f281c9238400820f01e40f340238046041a41fce3b107e39141e14805900a10025cac7f716352e4e23c843307fd036e06d90b897230a9c100401b8cb2006c23e4b8584e22792416c82d0ca10abe33482ae96f727d44f28d6513d52a165428a6096f30b4c8824b61993205bc6b885a903512d3e0b78b298202045258bc56509bd29fe140828314fd0a8e1518234961701ec1a74af388c22a1a238c43308e12bc60c58a5c909736b44254a918dce179409d428384fa0a0c4a04a8585b2260a178c66105e129b65368a85153210745464a85950a106c5484a6d951629b45434ad19c52069a2dcca670b722992542c42114db107c54242f585ea30da522c46512e90b5e16e82d7134d0b2616489a6939b11844e649a5876638d2160c2c105aa269251ec2b902521d3415a4a2f825e04b43114a0788020ffc21a8474939f41a460d49cd88da25ea20cc419082e12a213dcb0b04f5258e01b907692b3014c0818336929b361406d83fe928b01e43aa435580f604ac1aa48bf917e211a46fca3105aa25ea0f6c8df03d9042625485e50b46042236ac30b0da9238e634858c8d0306140878d850076057c02b8079004d09ee3408941050609ea470c4631b71237e17089b4900b20141ff48dd89ae17a20f5cc1d16ca07ac60948db992e307246ccf4b204100d601a8bcc91af07a417548d596f600c464d48d3a15e)) (q (ReplayFast.packedGroup 6 0x3d2c70d81191c0601f470480d71b4e17846b585d88bc33d2c7048333119e0e54009883d07de33c426282e70e1a33ca2eccb991f8a0802206c3ff081a34a2279c9012196242a26dc9731de225a2243c975145a238451f41dba15e026a0cfcd091a0e0da45cb410980ee02fa082c39100fa04643ff81db09b6041442581a70b063a542798486820b076c26d87ff023201f40848de31d8e06ac2808e950aca3b5c0e988cf033e041401b913c8213076c26d807d023203cc07888cf0bb209ec13581a9067e0e5400985010b06162c0848fcb0d1208022ecc33f0a02046407880f303b6136c1ca807d0c1209ac0d480170b06162c2ec809b0bc208047188b988c1301f408c80f303b6136c46787ff072a166c0d380170aca3b5c86b426b8aca30020cfc3950026067c74a41db8a0e076c19f860883b704640d888cf072a004c03e827b0a0213e470d8e3f04d6178441084a90c96035428a823901e6076c04d460989f2140408c81b10ffe36544678e03072a004c03e85830b160e1c19e886d09ea145407886090202386c71f810900ae192c2f0823903b620f2304c8bd09f214041ca80130e9a08ec17388310c9623743e186091a0921b61358419201a369c3868a15172a286417390cb19fa0d8c6804609916607d415b452983b212a2243c669072a004c203860923a6121c43681a683b701cc0ed8528978722b423a486d83aa03b2307c5651039176627c83950026140470c8109106233e2063c9410c1e176203ec07d10da031c4f9860a818f21b403e89cf018e27e45b189f38ede04624f6c019198d01f64f9886d018e01f41a08393070a0c8c8448e030ffe05cc72b887f2302451c4fb88f713da086482c89e3170b1c5c3ae80e894ff0e942058ce893e70e4403e48a78a6e27da436c4e9018e01f473c886d0726141c27d8e5b071e0e1464c81b113d6279c4fb88f713da2e14816486d80fa39e40638e030ffe05cc72d86e701fe166c0d889f913d6279c13c8c1a8d57027c31accdb1aed031e063807d1cf20baa161c03b108909961ff8bf721b218d2063c07d037a0e442a580c684c70e442a5407d82320394131807d04ca14ac16188a70c1616b41758a7f13ea27ac333816d12ce21b416c84650d5643ec3f489f31ae647cc4f44a7f85860bac53f4b3988f232f253fc2c304c61ec460e48a794fe229c13189f9058627ac4b389e505a209fc6204a7f85860baa453c2c300fa098c17587b1114e1eec1418940914f099445388df8e323802417cbb1167112f601d90768587233c2a5826584ca408c1758265204620bc87d8e03097a01f470681190c1635cc15d8263037a031c4fa896713d627a416187b4905f099481182eb04ca408c009826310da031e6b380c711b5099641782eb04c920be08c8265057a20bc03e87ff04c603946e78a7f1dc2020446f89f52262259a46fcc29183617cc46f894094ff27c47bb8a7e9673349c1a04a7f94a625fc52a8ea9121d1e663f582e884cb098c7c887991ace099443647999f2206f41318119097a031c3cc4a3992b20d0246fca5312fe295416d8dee818f04646c98071018d20be46782eb119e411c1ca826302321e6607288db13ea23dc4b389eb011a0b6489844f782e2211a03ec07d105e152a03ec82f00fa13a43ff826309ee408c3cc8e9311be3b846bb89f513ee23dc4f589e302d6155c1c590290ece1da434a86f9211a3ac409e896691bf1e641c4809e8f3301f481184f7105e13a41318799147227dc4b388df13d928e61758d6691bf15545e144f7823212f46c9807d2046098c27b479993ea29444bd8a3111be1e6451c44f3830a13ca27bc4f710db27d44f588f723ae259a425c395002619a472885dd0c1240d42cf884a905f141c03e46898a4e2db203ec07d1d02161c03ec86d00fa09963448101105d01f603e82631672027c6bb8d1f13e101f613284bd1d0201f225ec1850ffe04647708689006e0b96038880680fb0994436811904c6364c59c8d1f13e20cf490b818505ca145471f80f301e212f40ce807d004d09960c284f90a022ce40808a7f0a3a16142bf84a90b46099253fc119072a364c53f4b3990da20ba4f8c9f513f2107c4f84a7f867e34f2436c11904c605c46d78dcf1f22046c18280ff0c8a19c42e7921310da145469b883c90db05c418286710c921ffc6d7811b01fe166c10c8119106621b47708a5d867a1eaa2fbc33300ad13d65078941083e284225ed0911d8d0e0681182ea84ef198c4094263939e12f4283854b1a72380c0d884db16c212f41318a73002e09dc0ce8e5105ca380c08c84f51ca2193445a8381223e40d227ace510a0e060c08c82eb09ea0a0c5348a5714ce01ac48944f58bee186c81a42e591b6334c17242779a7206c426d84bd04c6006400681830232386453f8277116a15a442780f484ef03b427a8b391836297413b8a6096730bac1414a7f836234e470184db16c2098c53984f6897b06c426d8e0316c2098c5398055002e34e464e92171cbe12f459c819d1e9a078c6bb85b914fe3a1264ec5870362136c7018b6104c629cc02a81191a722ce47a684f714da16e453f8b7d19560d9c64f83f705d6327259ccd39105f09ec60d42638362136c64c811b02ae380c5b08183023234e42cd8ec704c639442838503105e085c80e8b38905f20bc45a4b39842e13d46c982eb11b6) (ReplayFast.packedGroup 6 0x17bc5d28d251a311c4e6f190770e2603d222dc5a1118910d6087803703b5108e15f8cbb112a0afe22d82bf084607e410980b9042a06f46348bb1016a2e1414b4423857e116c09e817303fa07441a08435052e040408a8fed17f240cc21144358cd631a430291950432176c3f94423852e305461b864f1bba086215fc1bd027a0afc72c8792857f116c09e81731cb20d043c78d01070a15e4272858f051a399473681fd041a07440e986e7026610d431e82bf0845116e0df81bd027a065c22d879382e634047fc888a88b707f40e8844f8c7a307212ec66b1161090623f8c56827b116c0c281f90a3a04f477080751dc202bc764883d1dc20ec459c417d88c205f209ec13d0c9e19243268d07214e04f622d813d1f8a0d0209ec44f027a097422d81f706823e7c7448c1d03f214740e3818504de1e4c1cc832d22ee2de42f787d9051a218c60182411a123d3c60c48639426282c47d8f6d13f51f663cd8a05146a3db452a425d88b6113c09e83411f3e14741378e890f26349a09ec8630682113c6be825d04be116c1068e59027a074c28e81850f260a3433a8651107a2e84200413d90c60d042278d7d04be116c28e81f903ee1e4c146826f08f204f227fc46111a1113e0df834109fe116c0df8e59089e07e40c281d3041a0a5433a88a3107a00f420088070b9a2e8467a444f88b607e459c413d981e20ac2438c2716ca307464e813d089d1c6e8ad83828a4709647f2423f847e306222dc5230fb23a240df808104de0d0422d83231a1a2eec32c916d08c211f43a186930e360e246dc89fc8e3745b438d4d0d83f63072629cbf91fda314c64d47d98a463fb40fd81bd068239643ec832d0732025404b816f018a209c6c288808fb32fcc2be90f488b73a4c850839888a7116c22987d8997f13fc0df4be19dba044408790ae8787179460a42b5892618f415a83c284932f841248b78948b06540df428b837e0a2c8e543bb877632fa443c37f06811ece7f681a88a4734342918289037e34747648ee10f65148e29181fd1a1a3b247708e05110e217c74482e71a6a07bc7039000910f3b24702852b04de0a342e382e71a6e3a240f78a448a4734b40fe8d0d2422221c1468e050a460b9c1ff91951da9221e7648e050cea0a5c08082e71a6e02d44434d37852e096415d864d042e32ee7cf8340910f221c15d834104b632ea686cd0d1a5b0a240df84ed1a3b3f441a04d0da42234341378d1d051a13b46948e891a5934d651f8905145a475c4ba4d2d9936349a694cde3034934769088d0d04de13b42e38fed1a3a3a24693c479181e121a68ecde3035129165228a43145a25d4870862e9a1b07f417380f301e234141a083991a13094c1978379229220f228bc7ed042d0d5607880f302223a4c05a87ed032e085c6c681fd107a145c1aa914905cd067607880f3016a1fb40ce86e7025a20f2682c8411dc121ae03b9018816b084c0ab815d016a21aa276ce9309da3412683ccbb0681341674e87b299f3402441e4c5390e23802627c2df19f1301616f897e96cf17bc629468596ce313c6028c491ebe1a142ac4d01870a40da38dc47d1b721c6a67ecd731b4e0fea67cc2c712dd317601e8c5c99b7219c1c1412f907a04bc6c64867816e219a65dd243230e19425d0c47517422e4c088815e940725ec4858a5114062b845294c5d908a045260ad193052d175689d8b190baa2d5a4ffc5570aaa27fa1bdd05706f52ff60468dfe970b30dc5fe8d98946f29045008a37170a3bc2462d1dd086623141e849d582d2305231cc63911a1272e66d8cba937f08c4626442388f60e141a08e5708062d9c211872f0e0215646244683803240421e8c5a11c4504e609c8682857f26fc66d82bf079e0f446a649bf99760afc6b183d51a8918e61e783d118b9113e4df89d313aa113c31c8f2d065a272a522ca45147d1f6622d87d899b70f3c1e88d1c973347646cc8296882b040c20a89438c8e2e6215acf2b12860ad2341c6831a920ef46ae4cbb9a5e0f5468b42b5856a0acc2d290c4982b155c60a457789d615da229c45308d2276a64ecb3505a22742635cd7b046e03f408a4bfd97fa250a620cd7b115e04525fecf2b1bc923464688c4c81bf037c5fe47118e220dba2accc6b0ab1039e5098a1111f627ec073896a9187230c2144c0387fe369c5e748d191a231da5ccc64b0c9e20b250fc0d9046d25a655089a915ee2bd40738936909726bc1668ade820b2e644258969072a004c50f81049803005c8954bf792e202344804969983604144678b9903860e54009884b0a82150c4b4827a90972e644254b9d923a02344c9408382d6020a4fec9fd1e2e24025cdcff91ad514a6790852911652e662c38104972f21fc0af8075004d2856403805692d3179470d46c380ea1b0a459cf211a5921b606a8d229097070c03e40bf846e006405f80d886f70dec0af47b18f62424a41ace25002e4062313ccbb1972189c65a4821972a045a082c1bb02091a268a9915d11e1182619888351059067e0cf860906ca0d9c6864609973a0d8c5cd45e19312023448b43a7874e39d48918d291a6917660ad8056820b1764082807d06820e1c7cf8d7d0aca1ffc76b88908bb304147a58e1b119e408413d810518060e4408c8e031e964084885839500fa178428a83410bb21d4435c83e9089211d22f0c1050682))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe428c851d10c63cc401c833f07720f9419c80e30cd6474c7e58ff9147a1c3c8e4840e81c709bc1cc87570f563a4c0ad815702ba04a460e80e3051626dc8208db91d122c6a207c63d0cd908b612c822d081d13b627682970202222c0fb8793015e1304702811502e6151417387b304b61a7a445c88b09da1e4c057852b067e3a247648e05052e1b9c3ec817307323d0c5018c1d09ea221c168867e911713b43c980af052e040443081f9007248147fc8fcb23ca0e643d58e9322f9221e4bd897f083e25da276c4ed108a02ba430c4c1192d211619f81be89db02bc90381b909da02bc43081f703f61e4c009831f108a481438dcec909820ce438d839890c30a243c980af10c607e47648e0523ca3f2c7fc80390026130460e888702e6456c7f6863d10c222ca443c3990f563a4c892486383fa14748bd80ae905311544e147b399ee1512276c793015e130441488630202481427687b31d12151433a924304b631fc50689408f6702bc2608321001a1eca276c8630f2602bc2608101240a3cc464b81f709d9218e4148296905f05cc7324829815e1304190800d0f2606fc144915b0a8a3fb428e81ad0fe73b2410b47e995b6417c57347d986723d323d5c0130672336c1cc41a38efa110c0d1812a8b9b08340d24197832e17323c9c0af20621e4c0fd920718461eac5b2439d880a0e723d5c35f184d1e4e05784c10a8a147421a475786721eaa387c5cd035910d6088843503f919b66588c811966134464a45d996ce32da1e1c3c3052d169e8078499202115f62d78c2c84cb10041c2847f090211bc132455983a60922250c2e304690efe1df84a0895f174c569441393da06a21f3c8fd244623fa1dac3f901ce0eda1bfca91052d02be057839306fd05e61f38fc0815f02bc25780af076a0dfc0bc81fb1bee07e405784290826156420082b5183915666fb8edd00de3c542274413815e0dfc214851902f23fe425c915b03f607e45f08df703de0cf423f8c1d092618f45c08f4d147905e6057921b051e02bc25c8fbd197a0dfc23f80af06fe05e40fb921b002612e48ad8fbd067a12042098c5d07d20a2480684fe88272fe423b82e70512310445643a7871e1e3a1bfc0af118602bc1bf83a7012e02540fd81b9037a201c0b780c5067a2204830883d20ed0e9e0578559015e0e9c1dac29511850e9e33a80af06fe486c1448be109fe10a428c8ff90972456c7de8bf9067a0e641c1815b02ba3b941d383b50825156614788c286ff02bc461828f06fd13fe5fc88dd1a290dfe057837f1185136e11985a705710dfe057837f095f18047f5437f86fe353c0bc81f7015e10a45fc816f051231ac211c69f05cd0dfe057850d02f207dc05784290a3212e47de8bf90cea004c0dc82e71a2a0a2451288dd02062ce45038d7b107a0aec19985d882f3304405740e7a2a2100205aca15004d02be0578393016a02bc77f828701cd05062da83a281cf37dc1718df7057a05e4339852b04de0a4c1a083851c5e35f47f6844b1d12256408a80e501ce0b0409790c114460dfc0b181410d4e1e1c4da8a1d229628a21bfc903121a3aec484412f81ce0b048d0812f0c6e1e1c1aac6a7011a0512160d24912fd04be41488fd11ca0b0447f40e7928223ec4b58a090caa058c3f440af816a039c0fd9211025e368c05780ad01664064764883d167104be05a828f050e04bc197c85f1d1104be05a828f050e0a4c073921105f20bec17183411fda2fe46298399065a221c19785150bd220bc4a692430c4604bc40242f192d628443878a08850b3e7c74442498fda084a0bac197004d054e529846512fd039e0de80b501ce19b46f58fed0ca619241439239049207e404a80971d56201c0d38e8917f205d408a808124720a1c0728d7b110a054c08f8a19223625b44bf896f244625aa124c0b501ce2fe4143817518d636946f5864503fa368c6a7851d00ea44ca073c1bd016a14ac14392390eda3fb45fc8c5301ce29ac61781a71d121db4322864702e248e414391f1037a0d046358399056e0cbc79b8a031c0a0a1441e80c681cf02d4143876d0c8e48e41a08d7d07323d0c1bc837f065e3cdc05a876d0c8a06f4629817124720a1c178824901ce043c857883c849302d48f8828702e21db432282f117f208d40de8c5306aa108c12484ae8847338c4a04355837a20f46c6807903f90bc65fc8235037a314c3f78479088204e422988d112d10afe6c581fc850b30fc27f40e79d12300c073419d850a44e209ec941154a26b45818ae1127902d605a921118a502d609e8393027a0afc7f681fb057a05cc295826f06820e141918959022a02d48978cbf1f3e3a240ce83b916ca2fdc1aa828d06b60bc437b871d09b6023447d85b50fcd0d6e4bf808d121d0d567448b6508f60a5c2f58c67084a20d4397917716f21c043ab8559078a320a0cec3231bc628dc19b8c0f173211fc22d40b582e60d047f6838512b204545fc801303ee07ec2be833305ce0d541ad80b5033a1e3a1adcfed12b204542be8b9901ae2fe41da80f5115a003c11b822f249a0a347448b7919c646721aac2e703ee07ec0b9828906aa31ac45684771c5647dc71742bf827a0e4c09e82bf08460d6c0df8e8902e614ac1378793022a39940f780fd170228044828a2d13aa29023c9c17308690d6e1a081fd1f8a0d6c5b2469b8d36) (q (ReplayFast.packedGroup 6 0xce45f881c2827704a401e8075004615042a180ed00263b74037806d0b0e363c1c880db07da0fcc20a819a807b04a41c88075004615042a180ed002604ec08c82970bca05d427c85850afe21242d185a1007a0ff20bac1fd00ea03b409d8119052e040400981290a8615042f28391004616242c083871106362c0d1833917e22f3c0ba817d1d72113a0bac47507ca05d20d1cec902322e84891413b80ea008c09485410a8603b400980f301e207f40d6829702221794135813b09f216142bf8d9d109220c430c85a308260f0a09dc1290a8201d407682970a86008c07980f104d6120400985e5021e04441c885890b020e1c6c5813b07da0fcc19c8bf10786068c0be88d108c2277c5dd85d882fb05f4613413b8682200c09d8b96835b01d40948391004615042a180ed0026036c1f683f3082a161c0cdc9cf03360914443815305be1eea0cdc94112d6282c16c87ba80eb008c094822d00ea066c0fc831f0a1606fc04d806d1d2a01bc7fc8fcb1ade06b424c823703870acc227419b80ea04641378d6f02520e4411680230a82150c07680130b12160419c841903860f946d3819b00ea070c6b78da7056b47cc22742ad88c211b44d641c382520e44011807507fa11d41c381fd1b1605d6775844e80eb008c11683ed0252142c19c8175201a01d20bac1f9086a071203ac0ed0252008c285822d07220e1c2c0858907e60fb42a1801300ea3e3c77b817504de0a244dd819b833623442308bbb1839066e0be8c1d177636e440441759c061ffc0e185292292066c41e4075804603c4094850b045a0c7c2a0801300e9041e1a880171a2621ac6c64075908a07f40e281750d66041c03a8d8e845b04a428580230a82150c0098137870e0d046798e57037d013e34d8940807b11d41d58ba28047004c09485430a82008c78c80ed009e185c14b85e5072239742c485810b0e0ce43ec8bf10079013e07681290046013c00985430a82036c1c885890b02161c1c3876d06820a5c128888308f204dc0fc82b5041b2fb44df413788f207f409b866d0419013e00985430a82036c0888f1f052e179408785890b02161c1c3888306820bfc2c78c1506fe04ec436804f055a08b487881fc85ff0f442d28e4b109108362c7813909261a1206dc1050b1216042c383870682200c6be86091121008e09483910a82150c07680130b1216041328289004639741908339002210643a6803d979e031a011c01302520994285834101b63b2401181f91d2a32fa011c5410a86142c1a081bf007a200c17f89430045036e0948581070e09942c485410a8604445cd8de30a16004c0df81fd100608344a18e0901b61d5217fc1bf03fa05d465f42658a16071209bcbcf08f204da094c12901db004c3e287e90852146425c84fb17f21c6c8ad850d0c0e0cfc05782ff103e3e3433585db0bba21cc13280ed03fa30740d88edd172a01bc78a481f89721fce5fc8fbd0ffe116a3f4c60b23e202fa303c0130c0e1f162a185411155181e30380af1e6221823d9c5a510911e9e230846715e9181e00986070f4d083610687be8c0f150c2a08507109a181a3d3c1190c1612e45fc8fed0e362e6c0fe46179cba04622f1c84d0c1a13ec30b4245988631341228c768b9b143430542cb87820b2a03cc18500f1013602685cc8663178c198479f8cb646ca290c3f50b8d0abe24e82ae833314840cc4795830e1e7a38dc1850f891c3e0098395103d187e248861e8e1b058c76546a58a422e7a318c6210d490d260b1834885630b4c318407980f20ac2133c79504cd1a7e81b81c28cdb0ab46f244d7867a015a09bc1371d3e26a222dc01310862972094c1290a950b2604f89e512262ff44c142839c0a0d04732889c84cf298c5308a672476260a11dc26715ae0b245304199842243b209ec16b126504a611d81291f2204f20cac467046104f609e80bf032a0a0c4a08b630972143c71e84d71c35065609e827b017e306a0aec16b21dd04f609e80bf050504f605f813d03f2116a09ec23b017e06640ca852b038a07f44298119038a04f44a08edd00de0ae420f8d1f02b9066605f87ff038a06ec27e8199035a3f2c22d41998a0a2fe40cc417583a605d22a2c08d1335116e60881c486070d041c2833684830fa422d423b97f23fb40b9823b1bf23d7472680af081e130473285e9048108ee181921b17f23fb400980bf02e604643ff811b1b0a040407f85451cba20f411b823a8a8b05cc1c284fe847708ec804863d0f76250227fca3902350c0e0b984ff0ce60c0a27fcd0b02e62fe405f81190ffe380c6c2823709fe191415b863d0ffe04646c28bf9046e380c11d89410f7614140cc887c89ff2fe46858fed211217a40b9811b24860e1427f917b14710efe1df8c2c89db39ec08c4195832a06ea06cc0d9046512065e58f4d0f4e0bd2208c6db1e81103e05784c123da02fc8188f5d0076481c8ad80f10f550cc61988410858b11b4414415d95ce2a8c57e87e91db226aa071c8750ded02fe276815d23aa13b4057815d070a0b14335917b190e038c0fb879305ce2fe48bd8519144a120405f8e050e190b1605784c122b6038c0fb87930fe50576057879302b90a2e16282e682bb481c38d40e389da04a407191d4825302bc26085450a3a456c90381fd00723fe43d540e3815e112c27687930982481c8ad85451fda) (ReplayFast.packedGroup 6 0x2740df8015208a38041318fef041a013c328840b08f2110409c82eb08a6124c626404fa08a3804137864b1c120384238807f013e38ac1758eb90c7a272c027823111a101fe1758bcf0f4e2f8c4154055802a4114700809d0a160e1c2c0858904c60d047f7801300fe06fc0cd80550ca2179c205820d07fe0fe407982c280ff00548228e01013a142c1a083870b123fbc0098519037e066c02a82c907f2100453f83a5013e188c144889b107a03cc1d4812d03ba01fa164c09d0a160d0400a8fef0336192c1c3826312b2458a161c83f08e90afe5ce83450bc108368df851b1f9a0d4204ec09d041a180c2fd8507097200542a3420d802a411410684bf0b960274106801500263fbc438420d802a152c00a809d052631a41468341057e19a41c38317041a389441a8a7319790afe1a0801504c60b0c20682be8587005419787b103de33fa15fcec9068235f400a83ff1b4e152c7f783871b2a0cdc00b8a7318fe0bac64482c88483117448542179d2a21bc10a41f79392271420f89c081b7029c0558918813b00542a58015208a380401e85890b02161c0fb8015070e0d041068fef052e027404f8de305d6036c19b87b11732179c4e580d708761a6c521409d84a2043c0888015208a3fbc00983b901ce03cc04e82eb042e396412f8783004e490c3288a2f0dcd08367f782411732163c19b8e89002e29cc3d8901905d6312a0fbc01503ee10042c38581070e0e4401e809f05d6036c3d8820c83ef005401e82eb03ee094401e80150b0e0e441a0809f08f210341dc8803042f3a243d8868483ef00f414b41378682045442b837d12b100f600a854b0b0e16041c38287002a00f413182fb05f207dc087834111a6085c09b424593d2279c91189f8826f411417481371979085e822824105d211d409b8eea83ef161c00a8fef070e00f417c8282826f146c6c5834d2032188451240db802a3fbc7448e59035246fc65e403d9e32008e2a58015802a008c01e82950459008e00a8023007a143405781c48047005401e801308120a543674015807a008c06d87930376380c3ff81c5097213f409b8d0b02e62fe400a91ca826f008c06d879317f200f43ff81c50e5a116a06dc119004602bc8bd8fe90489008e01e850b00460712063cbc305cd008e2a08543002616242c080231c9610543d9882c804716042c4803d07220a2401185c70a86066c72e832100221d3406340238026008c01e85430a8204dc28581bf07220a240fb85890b02036c19c8419025e18840988e290f8504de285813681b70a3c173403d81b600f401181f70b0e085c15f8e790cd62fe42148c870232380c6bd8422857f036c2c384b9007a1fca10bc0db0b0e486a06dc2bf007a008c0fb80db0ffe42dc10b81190c163834701876f06823e7c8d58d732259036e01e802301b607ec0fb801302320bc472d8173070a3fb416184fe85e300f406d8023139e0afc15e8feb16c628d42c88a528587481c16142bf807a273c2958023007a39e415e82e305e2408c0b88dcd0f3604646d780e505822864046913081b700f401188cf05ce0e442a085430026046406d903103923e3c083426b888a05f201ec03d1186161c01e41c385ce34c414b403d807a070c01e8244818f31fc0634245804602fc17d8171050e0a4c057917b17f23fb4207889f248500f6011803d0b12160446f82930bf20b9c6d58391025d07f67648e94807b004c3e285810b120e442a085430046004c01e82e7052e17946d5812f88ea041e0be8c2681db28c455e808d1db500f61c385810b120e442a0802303f607dc15e852b00260b8c143817103fa04bc19c81c91cba00ec8188107077203c428b803d05e22864160846316e20d6c04683e6807b3a240768427184e00f41af8c22825f07f4072802305c60a1c1c885410a8609bc15e852b00260d046be8e8905e228641608463025e33cc3cd808d21a907f601185890b020b8c14391c902e20e440fb82bd0a563b2408a8e9501fe06947448c7f05e105d623088f282c314340e2402382c2008c64d802302c207f47f58013048a07e42df8f91097e04647018fed07ea12a48f191d50cfa3c540be8174848b05845fd8022845b0cfc0e241fd82c2008c0e1c01318a505860e1802302c227ca0e1c1610046004c08281ad0e3221220d6c4f9034713941a0419b8a16200c0df41758c7a32d20b0c161004616242c082951145058601188a90026008c2a0816102ea1adc46f884f06621dbc1c883f500263c64146880306823a246b9833519f206b20b0c02302ea058209ec13d15d105d630085850afe22f20b0c1611152008a0b0c3910a82008c2958013033617e4334884f0b7e22841c3817505260a347028ec91c9619440b084e71d120ce40d18cfd035a0acc0fc8cbc835b18f44e68c4c834711d4310844e82c319a400988a10bf2194430885ad10060fac1f884431a2205f476b8c4d11122eec0b0801a8337237c011417d88da118422a89da82eb372c15f413b991611e2094c7911d1100f601e8b8e81db069c26f8dfd17bd01d6865867e807b2e2c5c18b870b260e72011c1291e3201d409485410a8603b4009803d03f23f2c7fc813b023238147648e95004613e42c2857f1d8e14a469183c2804704a42a0803d03f204ec03a8543023203b414b8101002617947028391004616242c086510346))) (q (q (ReplayFast.packedGroup 6 0x80e0ee8c2683db06fc744881b0e1e1f5c13b881883bb346c0be41d99fda481c17841c395d636e4581413b9a9e369444440ed977a3fd41ee409181da05bc08a80fd012206f407f8827215503b619f8e7f02de02440de8039110201c408a80fd1d923814373803101da0c4c14780a1179e0acc4a08bcf04761762076c3950a960244018816f1c0a3b24373811501fa39fc0de8039110201c40508bcf01fe359c09489e48143136c6354099979e0adc11d409182de045407f80fd1d923994018831f01220e4c147829305f60e24064833f0132209c3e688171036107c41140999d9205bc064811501fe38143738395014201c43c892271d1203b463f89fb142625ac4f28099142103b6635910f115d0246018816f022a03fc07e8ec901920cfc04881f705d502461758ce5104d00c61fb8031023101260ac82eb05ce0aec0c281d7100d00c61f8839302760fdc70283eb006236ec7c78445088618741ca920704de130c2d685c505260b9c1c48dcb1b16080c0f68f7b14ce29ec3f3899280630fc41c9817d02760fdc702839500620a3c1498e6907be3fac5b08c0b009100c61f8839302fa04ec1fb8ec902de3814373831f072a00c414b86010bfe17e467581dd009303b463a4031872605f4764816f1c0a1b9c08a80fd228209bc2d6839506263fac0fb8031128226b457f8ae90092299a018c091006231d2048cb5d16822a5c5ac89dd009343dc1124031822a03dc7648e050dce399429a853b0a5e2a6453d8a93107220dc41d8a6f151a264c87b81652226049444085d30de61bdc58280670db61dcc0a88091006208847c185f50446132c0248e82827704ec1fb83f107d6070c7c781d9052618f417384611899076623d8ec902de381408a8e6513be07620e1c13b08f60fdc18f826f07e216b41ca817d046e0a5414986010bfe17e467581dd0386293450990251465070e8b68ded0e921be40e1896b1f5225c20e1c1c31eae282a0eecec902de3814373811501fa450407f85091816220464c9065034a37f48b381dd05d60aca11bc47b02fa3b240b78e05022a39940ecc47b02de1b9c2d6839507be25040ec828f1cd22d846058887180a1ef452a41d9852e07dc16782eb189904ee26183f707e2107c2f5847b1c0a05bc73285ad072a17141ef8dbb02fa04ec1478e6916c2302c5238a0f110e070e16f87bc82770fdc70283f10bd6130c2e28dbb02de107c32f81151d921b9c732826f06320a5c09d81f703860764532413b84de04ea0eccaf915ce08944d541c3883e070c0ec41f781fe03f47708827030621120ecc41f0bd6076423d8db903ed0766866887914f21cfc29d80930e21070e231844d13ad04ee0b78e65072a107c57e8b3b219a2762084c5d3128d03b629b8a5081cf14dc486407580ea03cc073813b02120b9c1758111021e00f40ed8bbc81cf0e4403a8013027604241c3823701ce043c08880f305ce00f419883f903b603b4285834104da04c45cb88ac81db0bac17380f30222043c14b80ed09f214042c1858b03860764100423787d2031c6c5828a82130e1c09d82f9072219c401e833100ea004c08780f3050e076c08484f90a02160c19e823707f20c0414483b50eea0c3c585875485130e9430c87c6846f004c1f48475201a186432888dd093e2db421b835100ee363a084c075021e04ec17c80f303b60e1c1c88671007a0d04885920310ae04241fc8237074a09b60be8136846f0d0419b801722561dd2084c075068219c401e8e63021e04ec17c80f303b60e4423a810916d9066e0ec81fe8213004c21b8d8f10fe094c084413b80ea00f40098391070e043c08880f301e2066c0ed8f1902760a246d38233046e0fe424c849f092218c423a413b87220ee4198829704a2096412d813b08ea0fe46f28de11e9a0ccc19e8027221604b45cb82b88277366c3508341027604c45cb8f2a8277081409d419b80ea066c2858341035e3c6413683f901e203cc088810f070e0e442b9803d0026442c0ed82b5074a0ccc0be802705fe18f4805877485ff345c69784851a550ad601e850b22160d0404e860f056a0adc09682ff0ee90ad63ba80df06f9066e78c826d07f201d407880f30222043c01e801306620a5c07685830b160cf42d08f4d056a0eda076c34101da066c17a83330c920ea428b8945004d0df66c7887f021109b61c884751e320ad210aca0b1dfa28420cdc0ed1cc60bd209bccd51712330203ac401072211d403a8ccf007a027c5b640ed9e96200c1364075826e10041c8803d002601d427c85010b06162c45b84a919f603b40ec82e7089d01d61be803d066204dc1ff840108960e4423a83a5042a066c7e5803d070e0e441378803176216343298e89110e1e6c27a82df00e9085601e8f4b0aca200c0df8c15249e08521bec03d08020e4467d8b6c826f00f409b83318a0e0df209bc40107fe0e4423a84330ce200f40098171050e0cc409b920286fb3d2c18b43318b06140427c839108020ffc45b8cfb08ea12a407683a50d490bfe21e834e82773a2446d8d5b0d0903b627c8501027611d45c987f680eb01d407642f18efa05f216bc35918110b262588c1e85873d343e5420d9a063122070c2e105ad02760dc903680ff29d454c40558bde30a201ec03d0045013e71a8ae4807b027414a809d0a1600f42c48581070e01540cd82890682) (ReplayFast.packedGroup 6 0x12540c381bd17d60a0c4ac8dc70a1e0af4301805f052600a40b783950182045407e803f1c6a00c402789a90f6a2bd2070c395015e08041c483930052362c5da40a1850a0d0204ec02902de028406289631cca0454702809d00720e4c19081f709223a8c3f780c7893611cc2298c26813b05bc0149115014203144b180e11cca0a54147839507260e2404e81bf0a0a13f42a5816f0052258c08a80fd1c0a399417580c71df2232c3d1864d0ad20adc3189141134a11cc2498116818f381473280c71ace29b2070c16f022a03fc07e8e65018a0a540d78029072a03040578095012e209c7508183092a129c0df85c90fde017c71a833d117621a2050c39301424454014816f1a9e032485585a9023a3b22050c0e1052a0a3c88a802902de0e546a780c9215616a408f80a10a96236c23c815881433b2463580d5093e43b4050415984ce171c468863915e5047e0f680e1a22a00a40b78ee11d3a353c76480e1023b0cfc8f68893037d03861c48395015e0384083cbb3040103860148478819f123c1c6405788ba015a063d04303be127c50f405f896e0472018cbd300622f5202bc46b132500fe3f7910f113100c60238184805300a4080816f038242bc01883b9072a030402b90fb018e025c02f8b29242603c441e884109b200fc28784ab0405017e0188341005204040b781c1215e015c0638097022a0e2406783b90182017a067c83d0f2a12745f582f5066d017e01f8e591d12017a063c029020207040b780c7169e00a202bd115005300a40de81c100620ee40b783950182015c04a8097100e22fc44080af01e220f4420803f01c20cf426c906103fe06e470c8dc70b52074406781591c7a12ac0838185072a340c425853718b5041e0c28cae81c3015c01481bd02de070404b8095110203c41c9883d007e21040728395006222fc057880701020ee4060834106660cd40bb810718b20cbc0af811f019e08840708c1d0a4a0a5c4438deb0ca6446c5d3405f9852017c60f41778382015c04a8029037a05bc04b8881107a00c472c81be82b3180430185fb1c3207441078cc71bce10fc21c83f8820f070402b8095005206f40b78395006222fc05781fe81c3061410640cf8556036204cc4110e81015e01481bd038200c40b780571b9a380c03e88bf05fa0e2434f81bb11720f6c2274079859e038202bc1c102de033c018805703823dc43c79005072600a40b783951cca381404c82930eda01e42a58ce10c9247cc67781df1ace041c1978e69180616e2083c24513c902660b7803100ae0704802839300520e547028e6504de01e414b8c1d01320564300832f03b1015e0e0816f019e399402b40cf821e031e07988a480af07040188389013a06fc1c9828f052a0314014816f072a381403c854b00ad0266402809880af401402b8ce10cea39d48f98ef91989015e60188050b720adc6b38ef91f6100a602b80e500520af40e0808102de031c04a88bf030644440d887d7019e408c0bb82e322622862067d111030606c44068c1a818f015c01481c102de0bac88687ff0236380c03e88331da21ff40dd864504c20ba202bc11900530e540188029015e152a014c1c100ae043c44280570052031c1718f4f05260a3c078810f01ca07040fa8097012a07a4040803107720e54060811f02b604cc21390c1020e0cbc1c492130b9e485c26c833d107a372c254803f20c212ac70c8207030a0ee462a8c1718661d1c35c86c107d21c9c0674203830a307a083c22114320b0432c911a818f015c063810f110a0702063c029054207040fa8393018e0e4c1738131020d0616690802f1fe1015e014805705c60a4c147816f0382025c04a8395018a03644408495094e484c3e685c51015015e0b78e650062070401481f5012e02541ca8185052e0454702888101fa489c24e84a304063fec02b4203872a10b40c182bd1d121c3c3eb88110dca3b620c2c16f0062070401481f5012e025414a888100f212541c980c7224500a60e080c5038205bc014806f1b1a0704014803102de3994038801d00f2088a014c1c1241205bc08a80ff006207040f683b9072a030403c82eb05260bec1128185062a220442e802920f60a641c48203067a230483a850f095608a418d8c851bbd08960b7811501fa00c4732822387260ba44568ce08407045407e8e6506820a0c42b83df100907b614782ea81c3038454241c183da46220d1c4ff034607020f6c39303da39fc07880f301ca080c0de8d0484070a4c1478395057a341490987cd10361c3c3eb8663102620642cb880f0246118c3f241ed9cfe03c40798031072a34140c281bd05d602bc10041d996f61ec458f8c5082b312fc2ff85f90a8d02460488baf17920d8c5e240918122352c1b28d6081230da41b38d4480f3045408087e118d5015e3008c308063024403c816f0062046c07f80fd02b2209c25184950712046419f839309da372c07283ed0886015a048c03100fa00c4116407982de00c440a4057837a0af40c181ec8063024407980f1006206f4682884106720e241f98393063a0fb4087816f1b1a42bc41e8057184e06f41ca8079092e06840ec8fc902fa3e3c7f141d9872a076203cc2031f9205f403c8d8b0881080e0de81d8806302441f6833f07e60e4c018820284432844509913512d5080e101829300ab309c616805513bd)) (q (ReplayFast.packedGroup 6 0x265c28685cd070a1dbc0d14183932a263402b89930052239c1378183051e06164c48169070a04844c5418384de265432b8057132600a44738967070a262c29b8555235a1da437c87f513120a1c1498985132e260c0bbc5d309d61dda0b7c98d00ae0e444c940578052239c0b5847b0842106c4cb898f0bb61f4408191ef0646262c05480570cb2455423e86410aaa1cfc4ca875b23c21b3c2d6829300f218ca0afc01b132d05661c2898a82ab195c29b91ac82431554090413f88de0e8c4c840bd8c92193c3ed80bd132a0e444c9813f132e2284367898d04de0a4c0b78db9131104fe0aa8029017a26541c88993027e262a05ec155131619242a88573017a19740ac89931c5e057c4c6846f132214dc0448f5082bf15cc05e865d02aa262c01488e70c9e057c29b8f2d06461c1a0b7c44b1c5e015a0afc573017a10744c741598ae602f40aa898b005204fe09f88e6817b265c4ca80bd09d205bc4c689950c9205544c581591c5e11bc8c6899082ab193c79b8154817b26544cb86490c9e00a487f88e70c1a259c137829302be26244c6866502d21fd437b86f50d2a1c743b180bd1326015c6dc40bd8052239c2a88385131602a41ba80bd235905be28684e90052239c0b78385131601f41378293205a26220b7c02911ce13a42a8899300ae40a20acd0ff12ce00a447380a913262654331855102b2057c274857b0f921d9c38e835f06e9057e87f86490c9e1f7c3068293051a0bac03c84df22f1056687f89671326198c01488e702d615446f690291e1e13a43ef898082ab263c1b885630ade15ac2b38385132605540ac802911cd05664cb899513021f6c05390ff12ce408c4c4841b1bb226344c2884f051a22d20aac98b0c9e0e144c98f37083e263a09fc16b0152197c2a8864f083e10844c7898d1c123cb41d28323132211341bb401b8052006c4ca8671027e1db200dc029003504fe32f82bd11ce05ac230847d0e821cfc3b9875b027e14ac4c18e150c7e184c776899112ce0a042108bab083e2634274898f02063d2c7b0413f857a055431b401b827e239c230816b0a6e216c320801b02aa47c44cb41558b6a260a09fc53708c200a4473816b057a3a34320855a8277184c32c802923e2239c15e816b0c663a2c7c3411f82e205cc1678989068a264a08ecd7719a60794119411794ae2bc44f24109a2d60e2a070c20119e2075c17340ab872a0384055890e81c30e5408b89050722242c32f80e1120e3d2c0818f611212042447d811d1e3205c415e8e6501ca204c472411d9216240447282d108a213ca084c39504de233c0848900822f0e541c88421121502ae1ca83911216038448380130cd20abc2c68e630aa2158c2af88f912062144055890504821f448118323120205b48aa40e1822e047433780e10b1904761ca81170f12243a08bc3950cd2163400983911216228420d890481c30e5447280e1072a243c4808117021309fc47d40e1872a159447c8563120602ac2a88403119e408c5ed88fb04de243c47e83e70212195407d88e501c21b3436e874f245241cc30981c7043a22b448440e1872a038208bc3951eae1bdc070c7451eb20e4448540cf8052026a064c46f074a0554241864b21a1031612f81a68167058c046813e81632c7c45340a389ba028a056c3e5064102864ca8469151102768638a7c812f18ac3168cdc812b33543148cd6809f05f466540318c7e17d2014c03102de1ffc08c802912c64622018c031067e013c0148031013a05bc1c98095050e0a4c04b84bd1cba47b480380b1091e04ec8768e891aee045a04bc09505260a1c1c98031013a05bc08a80ff1c0a3b2473280291dc2028401c81a51d12223a04ac09500620e4c0278029013a05bc25e81151c0a025c050c207085a04040b78ee1244e00e4172409782de00a425e811502020a5c07f8e0504de06947708e8922e63cc401c8b7b100e0c8403884910986359c6358096812b0e4c027802900620274137815b01623b240628e5d23da12342478b6121da3a246bb8b7a809f00c402780a1005205bc25e8e050129028601480ad01623b240628e5d019e47b2027c031005205bc027815b097a3812027c031009e00a404a8ec9018a39741024097a32a44b2027c031009e0256014816f02be3b8407e80ff012e209c24a8320809f00c404e802901623b2401d80f501ae2e6404a85eb21f634a47448ec9005200ec07a80d7018a02cc0588393067239748f68201009e12ac6c5844908a611cc5b88c73207a317a04acec900620274014839323da12345b08e890a2900fe24684990b961812018c03101420e5404e854907120e4c014816f012a401c06480e10526485c01f40e1814202740b7803107260e2419e8095021e00a48038d4f0b5203241ca8549015a00a41ca80e1052e485c7a690ed1aee29b2070c5fb0c06140c27d873716d90256014816f072a399408a8ec91c0a42ac06382930b9e485c3f78094818f0bac057c07918390286057810f005200c4803809d07120e4c13783951a9e16a405080e10526031c08bc9ef13ea10844fc40e187120e4c1ca8b7b018f152c31a40af82de0e241c980291cca3b24141849709321fbc0b78e051d9200a406480959b96031a027c0ad172100fe1d88b6c80630e241c98395015e0274014816f01c2031404a809712c622047328115093a) (ReplayFast.packedGroup 6 0xc8c0568c6f07ca032c2ca81ed1879032e63d811904de011c191802d0a220c3407785ed03da434c61e818101961e343c086990cf21d2c33b84d3099a0d1c19386250dbd03be0f683d921a630f42de80cb0d3902b663d83d9005a03342c980ef17ae091c6228405064a0e8434387231fce1c240d784cf023e303202ec02d06c22dcc01c8fbf064202b419c83b918de31ec630840501de03342c98047064a0e845eb82470d0e1c8c6228fe700ba1c240d780c1099e0cac7e58c0d098e4042077c0cd005a10145ee80ee8487040c857824281a3034c0688ff8848b127c12242638b0e1e920ecc64f03b102de05b91a684c304b45db415d82da00a40ae425f9b662ee212dc1110d010916253861e848700a436c4241802a027a11dc26307260052118c46f233d078e0a68ba8838311bc71741398d86078a083c20500f101d603a8bdb1dda07040839203162e408c744839109ea0704083920317b63bb458b8e8902720e4403a8f19204608c41718201038e051c3754231a4062c5c7448395046234cc5b242319d1227c209cc1c1020e0e447768075119e09bc8118f1917b613d41ca81390722480c2a88a19046228745248f49145108c61ca81390722051e50c841f142e488c510413985c6027a08bce1d10b101d60e081071e96233c0b88395022e3824732823707de01d208bc1c1020e480c08186711cc605c45ed8eed162e158c7a58f19072a3cb47328339028e1c4c007912b16d9041e08b88cf17b6408c09c8f1905c608c4083823b02e2040c85783950db108ee5ed8f190ce23bb446790230272045c1718231020e07d411d808107220e541208adb127226ac7718afa8483250420f893d15aa26b455280fb02c6029c357812315b908ee2b288cd042d08c64a084e904de3bb433883950b5a39d43bf88bd217a15442b28563095e19542fa87710d8e3e9c54e8a09159e24c48d88ad8820f045c0e088cf072a0e4419f838700ea11e4083420d9b16080208bc33f022e07041ca83870d55045e81181391282233c33883950722299c2108a63022e159419f88bd00e9045e09c8eed17b6386408b8bfe82730cfc09c4147872a234c0fa8037041904e609c88cf0ce2160c81188bd072a0e4403a82308273090411d83b917b619c42c187af204622f40e08f19072a004c19e839109f2140425481391e5a40343258e2b01ae35ac1dc8479028e08042938774828f0ba40a38e31115904e61dc85e907a2194409c861d0949090646786710b06408c45e83950b420e4403a823108f204e2118c4790462309a11dd0230ce2160c78c8bdb02e208ec8e482a305420a7c83a8e650f8508ee81186710b0622f463f423780760fb473741c1a0462f6c4678671072a00f400a86ff067241147f79243038217a2116cd330036023447b4229872a0052112d1ed0231088e2e085030c150886014803c812f011c33d8fae812b189c04b809484370f3c1dd420d9bd21c4a101c029013d000e3a987590d7a1a2c0e7800300c107de0d986b51ebd07b616183b283cb0fc48f340bf817e08120efc0290026211a062c64b0c8e38a406241d98c8e096c3a641c99362389a0e0d00d020605c40e48114837b30845ff8c2509a230620d1c3e10485067e0148014830f00a43a841858222043c469418383060b7c16c8a0a830725ac169897082df0f1c60e415f80520e620acc015040903460688884828319c4731413f872a130401e411f89221234341900e817b369c7c78f5480c70e5403a40579be618da025c1891e85006e02b804b0232006c03189928037012c08c826f1d92006c4c780bd083e265c14a828d0526259c4c28989130636cc37986db05e63e0c8e889808097006c4c78057017a03c40798983009609bc088811f1326107c4cb8295051a0a4c4b38985131236e46d986f30db63d0417991271f0608744c0898703121fb410d87eb23e63dd208fc0570096018e13789830722265408f80630b6a265c149813b859e0bac60e411f932a00a44738f5d0309018e09f81588097015c4c1802900fa1ffc7018063132605cc3738391130a027c4ca854b009614dc08f89970b6a09d468783f5033d047e2e683f523a9018e02b8e0300fa260c00d898f0052239c20f89970a1a173470685ad07de0fd422289911eea04ec4c482cf1d0d012e03e80571306006c4c7876f07e617344cb841f13263d74175909b1311006e03189971306006c6e78dcd131209fc08f401b809626241378983003626541c88d651325012e00d89950722264c031815e8037018c4cb8057217a00a447381410c96179c4c2816f1b9a39941378d7b0036262c025832320b21c7c38b86f90eba1fd44c4828f17a2259a025c05700c6265c0a0864b0bce26140b78e65217a35ec00d8029020615cc025900d23ba3e5c1cc401b820602f43ed8385065a094c4c9804b070640343aa901301be006c365416f8cba040c01488e702e205cc4c4899304f236e43fa86f70dea1a540b7898b065a012c226899082df1d8c01488e71f0a0da48d6414180ae040c716898b1ec2264403189970282260a031c057020600a447380630bb647648f783231ec2262c4c8816f132a416438b873d20a2264c8ea83e9240905be02b810323de47642ed8e3723c21b3c28383eb07de09bc4c1811f0505015e0b7898d00ae264c0b98183211201f408c898f083a)))) (q (q (ReplayFast.packedGroup 6 0x26c00a8cf082af1b0c28b413f97fe30942688c2080b719a42b28e6300b607d42b28395002619a4731813f0c16166416e8157104904fe0fa85650cd2398c1ca8013027e21c46768295053d07d63348e63072a004c24b848d116207d43d0405b80b6125c28e8c87042e0a543348e6300b647ec305405b872a004c3348263027e016a154c2d90f690a8616791a8853f19a42c682170a3a213c458420b88da2bb476141fd85460a8483241f982de3ee411f41a7834e22241548ad083eb0e5400a850706ad07b679786ac80a70a5413983130a1a173472d876f00a60d020d6c6412309060610e91f282b706cc105410d88c2292a05dc1f90cd2141c2c6855f1e960abc18c83950026181442780ba820b11dc7ae40bb8682130c05d40718cc205da01ec07506320cf419c8387072201c40828395013e04340fa81fd007a3d2c7e5826f197e3e7c744815b0302121c2e38e9e83030e5418c8339070e0e440828fcb007a0cf47a5815b03023fa40f686b882b711d423c81811df60f7c19b410d86720e54082803d067a027c1c8838703fe04340df81ad1cae32fc0e881410c7a256418682f0821b01c47028395013e0ce4082803d03fe3f1419e910b1f960e441c3810d1d1206b472b90111f3e42cc0a0830d1dca05f40ad8cb4821b0e5404f8339020a00f40ff8fc5067a442c7e58391070e0c641908499066e04340a081d11dca11d4410410d8922127c24c8f9f021a0a7a190c075067a0ce41c88071020a0e5401e809f19e2026c19081ff1f8a442c7e5838706321714246833703063b940be847518990c861ca803d04de018c2628479210a3a7c901848685af0b5c6034105823201c61c38339067a0e5419081051dba395c03680711d2a071420b4321872a2f8218cc395063200dc1c38fcb01363894036806f1b1e1b3a18cc31903f219a41ca8013067a22842c6431986320e547fc4319867a07e4334858d070e0c847128317244a0cdc1c886690632193470490171c0a3b92190c3951f950c663e981ec84570b9c5de82ea82eb11b40ba41e7803a08ac0f343159c5206a20efc00d002e077a01ac035183d08fe60e823f17990ae663f82590f2d07ee014891c83f30ae41ca8013063207e479880151fde21c403e41f98632161c15c84bf0cd20e5418a85f9248615340fc81fb00ea0a341908fcb0f2201b476e8ec886433a240c18c1c862b0e5400983150a82098a18ac2b90b0e160425f839514e6153428c831486330e5400983190a820a5413143198572161c2c081c50f4214643e742b9872a0ae404f43158cd207146478104861f05c473242f5805223ca064c0c90c8e191417a430d9e96458a0bbc1691d5902de01480130fda074c3db408f8cde163202dc8a9116101660478ac5016e408c55a8059052a0a345008aab1542016c5608e4b0fa2069c090c33d1d11016e014892702d2199413782f70de61b6c05b842d224e3e0c55781891d1213a42fd86030c3610ac2a8865080b302dc02c8161140101660478ac5016e408c55a8665035e016474481891f3e105c1868ac10052249c05b9023156a05a417b8ca10de6101436d8ca51f060ecc0bb40598052249c05b9023156a05a40478121002a2b14274833d067e0c34816842b1956328464f855300b2016c19484b50b610c3613e8aa082ef3944555412194b2023c5628029124e04845618385157602a42aa8f3d133904860478ac50052249c52c8ea91339023e05b8029124e141c1c88ac302d619641c38abb08c211f43a18693024229640478f84824300a4493816b0cb2118423e87490df202dc334842d00ea2ad4090860d08121774500873b15550486137836a816f02dc0908ab4817735b41a040b7816e02ec1c88ac2824301d405bc0b7156a048456180bb81760daa090c029124e02dc55a8169158a2b1c1c28abb061a048205dc30d158d02de5628ac7016e0e1455d8e790aaa09bc143828f15562a840bb8a00816f2b145638ac3062a2804187826f050e107c5558aa1158202ec55d8f370c9e02da05dc5d309d62f443b08773175502de1438e4b034e040c05b80bb0bed02de196900d0bbe040c0b881150052249c2168e2b01ae02dc0138037133a02345b2430f861e2b1a18acac7051e0c3e0b88dcd083e2b02186c27f15410c0632b8f8085ff2bdc2da8b5485fb0f4c5fa8be685eb3d841d2918a85e700a476e42f1996a32bc1b18cb885cb003c81d40af870247c40574197801e00740cb42cf801e00742ac4197832e2072161c2e324710b0633781c085730e542a185410cd2161c00988b0856b00545f7415b8c7a056c03c42b3991a0baa155d22313c10a7e03a8296851325f404589f68393115c1b6415b83a20acc0ad81c883ef132c0fb41db8072076a0cdc6490c9e345431e82bd00f213540ff819b03a215c20a1c0a702850a162b290a68507003400b888084f3023c046801a84ef00a449742758b3e0792105c04510b217bc105426d805223ea105ce1d0415099e2718bf2848f162c2c188bc815702ac486420b83660f120f6c3791b9506060318398823f155c10540318c7600c2077c03b23bd03465f483e50642003c0088ce68197026c678809e80bb33341ae8c7300ba33341ac8cc280bb33341b08b73007201741f980d101e901766668be500ba0ce463040ad80523f2a02ec36116e63efc02e8c7b0956) (q (ReplayFast.packedGroup 6 0x3e0c0c481bf15ee13a45d5421583a22d344e982151eae2d4c37986c90db62c447c18189052a0c420e8c1d1052a176c10a827316a5085647089d283a300a44b089d302c62d5433081e50dee1d140e88173042a2d4a0e8cb5503ca1bdc0e88b550cc21d145a9802912c2274c0b1821588c611f20e8caf713a639940728b5503ca1bcc36b802912c2058c8478ecd1bc608745a883851a1637345889223164a04c431082bb1b1e07443df41e58cc2274c8898af682d705ac1cb4185820647ba062c2db15ed026e5aa827f15ed024e0cf809b051e008c1ca824104de08ec049409b8476008c0cf858900ea0884260809b0f0a39ec76484c11cf6112c18090451fde07941e480c51d121ec410a82eb02dd026e0148075033e09bc04d818501270bac03c809316fd026e1108ec91c0a13040cf8589060200a400982b5208a3fbc2a683c90cfa490c0628e890136309a180c58711850b0623b91d4857f1ae46e5817a812709e41608093057d0b06478834511e5027e3ca8d9b0fc60fa4371402592fa0b0452380250182027c20e8a40804b027c52082c1148e009420d8a50804b0c040128a33071e3192180d1d51426009451982d1013e2904075844b00520ca448642c1813e29041608173004a28cc23582d9060247641cd8dcd04de3d5c50986f30dee03ac2dd872b0d4e18bc1f1836702890c061608025146603048bf83010052243416080251466027c520846b05b20ca67ab83550ded0c0604f8a4101d6284a160ca1314a2196404f8a4108be040c014890d02c60b7c16080c10fa20c8c8f78a3b01520ddc7ac86410e7e1d6c3fc42c1813e1084520409f813e29444be8029121a078c509429b8ad222d42b6884e85130b8c8f8408388ca020a04fc1ad12fa00941448a4d08de027a144c029121a28cc16c81250535027e5098029121a02340128a3305b24754060827f1eae371437b40258052243401280650512408c06082c10caa027c2a580b1035a21ec5e3846f14990b065209023018200940328a1301d6436a012cdf70ce600a44868163057a0b8c5098a27204603049118a1b050e04047178e3308960394012429b9466196c0d691e8848f175c2d541818b0e0e440a381ff048e0e1c19f80631b1611e435c4147867e0e5404f85870142018c0bd839108f102863008246813b03040a384f480cb006c04e8a8900ca2a3c050841b152d028684f8029123e0274050827902c62a241c28a830152030c3488dd1028a03ac534409d8052247c14d8a9b0caa060404e8a7d23361bdc00d824f88da21d20c0c29b153600a448f81810036019454790c1152a093c3948a7101f60d241c28a82853700a448f8181003647542378a9504f213847ad8a7c830300a400d8a69152e078c48f40658052247c1808a970036060454480c9152a019453e827909c101961808a9703022a240648a950036019454d882f049f00a448f816301ca3b34534418186022a5c0c0806514d22a6c2db83b90b8e30b20c0c181015e2a6a0c0ca7d0052247c00d8163013a11ac76185b30de60a6c36b8a95058229a417580eb04fe06041274301803600a448f81e314d10b0600d8a7d0cb6059453b87d514d1078e16f81e284af06d40d9825683db048c0f642b182c6023418041ad80520ac44e6844b08da11540d689788563119c2368974835b3d74472897102d2475416080c112fa14dc4b8896b030606b41584327850e39e2192cec30e663afa0f1c65903c63da2094c1af02510c863bd90128633099403e430b8be60302141c02900260a0a183c23f032605ba176c341205e0d4216acb53168a40b459a410b821617da122c5df0489097e66284a8823b07a408e419d833a071204bc30b012d088e176825e82a7088c2f1411388da038a060c15314a603041c9890e8183054c52980c107222952060c113018215cc4fc831912fd044e0a98a53022600a403a890f12fe29540b1865712820b7c16a8a430faa48b451442d58cae054c529897f0052243c0b181130ce60704527853706b60522089c1130641082e29b846718da4612089c97f146a0b544fc83070aca11b41ca835b05b2196c0a98a530cde082c270917501ca293c51481d11dae36ac6f480b90af2044a183c39506b628d416c865b121e3b7c50242d5946a0e5448781690f3e1bdc04582d508da37120a9c32513f211ec0a9897f064e29541ca890f0107020c7ac814d060e1cfa193c97f064a27e41708dee864b25fc1938a290652295430a82cd02ce0c92194c97f064e28a409182cd0cb20e545d4890e864f0c9c502897f0052243c0538f68864f11ec0a9897f14d61cc451a432588c2450a190c97f0052295451a8b07121d0c660f4853901163c6a18ace171e663702180c5370601086e10d8cd1077a3302186c16502d223aa079c0f3033e00dc01d830d08f205ea11ecc1b047a30b2186c03704020e146c5803b16d90566014815884d3192c43b886d04d1041e15e810685e319a461c4033806600ac5b442dd98d2159c2b5884e858f15942b08563178244aa157ca7d072a245a02dc50b00b5055e5f580f3107a03c40ab429b8cb647e43ee421f8c2a087c163829a804b185452f8024830b00a40c2429f82024262131c15d0b86271210bc03d068107d6236853f10ea1b12064c46f0191043618a8e888137115408640238052008a00ac039013e) (ReplayFast.packedGroup 6 0x97e014868884bb02842a742558052170a095c0a10255094e01491c28497028441e42498052248a123c029126d090e0148932804f028401342418052239211dc029120108ae0148916845300a4490422580522542110c02912a508560148914842700a44a741f7805223a20fac0291221079e014892483cb00a449441dd805224620ecc02912a9075e014895a838700a449a41bd805224fa0d0c0291215066e014892c832b00a448d4185805223aa0bcc02911dd059601488ec82c300a447a415f80522592096c02912910456014892a822700a44ae4111805224ea086c02912ad023e009808e820f004c885810c81fb09f413f80c081df004c7a540dd82263b0a06ac45902ca138419282d906c23c1a069c01311b102fe1f28fba816b004c2a54099811a2aa204ac50b1cc501ee5b680138452024c03e858701260712007c06f0361000e3b7800302220262001c00b23aa00a40098003001e012401d810f046e0cfc19c81db017e4654634824702be034c078831d04a61eac6c7807b107a02d404a81a123e9025604982930642025410082ea81a747540ca8c26817f1dbc024409581260252024c0d3001e0a4c001800b23aa00a419f811501aa465463480ef017e01246138c7f01b903be01491e50309037618f87a681ab003c08a80d506721f4407e85fd0526000c0058c27047e346c149800b23aa058422940d5801647541568c2681a7003c14980c6801f046419f81788007000c01d9049001e000c1fb8099867e182a007c00301aa00ec00591d50052004c1468d7b017a03d4119849f07320cfc43382dd1b1e1eac09683528007087400591d500523b24753800f023209bc14980bd1b4e47641fe82fd0116000c24984531dfa05746f68b3301322c22007cea701b9002e00580ef1d92003c0cd800b01de0cfc14680290026034c50f80dd093e124463488b104ba11e423a818505e2045418f834b1d41034e007819b001603bc19f8293012600a40b9827518d2034c0c291e50455034e014819b0526003c0498173001603bc19f8c69030a47940838c1c801f003c0089231067e19a40cd809311c5003e005819b051a45040ec8316801700a4009819b001e034c0058669012610ba069c5ff07e2130c2cc91fb244a12a200ec5371855002e01481bd23ca066c149833f232a007404981bd0672034c63f844b04de070c068853716ea2f64638800b18c5034e0cd833f232a007406941bd83360cfc8ca801d001e0614069cc7f01a506160148ec90ead034e0cd829505260cfc8ca80d3051a00740b9866b1c0a419474440d38052009447d8a0b160e25aa00ec029002600ec088810f07e639ec11b80f51bc60ce4247801d01a606141c282ed195106161cc837b0f71003e19f8c6909860fc40cd864d1cf648c4702800f0f3a061423b8449070a30ea076c0ed0402075c7fb419b83363f1c08c419b8c160fc42618224832703cc08c4191824605420c7c02f0635062e0f38238830b0fc423c4015805200520bcc76f0c1505b601491e482c30fac22581dc828f2d8c06041098a16085a082c0270d860922071c093040a051a051c06f02310286014801280df180405084bb01c64424147806f0aba171c1fa8ec90212028c1598212814704240828601014212ec071910900de171c1dc817903260a3c2ae81bd01460a2a084c601014212ec071910900de171c1fa8e0503260a3c32682b7089d041630080a10976038c884806f0b8e0fd47648fe9051e1354324855d0052004c1c2825f0336084c1598c1c81c701bc300810508fe22f2037d1b900de47042ce833f07f501be8dc84bb0c0202842ae80290026024c087811107ee038c12987c11b1a20f4037807b0ee9041605086011cd222f4147867481c746e41fb860101263fa415f40c582d205b448e408780522f82025c0291ff100860b982428007022c81180031646274457a8b351d661bbc37081231f12087c10e8e51161d000e4af90230116000c02c802101522d140c28b4b166a05a44e88af505a23ac437986db0dae0314587827100963e0a010cb3502d2022c4e88af505a23ac437b871d0de61b6c36b86650bd6215476d8a87010e031458782711e6a0b545a2802120b212b41918e1f0fa206cc7c18b4a818b2bd41688e51051a095410e8119147e039413e824a8007274414c8b350cca257c0b485eb0aae029c42a8af505a23b6475881090dde12b4363800303ee385a001c169021212b42ab82711eda375c28981b30322063c00184f081370394189408b8116408c04d408b93a600a44b0808b00ca03140fa408b96aa026c57b89d305fe171c0458a6b164a1a8c9118b53064e2c42045caf7013605c404580250502038c1438cac81c701644e98af705be038c04d808b004a2c44911818b164a0b8c09888891921038e5a8809b13a600a44b080e316a604140418ee315120a24592410593a62bdc17f8f1281c7041404dc0290116009459b809b12c2274c0b18af705a209f407182ee813711b44e9408b813607940b089d308da00a44b0809b00ca1eb437b89d305c2022c6e241e593a60194014896101062d4a0e8c46302d5058677f8b368137026c59b89d30052258477f923916a60b8c7718b248137074404d826f02c107460e88b4d042a2d540f2841f16a5079610a8b5503ca1bcc3b986db03a22d342e88d0b1622))) (q (q (ReplayFast.packedGroup 6 0x80401982eb01c500ce0098d8b0002080405780750052004c6c58001040209bc0198573006e15941638e890156278c11689eb0182036c03840378002023c175807900b209e45bf4033806600040098d7680670e1c6c54001806600b400080bb030200ca000c0330052004c10b80390002032a019c0bb002600cc01b8cab007e033c0398ca306b2327c08c835d07e6329a01fc193063100de0148033023203c403e803700ea09ec08083910026061c05680cb05e604a41738261013e04ba019c11905ca0bca014c0290066021c1324033823200cc014803d805a0052019c1090053142c0df818904ca09bc07c8a45008e00cc04a865300b601b401f803d00260e1c034863516da05ec1a18d8b08963a54052802914f608ac7b4801a805300a46dc82f703f620dc54c8a6f15021bcc37b8177010a1b6c38e8f791f0601741b94069870e011c07c85650026065c10081d506a22db2023c339007a04ec07c82070ae60e1c61084ad035e011c7f987530eb219e4345920b10b201a40ae8b8680d312b40d78ff30ea61af403481211b16304a09dc013185503e60098c2b01f204f401e813b099205d419c8b8282eb00f4264833906c2332209dc1af007a12b42b984ef0eb21a2c3a98679027a0ce409d8b832416011c5c3885902bb08dc5af413b824203e6285838701f2142c1c381bf04ca056c09d815d1c5244ac00b90f48277004c09e850b06720e1c6c58201186a0e4407786691e5a04ec2dc413d8a16225a07cc1751802067204bccab16fa0d84651405d81f2025a01ec13d070e142c009803d19b2083402e413d827a00f601e81a2827b04f4285801302d504f61c883870279041600d8105011a0a240fa81dd0cce118c8ab8f22827b362c0d9813d0512006c77682a904e106ce28580131925068e28583410a16004c0b6816b80ba336209ec2030a162e2a05ac1e90169014e02980a302430d8461140a3804630aa029c053010e008c5c64053810e008c5b6833f067201743b7808716d62ddc004823716dd014674281870f5100fe3378094801f0e441c28053071e048400780510772028c01f91d4814705cc6f18282801f0e441c2805323aa002c1c783b90146378c2cd800f024308ec5158273004a25c405485551ce5028e05181ee801f003c60f83d5185901463e88e4b00a2048201fc00b0cd60e141a083031c4a00fa041c243134e058c041816b15d60234347408395c60e140b58aeb15d204f40418a9f031b155c42d4083934e2ba40b58aeb0486020c53082b1031905ae1c88ae90cb2269c121838715c6023423180a902d5063679a8ad682ff02a40e4409982c60262094c645025105d6009920282d3004c731415d8026163204ac0130129056e009910a828f06cc7ef4141859a190a094c64d04d103b60f4921880cf080403380ec80b315cc0fd8059055d04160b3816303f5010612a815d0082098a06cc60b018b07144e78146817f1e2c0a6816a8047004c011406d80260502018c5b50ef21e1c0188e14803308cc11a80192035019e06c82112391018e0b8828f1b9901660ba90ca808305a417a402d800206bc043802d037201040378bcd183e30b45ff81a3008a14c2020c33f005b024c0208c2b015a012c1298203010e00040b682b500ce00b40df8059179a30a46118c191fb630b47df8d86805b06bc0f48093040e30ac5e68c13210600b4360868b1fce010e19c8c208083024c0208c2b04a63a4c00081bf0086021c60f8bcd18320d6461181f11b9622b4247849f052217142be40438096010c807849f1b96049c60f4059988e148a021c0931855010644b8000800b26cc4d782ab1371000602c8087015a2f34000806f185a0cfc60f800517fe14f4003c5af1831001660f804500de30b429881a28003080c0438bcd005a094c6098059018a02046148001007248c4616815b1fb63f545ff8c19045e3082000cc1f07ae307c0498c2b185212b4289844b03d20af43b287050d1a1bf435e800710b2000400280410086058c0f681ce80b303140438253009602b40498c2b179a0164616806f1f7e0b247448c1f0b4e42041eb86fd0e420d64611848b04ce337a02cc087179a094c02580ad00b23a2403182b5183e16bc2d38c1880c730a4744806d0252094412c876b183101661018093185612cc0438bcd005a094c6098513018a07a4056810517fe018c0338073184602fc6128059019a164c19d86d5184102fe05f8359183d018e10180ad03d203141298c13010e2f3408285ad012630ac02582b5183e0164031812786b2308a031cdbd093e147c031923c80b3307c18485ad03de2ffc0498c2b0966144c0bf81e9184a164c09386c10d6206343a38c2305420ffc02c4127983e1c0c0c7410589d2024c6158513089609bc0c48ec70a7a166c0db82071832094435d82270dda1b4c36887270d7e1d1c0e681cb1846049c0338489079a10c461240c5818a05b40498c2b184e0d7461140c58126309c6158363183d00a601480c48143028408240cb8052032a15ac0291a750ace0148a5c8537028414d409f8142027a156c0a109ed0a2e014830c84c700a4131428980522e72116c02904590a16014828483b700a40ed40ab805202aa06dc02901b5039e01480e682eb00a40ba413d805204f20a9c0a102a509fe01487aa84eb028420a427380522fda138c0290bc1) (ReplayFast.packedGroup 6 0xfe010866b001a00241608ddb004600fc01d81530536101c779403b805a0e3c0298c03002500861c28020804f02544de804f13850086011800d007e008c06c802301c20d3a007c0230cd600341c285db19d2008406c400d801e05cc0818027001a005c1418333048a010c7cb91db04b9009e0079089010a00840818173004620bc0218b9908620ebc013803b0171009e095875500ee009a042c00f02e637340078085012600840b980c9070a008c0448b99086210f47cb8755067a0ce403b809106a217bc7868c7c8113003c0818042810b47648ea9089105e10c40294043a40a014c72d400f825a05cc011809f012a058c046846d001e11bc71782310ca6024c1c28043010a02240a040439d72362c4568f2b1f1e0eb40988dbb0052019414f811b005a08e2007c0430116003c20e809281530cdc72b84971b960b5a01fc029007e30aa04bc61302fd02262da8012809f013c0aa400592e2004c11d81e314620e140028a2a8107093c3b387871d5d013e0448766806f1a8c00940319eba112c01b8f5d0896023443a86dd009e031c01885d304ae053c0a5870c809f3d7422588750dba02343398f5b015202643868691029604946e8814501ca03ac187808b022a070402782570061016e04c869717a100de5d68f5b006e02ec04680a901321c3434881251ba2016c0a290c101d6022a01bc65702c63d6c04685371dde0ac443a868f02922afc362878716422d1c53581f321be43045454013802604b401b8385019900de09680dd0116004c06a8083012e3d74077844b08de00dc14e81250e721aa45d68f9881bb008c00e80ef002603540418f5b21c60ee42e380971bee39e4016808d171d036e16c80dc81ab008c00e809701da0374077409781aa091c00980db1eb6097c041828b0416025a06ac0db00263d6c0c28173010608c406a40db81b611b40c240db928204dc136809709d6047400980db0ce6044209bc0db051e036c73c8012823b036c5d680128223025c0098657070a070c29b918d0aaa04442ba81c10ebe432412340db8106004c12f81851282036c137894b04ed036e00980970cae3d5c37886f50eb61d8c1c281c30a6e155431b85ef0ae9033e2ab86cd0ece0c52009c12d00520194009811d010604dc00981391282197c08e80830052019404b80ef01b6033c053808d03a1036e077809714d63b8c06d4139823a47c40414137812e0b8c06d8ee301dd047600982a901dd03b616c80ee8027008c0098c2a81ab035408840d980122db205cc13706d242ea049c12d012502d6032802983d2080c0f4815d016a0e0461580ed02be05c406c8029183e056c61683d51aee30ac0ae81e90be2306c147828701f2232408e8c190b5e2f340878d8f03c204e405c81570a72022a06cc15b185a30ac61485ef01d900a60ad8c2d1aee05740f4815f02e20cfc61480d90bde0a3c14382fb128203047448029009a069c01d879882bf235c0aec02311b5056e0f4815b11b607ac25f91ce82b707a41c0802302b635dc0f48fe911920f7c615806f03d20bac1478171050e418c74485390049056e0f4802302320bac6bb81e902e239e4811830505d2171c2908645054a0fbc1358c26827b062c100413b859e074c3c8412f804a04b6011801c800b00942aa8657047625c40548163011a39c2000c0010009000e000800280930004024412980020aca045c00101150096000802480cb0004032412180022232076c00101d902c600080b081cf00040734117800209fa08ac0010ba904260008222820f000473441058002173a07cc001242d03be00089ae81c7000411240db80022b7a069c001165503460008ab8819f000455340cd80022bba065c001165d031e0008b0c817700045a440af80022b22055c001164d02960008b12813f00040eb4097800206f204ac001138d024e0008b42811f00045a0408580022c7203ec001167901ee0008acc80f300040af4075800204b2039c001022901c60008ab280db00045ab406980022b2a02ec0011341016e0008b5a80b300045ae404f80022c52023c0011631010e0008b3a806f00045804011810e1dbc5b28093006e307a004c0a3009e0cfc0238b65009e0d840088c250012010a008c0d1184500260088059001230b2008c76f179a013c9188011067e011c02d8b6506c230942458c2280b7000402783f1078214dc04540479f7e011a02cc33f1851013e19f8c29067230840278047007248bc1f583b90ede309c5e68c25019a482c16584050e161134392839e809f2d941b48c26808f00f406c403f8002428a01bc367185500ce2658045022e13c2014c2b918fe05bc14b82fb03f9006612c80188027000429b8b02800300cc0008671018d000603a8029007e0e44077815b0ca2158c0b480330002004c6158b6506c204141384029807e011c19c80ef02b619442af856102d200dc01480330002004c6bb88db1852066489490dd002e041c0d4825b179a23540d68fdb184e30b40058fb2806700cc000801316da0cfc03a80470002004c10282010722056c019800100260b9c152844708ea013a023c013000200cc5b6403f8002004c019833f16d900de01980370002004c04b4037806e13a40698029006e06d418540378066004c01b833f02d500de000807a80670e1c6c580330002004c1008318806701d40098d8b0002)) (q (ReplayFast.packedGroup 6 0x1400080f900060b8c0829033000e03c408783b90012067c037805f183e063c37e872105f203cc10080710076018c02b824b09ae0cf401c8cdf01be04a2003c0031eba0e14237834d00a500160008003051e01bc0828287007d000e0018009033e30ac60f8367010e2d92001c001001201bc00181af0372067c02f8035003e3f7c5ff4003800201bc001816f0025000e1378007000a0af43f886f50ec600042f5806f0012067c02f81ef0006007c380872f084a199c146806f001213a41518da71bce0ffc2a8857b0115001e0098001060e0004037819f00260a5c08092050082041407c8c7f0572001c016806a800f0af410e826f000a042437986d7049a1bd43b1806f001213a40f78ec9008a1544003842b0115001e15e806f04de002427484010896196c865857b0b6a0162001cc1f185a001c5e640018006408c00681c5001a003c005800302e21ffc6d7811b01fe03cc74482ad000201b2007c00d000605c47018daf20c60f7c062400d80060a3c00580f30022004c001828702e2043c0068de30ff6003c74491a11859003e0cf878f009a076c100400d8006002c0878171050e03cc078800f1d12000400d806100ae003402780690266192408581c10139003e0058003050e00446be834107e63d7402a400b8232000c147800f0026002c001877f02dd003e009800b00060b8c14985c7185a31fc8d080191d11002e0058003050e0a3c0b882831d920c3c007400b807a0c740098003033e081417d82f905c60a1c14782930506019c63f879d1f660f7c7f482751c5e06ac744809c8007000c4e781c5025d000e005801500060a5400880271852307c6168bff005e051c83f400b823200540cf8c2b185212b45e6828d00260c4c2f58ec9006635f41a08049001605cc613817d0046012c05e8037004a08fc4008017040201443e7402380ba008a019cc291d1200cc5ff4023808e0b9c0fc4015802a004c015826f0389005660d8023033e00b40ff8015068230ac60f8fc5024d008e004819f18562d941b38c1e801f2ec43c780451d12003a006c02300190006103800080e3081c03b400f840e003a036c13b001901ae103813c80d302840064063816e0032030c2cf00190176142800c80b7081c46340578fda0032028c207054d013e40e800c8097081c26f40479dae0032022c219001900ee0e9800c8073083c0064037840e0692018cd79001900ae07e8004804f000c146885e804b012c01c816d022d008e3f68d8e8043010c082401f806a307c0f7831a803b021c0ac401b94d60032007c00f0306016c0cf8c2b01ce0094006800f000a19948cd86ef0d8e37d40e380a700b6067c76d80810401003e01180010076408c00080b50002003c00e8029003607ec777800c803b000400e829900c60034014801b08ca007c114841f0329007e2ab80a70ab6416c73b852d00561cf4363811f041201145df90b500c10076006800f000200742ab80210052007c10a40218052006c331828f08ca0b34091811901ca1f9200ecdaf005201fc0094001801e003400e800120460b0c6d780231856004c29b8120800336bc00980630586408c0008021004e029c0b3803101a601b40238123043e03ec0c886e8806300c420f80aa8063488c20f80a4804f01e403a922301c5008681182c302e20004768865300c60a3c01080370442107c109402182ce029c06787450d2a39dc0a18135023603dc0a840019b5e004c000806b02c205949118178803b003c00680250aae0074010801f04810086007801d001a059c0c68024803b00340d080251dde25ea007c6731eb6003471783851dfe112c01280c113fe004c007824112e6029c07485370b6a1d743af83a30d8e1d6c4bc82090c6e071c15e8f2b189d003e77f80251eb6030432e8013001e039c2da82df00ad003e77f8eef00490036013812f001e3bfc00e81e713360034068400f8062003c013812f013600c400e804f1336004c01090d4809f408c007803180a2007455b8031004e0b0c097401d80460074027405b825a02d2018d023001e009c09780311dfe079403482b1133d00c64cc824900e200c45838aac806300c40078ab1004e3bfc097403180b600c4009405b9eb626645568071160e0922018cab1204600c4556400f801e066c00980730a6e42740fb403185a61642007c00f025a0172013c1af00b600c403d819b134600360068026806304b401840518052296a018c1af00a201cc02e807d00d20e146d78013175a0a04018407d835e01cc028805d011a05c432f8463017e039420f8e65015d01de143817100460e34100803f021e1b0a02dd02300a3008c6158537000a013e02780db00b9013e014807303ea067c00e40438026046428680230012408c097800504fa014201fc01318fe12840b7403b816230aa013c6570a6e11b404140218a8a079a002c12d000a027c0478095001f078c009400d85be004a002c00f001a001416283850042009c01d8b3f0226025c598403b8a6e15dc3b3875f0d4e1a5437687150eb626d401d808d00b6058c061836f165a05343099165016614cc1e5403b83b20a740864021813e0254065807d053a1cd43498098801f0e140048005001e008401d803f015a0e9c0d8403f815a008c03783411a0202a463c403b801a00846ed80ad0cd6001400482c10df600fc0d4803b0361) (ReplayFast.packedGroup 3 0x28c29b802900ca000c00481bb0002000c0218007000a171c004817102323b4402d81df0062092a004c0030002001c0218106800f002400181bb000e001400480f300060004768805b00620ab2004c007000a000c0008021001236bc6bd4009800608f40094005800e000400180430012067c00284bb10ca14847e18c2b183e086c25a818f0dfa1c8419e8cde800b00040048c1f185a00bc83f87050d1a004c00281af1fce0cf4610400780060462002c0010006010c0158c1a8007000c149800501e6001c8248003000201bc0048de301ea0a1c147878f01ae00241df8c19067a04fa003c005003a000c1478005010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26042 : (runProg 6 (evenMask 217) (s26042,get4 s26042 0) p26042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h38 h62 h68 h76 h78 h82 h88 h90 h100 h102 h104 h108 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u4 := (R (R (R (R (R Z6750 u18 18) u24 24) u68 68) u82 82) u88 88)
  have u44 := (R (R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88) u108 108)
  have good : Claims4 f s26042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4176 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5215,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2188 u108 108),(R (R Z7175 u18 18) u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3112⟩,⟨⟨Z247,Z4448,Z247,Z247⟩,⟨Z1409,Z5393,Z1409,Z1409⟩,⟨(R u104 Z2495 104),(R (R Z7309 u24 24) u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4773,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1655 u95 95),(R Z5578 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u100 Z2685 100),Z7641,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R (R Z6949 u24 24) u88 88),Z2015,Z2015⟩,(R u104 Z2888 104),Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4244,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1238,Z5252,Z1238,Z1238⟩,⟨(R u44 Z2254 44),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4508,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1479,(R Z5424 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3451⟩,⟨⟨(R u15 Z619 15),Z4797,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1763 u102 102),Z5685,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2739 113),Z7706,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨Z962,(R Z5099 u78 78),Z962,Z962⟩,⟨Z2107,Z6984,Z2107,Z2107⟩,(R u113 Z2952 113),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4304,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1295,Z5295,Z1295,Z1295⟩,⟨(R Z2342 u111 111),(R (R Z7227 u18 18) u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨Z353,Z4638,Z353,Z353⟩,⟨Z1502,Z5488,Z1502,Z1502⟩,⟨(R u113 Z2573 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3524⟩,⟨⟨Z694,(R Z4824 u90 90),Z694,Z694⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),Z5747,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2783,Z7757,Z2783,Z2783⟩,Z3760⟩,⟨⟨(R (R Z1020 u68 68) u82 82),(R Z5142 u78 78),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u44 Z2140 44),Z7025,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3005,Z4024⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u36 36),(R Z4376 u90 90),(R (R (R u4 Z165 4) u12 12) u36 36),(R (R (R u4 Z165 4) u12 12) u36 36)⟩,⟨Z1381,(R Z5329 u90 90),Z1381,Z1381⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z7262 u18 18) u82 82),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),Z4716,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u62 Z1520 62),(R Z5530 u90 90),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u113 Z2634 113),Z7570,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨Z758,Z4886,Z758,Z758⟩,⟨(R u38 Z1934 38),(R (R Z6901 u18 18) u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2837 127),Z7849,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3828⟩,⟨⟨Z1071,(R Z5190 u78 78),Z1071,Z1071⟩,⟨Z2156,(R (R Z7087 u24 24) u88 88),Z2156,Z2156⟩,(R u127 Z3057 127),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4190,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5223 u90 90),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u44 Z2198 44),(R (R Z7180 u18 18) u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u38 Z260 38),Z4464,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u76 Z1428 76),Z5400,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2522 49),Z7321,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3352⟩,⟨⟨(R u79 Z555 79),Z4779,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2691,Z7650,Z2691,Z2691⟩,Z3644⟩,⟨⟨Z917,(R Z5077 u78 78),Z917,Z917⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6955 u24 24) u88 88),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u104 Z2899 104),Z3879⟩⟩,⟨⟨⟨Z35,(R Z4258 u90 90),Z35,Z35⟩,⟨Z1260,Z5256,Z1260,Z1260⟩,⟨Z2300,(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),Z2300,Z2300⟩,(R u62 Z3195 62)⟩,⟨⟨(R u15 Z309 15),Z4534,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1483,(R Z5429 u90 90),Z1483,Z1483⟩,⟨(R u113 Z2540 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u79 Z656 79),Z4809,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),Z5702,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,Z7711,Z2750,Z2750⟩,Z3706⟩,⟨⟨Z966,(R (R Z5108 u78 78) u90 90),Z966,Z966⟩,⟨Z2113,Z6993,Z2113,Z2113⟩,(R u113 Z2958 113),Z3988⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4322,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z5301,Z1307,Z1307⟩,⟨(R Z2347 u111 111),(R (R Z7238 u18 18) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4660,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1508,Z5496,Z1508,Z1508⟩,⟨(R u49 Z2597 49),(R (R Z7531 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3538⟩,⟨⟨(R u15 Z726 15),Z4835,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,Z5835,Z1886,Z1886⟩,⟨(R Z2802 u102 102),Z7765,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3764⟩,⟨⟨Z1025,(R Z5146 u78 78),Z1025,Z1025⟩,⟨Z2144,Z7034,Z2144,Z2144⟩,(R Z3015 u90 90),Z4032⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4394 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1390 u95 95),(R Z5337 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2366 38),(R (R Z7268 u18 18) u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3295 127)⟩,⟨⟨Z476,(R Z4753 u78 78),Z476,Z476⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5538 u90 90),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2647,Z7602,Z2647,Z2647⟩,Z3595⟩,⟨⟨(R u15 Z766 15),(R Z5058 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1944 38),(R (R Z6907 u18 18) u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z2847 127),Z3832⟩,⟨⟨Z1076,Z5196,Z1076,Z1076⟩,⟨Z2169,Z7118,Z2169,Z2169⟩,Z3068,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4210,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R Z5231 u90 90),Z1171,Z1171⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7187 u18 18) u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3124⟩,⟨⟨(R u38 Z265 38),Z4484,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1438,Z5406,Z1438,Z1438⟩,⟨(R u113 Z2527 113),Z7352,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3393⟩,⟨⟨(R u76 Z603 76),Z4784,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5635,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7688,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3672⟩,⟨⟨Z935,(R Z5083 u78 78),Z935,Z935⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6959,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u49 Z2914 49),Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4282,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1280,Z5264,Z1280,Z1280⟩,⟨Z2326,(R (R Z7216 u18 18) u82 82),Z2326,Z2326⟩,(R u62 Z3199 62)⟩,⟨⟨(R u79 Z334 79),Z4542,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1493,Z5450,Z1493,Z1493⟩,⟨(R u49 Z2544 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u79 Z660 79),(R Z4814 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),Z5730,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2762 62),Z7731,(R u62 Z2762 62),(R u62 Z2762 62)⟩,Z3733⟩,⟨⟨(R u4 Z978 4),(R (R Z5113 u78 78) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2125,Z6999,Z2125,Z2125⟩,(R u62 Z2976 62),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4346,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨Z2352,(R (R Z7246 u18 18) u82 82),Z2352,Z2352⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1512,(R Z5510 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2609 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3557⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4846,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1920 u102 102),Z5844,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z7774,Z2806,Z2806⟩,Z3774⟩,⟨⟨Z1051,(R Z5174 u78 78),Z1051,Z1051⟩,⟨(R u44 Z2148 44),(R (R Z7042 u18 18) u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3024 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4404 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,Z5349,Z1395,Z1395⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z7281 u18 18) u82 82),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z489 76),(R Z4757 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5564 u90 90),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R Z2671 u36 36),Z7611,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3615⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5062 u78 78),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1977,(R (R Z6913 u18 18) u82 82),Z1977,Z1977⟩,Z2855,Z3858⟩,⟨⟨Z1096,Z5202,Z1096,Z1096⟩,⟨Z2179,Z7133,Z2179,Z2179⟩,(R u44 Z3087 44),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5243,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2241 u111 111),(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z294 u78 78),Z4498,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1447,Z5413,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3412⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4791,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z7694,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3682⟩,⟨⟨Z950,(R Z5090 u78 78),Z950,Z950⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6974,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u113 Z2940 113),Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4298,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1286 u90 90),Z5288,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2331,(R (R Z7221 u18 18) u82 82),Z2331,Z2331⟩,(R u62 Z3203 62)⟩,⟨⟨(R u79 Z343 79),Z4628,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1497 u95 95),Z5461,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2568 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3506⟩,⟨⟨Z689,(R Z4820 u90 90),Z689,Z689⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5736,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u62 Z2768 62),Z7742,(R u62 Z2768 62),(R u62 Z2768 62)⟩,Z3741⟩,⟨⟨Z1005,(R Z5135 u78 78),Z1005,Z1005⟩,⟨Z2136,Z7008,Z2136,Z2136⟩,(R u62 Z2983 62),Z4008⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4362,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1369,Z5320,Z1369,Z1369⟩,⟨(R u62 Z2358 62),(R (R Z7254 u18 18) u82 82),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u62 Z1516 62),(R Z5524 u90 90),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u113 Z2623 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),Z4855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1930 38),Z5863,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2820 63),Z7813,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3799⟩,⟨⟨Z1058,(R Z5180 u78 78),Z1058,Z1058⟩,⟨(R u44 Z2152 44),(R (R Z7051 u18 18) u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3049 127),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4412 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,Z5367,Z1401,Z1401⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z7290 u18 18) u82 82),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3318⟩,⟨⟨(R u15 Z524 15),Z4769,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1644,(R Z5572 u90 90),Z1644,Z1644⟩,⟨(R u100 Z2679 100),Z7627,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3619⟩,⟨⟨(R u79 Z794 79),(R Z5068 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2004 104),(R (R Z6932 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R (R Z2883 u24 24) u40 40),Z3863⟩,⟨⟨Z1112,Z5206,Z1112,Z1112⟩,⟨(R Z2183 u108 108),Z7169,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3101,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4178 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1127 u82 82),Z5218,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2189,(R (R Z7176 u18 18) u82 82),Z2189,Z2189⟩,Z3115⟩,⟨⟨Z249,Z4450,Z249,Z249⟩,⟨Z1412,Z5394,Z1412,Z1412⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7310 u24 24) u88 88),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3327⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4776,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5581 u90 90),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u100 Z2687 100),Z7642,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5074 u78 78) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2029 u111 111),(R (R Z6950 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u104 Z2891 104),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1239,Z5253,Z1239,Z1239⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,(R Z3175 u126 126)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4522,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1480,(R Z5425 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3452⟩,⟨⟨(R u15 Z621 15),Z4801,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z7708,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩,⟨⟨Z963,(R Z5100 u78 78),Z963,Z963⟩,⟨Z2108,Z6986,Z2108,Z2108⟩,(R u113 Z2953 113),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4306,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1298,Z5296,Z1298,Z1298⟩,⟨(R Z2343 u111 111),(R (R Z7234 u18 18) u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4644,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1503,Z5490,Z1503,Z1503⟩,⟨(R u113 Z2575 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3525⟩,⟨⟨Z695,Z4827,Z695,Z695⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨Z2792,Z7758,Z2792,Z2792⟩,Z3761⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5143 u78 78),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2141,Z7026,Z2141,Z2141⟩,(R Z3012 u126 126),Z4026⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u12 12) u36 36),(R Z4378 u90 90),(R (R (R u4 Z166 4) u12 12) u36 36),(R (R (R u4 Z166 4) u12 12) u36 36)⟩,⟨Z1382,(R Z5333 u90 90),Z1382,Z1382⟩,⟨(R u38 Z2363 38),(R (R Z7263 u18 18) u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3272 63)⟩,⟨⟨Z455,Z4724,Z455,Z455⟩,⟨Z1528,(R Z5534 u90 90),Z1528,Z1528⟩,⟨(R u113 Z2635 113),Z7588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u15 Z760 15),Z4887,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1941 38),(R (R Z6902 u18 18) u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),Z7850,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨Z1072,Z5193,Z1072,Z1072⟩,⟨Z2161,(R (R Z7091 u24 24) u88 88),Z2161,Z2161⟩,(R u127 Z3061 127),(R (R Z4134 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4198 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5224 u90 90),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2229,(R (R Z7184 u18 18) u82 82),Z2229,Z2229⟩,(R Z3121 u108 108)⟩,⟨⟨Z261,Z4470,Z261,Z261⟩,⟨Z1429,Z5401,Z1429,Z1429⟩,⟨(R u49 Z2524 49),Z7333,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨(R u79 Z556 79),Z4780,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2692 100),Z7665,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3647⟩,⟨⟨Z922,(R Z5080 u78 78),Z922,Z922⟩,⟨(R u104 Z2064 104),(R (R Z6956 u24 24) u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u104 Z2902 104),Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4262,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1273,Z5260,Z1273,Z1273⟩,⟨(R Z2316 u47 47),(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u62 Z3196 62)⟩,⟨⟨(R u15 Z320 15),Z4536,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,Z5436,Z1490,Z1490⟩,⟨Z2541,(R (R Z7510 u24 24) u88 88),Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u79 Z657 79),Z4810,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),Z5705,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,Z7727,Z2753,Z2753⟩,Z3710⟩,⟨⟨Z967,(R (R Z5109 u78 78) u90 90),Z967,Z967⟩,⟨Z2115,Z6995,Z2115,Z2115⟩,Z2961,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1309 u18 18),Z5303,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2348,(R (R Z7240 u18 18) u82 82),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z414 1),Z4664,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u62 Z1509 62),Z5503,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u49 Z2598 49),(R (R Z7542 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩,⟨⟨(R u15 Z731 15),Z4836,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,Z5839,Z1912,Z1912⟩,⟨(R (R Z2803 u102 102) u126 126),Z7766,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,Z3765⟩,⟨⟨Z1045,(R Z5165 u78 78),Z1045,Z1045⟩,⟨Z2145,Z7036,Z2145,Z2145⟩,(R (R Z3016 u90 90) u126 126),Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4396 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1392 u95 95),(R Z5338 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2367 62),(R (R Z7269 u18 18) u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u127 Z3296 127)⟩,⟨⟨Z478,(R (R Z4754 u78 78) u90 90),Z478,Z478⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z5539 u90 90),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨Z2665,Z7604,Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u15 Z767 15),(R (R Z5059 u78 78) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z6908 u18 18) u82 82),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,(R u127 Z2849 127),Z3842⟩,⟨⟨Z1084,Z5197,Z1084,Z1084⟩,⟨Z2170,Z7122,Z2170,Z2170⟩,Z3071,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5232 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u63 (R u62 Z3127 62) 63)⟩,⟨⟨(R u38 Z267 38),Z4488,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u76 Z1439 76),Z5408,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2528 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3395⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4785 u90 90),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5640,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7689,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3675⟩,⟨⟨Z941,(R Z5084 u78 78),Z941,Z941⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6962,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u49 Z2920 49),Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4284,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1282 u90 90),Z5265,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,(R (R Z7217 u18 18) u82 82),Z2327,Z2327⟩,(R u62 Z3200 62)⟩,⟨⟨(R u79 Z335 79),Z4544,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1494 u95 95),Z5451,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2546 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3467⟩,⟨⟨(R Z669 u78 78),(R Z4815 u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1800 100),Z5732,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u62 Z2764 62),Z7733,(R u62 Z2764 62),(R u62 Z2764 62)⟩,Z3735⟩,⟨⟨(R u4 Z980 4),(R Z5124 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2133,Z7000,Z2133,Z2133⟩,(R u62 Z2977 62),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4348,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1361,Z5308,Z1361,Z1361⟩,⟨(R u38 Z2353 38),(R (R Z7247 u18 18) u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3264⟩,⟨⟨(R u65 Z437 65),Z4684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u62 Z1513 62),(R Z5515 u90 90),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u49 Z2610 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u79 Z742 79),Z4847,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z5847,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),Z7775,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3793⟩,⟨⟨Z1052,(R Z5175 u78 78),Z1052,Z1052⟩,⟨(R u44 Z2149 44),(R (R Z7043 u18 18) u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3025 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4406 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1396,Z5350,Z1396,Z1396⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z7287 u18 18) u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z500 76),(R Z4764 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1629 u31 31),(R Z5566 u90 90),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R Z2672 u36 36),Z7619,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3616⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5065 u78 78),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z6914 u18 18) u82 82),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,Z2859,Z3860⟩,⟨⟨(R (R Z1102 u18 18) u24 24),Z5203,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2180,Z7136,Z2180,Z2180⟩,(R u44 Z3091 44),(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4238,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1181 u95 95),Z5244,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u44 Z2243 44),(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4500,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1470 u31 31),Z5415,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2532 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3417⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4793,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1736 u36 36),Z5659,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2732 113),Z7695,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3684⟩,⟨⟨Z953,(R Z5091 u78 78),Z953,Z953⟩,⟨Z2083,Z6978,Z2083,Z2083⟩,(R u113 Z2943 113),Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4299,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1289,Z5289,Z1289,Z1289⟩,⟨Z2338,(R (R Z7223 u18 18) u82 82),Z2338,Z2338⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z344 79),Z4630,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1499 u95 95),Z5481,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2569 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3514⟩,⟨⟨Z690,(R Z4821 u90 90),Z690,Z690⟩,⟨(R u100 Z1847 100),Z5740,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u38 Z2769 38),Z7744,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3756⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5136 u78 78),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u44 Z2137 44),Z7010,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u62 Z2984 62),Z4018⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4364,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1371,Z5323,Z1371,Z1371⟩,⟨(R u38 Z2359 38),(R (R Z7255 u18 18) u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨(R u65 Z447 65),Z4698,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1517,(R Z5526 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2624 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),Z4856,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1931 38),Z5866,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2823 63),Z7817,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3823⟩,⟨⟨Z1059,(R Z5183 u78 78),Z1059,Z1059⟩,⟨Z2153,(R (R Z7052 u18 18) u82 82),Z2153,Z2153⟩,(R u127 Z3050 127),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4424,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1403,Z5369,Z1403,Z1403⟩,⟨Z2454,(R (R Z7291 u18 18) u82 82),Z2454,Z2454⟩,Z3319⟩,⟨⟨(R u15 Z531 15),(R Z4770 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1645,(R Z5573 u90 90),Z1645,Z1645⟩,⟨(R u100 Z2681 100),Z7629,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3620⟩,⟨⟨Z811,(R Z5069 u78 78),Z811,Z811⟩,⟨(R u104 Z2007 104),(R (R Z6946 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R (R Z2884 u24 24) u40 40),Z3866⟩,⟨⟨Z1122,(R Z5208 u90 90),Z1122,Z1122⟩,⟨(R Z2184 u108 108),Z7172,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3106,(R Z4170 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4180 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5220,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u44 Z2191 44),(R (R Z7177 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u38 Z251 38),Z4452,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1425,Z5397,Z1425,Z1425⟩,⟨(R u49 Z2509 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),Z4777,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5582 u90 90),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u100 Z2689 100),Z7644,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5075 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6951 u24 24) u88 88),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2896,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1248,Z5254,Z1248,Z1248⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,(R u62 Z3182 62)⟩,⟨⟨Z300,Z4524,Z300,Z300⟩,⟨Z1481,(R Z5427 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨(R u15 Z622 15),Z4802,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),Z5690,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),Z7709,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨Z964,(R (R Z5103 u78 78) u90 90),Z964,Z964⟩,⟨Z2110,Z6989,Z2110,Z2110⟩,(R u113 Z2955 113),Z3982⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4314 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1301,Z5299,Z1301,Z1301⟩,⟨(R Z2344 u111 111),(R (R Z7235 u18 18) u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u104 Z383 104),Z4652,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u62 Z1504 62),Z5491,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2593 u82 82),(R (R Z7529 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3533⟩,⟨⟨Z696,Z4831,Z696,Z696⟩,⟨(R u38 Z1873 38),Z5819,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2800 u102 102) u126 126),Z7763,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3762⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5144 u78 78),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2142,Z7031,Z2142,Z2142⟩,(R (R Z3013 u90 90) u126 126),Z4028⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u12 12) u36 36),(R Z4380 u90 90),(R (R (R u4 Z167 4) u12 12) u36 36),(R (R (R u4 Z167 4) u12 12) u36 36)⟩,⟨(R Z1388 u95 95),(R Z5334 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2364 62),(R (R Z7264 u18 18) u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u63 Z3273 63)⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5535 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2636 113),Z7591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3593⟩,⟨⟨(R u15 Z761 15),Z4901,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1942 38),(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z2841 127),Z3830⟩,⟨⟨Z1074,(R Z5194 u90 90),Z1074,Z1074⟩,⟨Z2167,(R (R Z7092 u24 24) u88 88),Z2167,Z2167⟩,(R u127 Z3062 127),(R (R Z4136 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4202,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5228 u90 90),Z1167,Z1167⟩,⟨Z2230,(R (R Z7185 u18 18) u82 82),Z2230,Z2230⟩,(R Z3122 u108 108)⟩,⟨⟨(R u38 Z262 38),Z4472,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u76 Z1430 76),Z5404,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2525 113),Z7335,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3359⟩,⟨⟨(R u79 Z557 79),Z4781,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5629,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2693 100),Z7683,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3651⟩,⟨⟨Z924,(R Z5081 u78 78),Z924,Z924⟩,⟨(R u104 Z2065 104),(R (R Z6957 u24 24) u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R Z2907 u88 88),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4266,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1274,Z5261,Z1274,Z1274⟩,⟨(R Z2318 u47 47),(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u62 Z3197 62)⟩,⟨⟨(R u79 Z328 79),Z4538,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1491,Z5443,Z1491,Z1491⟩,⟨(R u49 Z2542 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3462⟩,⟨⟨(R u79 Z658 79),Z4811,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1796 100),Z5727,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u62 Z2755 62),Z7728,(R u62 Z2755 62),(R u62 Z2755 62)⟩,Z3725⟩,⟨⟨Z969,(R (R Z5111 u78 78) u90 90),Z969,Z969⟩,⟨Z2116,Z6997,Z2116,Z2116⟩,Z2965,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4328,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1310 u18 18),Z5304,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u38 Z2350 38),(R (R Z7244 u18 18) u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z415 1),Z4668,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u62 Z1510 62),Z5506,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u49 Z2606 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3542⟩,⟨⟨(R u15 Z732 15),Z4842,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z5840,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u102 102) u126 126),Z7767,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z3767⟩,⟨⟨Z1046,(R Z5172 u78 78),Z1046,Z1046⟩,⟨Z2146,(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),Z2146,Z2146⟩,(R (R Z3017 u90 90) u126 126),Z4036⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4400 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1393 u95 95),Z5341,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z7270 u18 18) u82 82),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z481 u12 12),(R Z4755 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1606,(R Z5540 u90 90),Z1606,Z1606⟩,⟨(R Z2668 u36 36),Z7606,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3613⟩,⟨⟨(R u15 Z768 15),(R Z5060 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6909 u18 18) u82 82),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u127 Z2850 127),Z3848⟩,⟨⟨Z1085,Z5200,Z1085,Z1085⟩,⟨Z2171,Z7127,Z2171,Z2171⟩,(R u44 Z3083 44),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5236,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7191 u18 18) u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u63 (R u62 Z3128 62) 63)⟩,⟨⟨Z276,Z4492,Z276,Z276⟩,⟨(R u76 Z1440 76),Z5409,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2529 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3397⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4787,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5644,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7691,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3677⟩,⟨⟨Z948,(R Z5085 u78 78),Z948,Z948⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6965,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u49 Z2921 49),Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4294,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1283 u90 90),Z5266,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2328,(R (R Z7218 u18 18) u82 82),Z2328,Z2328⟩,(R u62 Z3201 62)⟩,⟨⟨(R u79 Z340 79),Z4546,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1495 u95 95),Z5457,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2547 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3498⟩,⟨⟨Z680,(R Z4818 u90 90),Z680,Z680⟩,⟨(R u100 Z1801 100),Z5734,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u38 Z2765 38),Z7739,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3738⟩,⟨⟨(R u4 Z990 4),(R Z5127 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2134,Z7001,Z2134,Z2134⟩,(R u62 Z2978 62),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1364 u31 31),Z5310,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R Z7249 u18 18) u82 82),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1514,(R Z5517 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2621 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3563⟩,⟨⟨(R u79 Z743 79),Z4851,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z5850,Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z7806,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩,⟨⟨Z1053,(R Z5176 u78 78),Z1053,Z1053⟩,⟨(R u44 Z2150 44),(R (R Z7044 u18 18) u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3037 63),Z4044⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4408 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1398,Z5359,Z1398,Z1398⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z7288 u18 18) u82 82),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,(R Z3316 u126 126)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4766 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5568 u90 90),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R Z2673 u36 36),Z7620,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3617⟩,⟨⟨(R u79 Z792 79),(R Z5066 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6915 u18 18) u82 82),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R Z2880 u40 40),Z3861⟩,⟨⟨Z1110,Z5204,Z1110,Z1110⟩,⟨Z2181,Z7159,Z2181,Z2181⟩,Z3093,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R u44 Z2245 44),(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z296 u102 102),Z4502,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1471 u31 31),(R Z5419 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2533 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3418⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4795,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u100 Z1752 100),Z5660,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2733 113),Z7696,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩,⟨⟨Z960,(R Z5095 u78 78),Z960,Z960⟩,⟨Z2104,Z6980,Z2104,Z2104⟩,(R u113 Z2946 113),Z3931⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4300,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1292,Z5292,Z1292,Z1292⟩,⟨Z2339,(R (R Z7224 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z346 79),Z4634,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1500,Z5484,Z1500,Z1500⟩,⟨(R u113 Z2570 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3517⟩,⟨⟨Z691,(R Z4822 u90 90),Z691,Z691⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5744,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u62 Z2771 62),Z7746,(R u62 Z2771 62),(R u62 Z2771 62)⟩,Z3758⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5140 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u44 Z2138 44),Z7012,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z2989,Z4020⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u12 12) u36 36),(R Z4372 u90 90),(R (R (R u4 Z163 4) u12 12) u36 36),(R (R (R u4 Z163 4) u12 12) u36 36)⟩,⟨Z1375,(R Z5327 u90 90),Z1375,Z1375⟩,⟨(R u62 Z2360 62),(R (R Z7256 u18 18) u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z449 65),Z4704,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u62 Z1518 62),(R Z5528 u90 90),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u113 Z2632 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩,⟨⟨(R u79 Z751 79),Z4857,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),Z5869,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),Z7839,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩,⟨⟨Z1063,(R Z5187 u78 78),Z1063,Z1063⟩,⟨Z2154,(R (R Z7084 u24 24) u88 88),Z2154,Z2154⟩,(R u127 Z3051 127),(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4426,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1405,Z5370,Z1405,Z1405⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7292 u18 18) u82 82),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4771,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5574 u90 90),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u100 Z2683 100),Z7633,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5070 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),(R (R Z6947 u24 24) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R (R Z2885 u24 24) u40 40),Z3868⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5211,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z7173 u18 18) u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3108,(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z5222 u90 90),Z1129,Z1129⟩,⟨(R u44 Z2192 44),(R (R Z7178 u18 18) u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3119⟩,⟨⟨Z258,Z4456,Z258,Z258⟩,⟨(R u76 Z1426 76),Z5399,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2515 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3351⟩,⟨⟨(R u79 Z551 79),Z4778,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,(R Z5584 u90 90),Z1659,Z1659⟩,⟨(R u100 Z2690 100),Z7648,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5076 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6953 u24 24) u88 88),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u104 Z2897 104),Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4254,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1259,Z5255,Z1259,Z1259⟩,⟨Z2295,(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),Z2295,Z2295⟩,(R u62 Z3194 62)⟩,⟨⟨(R u15 Z308 15),Z4528,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1482,(R Z5428 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u15 Z634 15),Z4806,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),Z5695,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),Z7710,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩,⟨⟨Z965,(R (R Z5104 u78 78) u90 90),Z965,Z965⟩,⟨Z2112,Z6992,Z2112,Z2112⟩,(R u113 Z2956 113),Z3986⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4318,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1304,Z5300,Z1304,Z1304⟩,⟨(R Z2345 u111 111),(R (R Z7237 u18 18) u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u104 Z394 104),Z4656,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u62 Z1507 62),Z5492,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2594,(R (R Z7530 u24 24) u88 88),Z2594,Z2594⟩,Z3536⟩,⟨⟨Z697,Z4832,Z697,Z697⟩,⟨(R u38 Z1875 38),Z5830,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2801 u126 126),Z7764,(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3763⟩,⟨⟨Z1023,(R Z5145 u78 78),Z1023,Z1023⟩,⟨Z2143,Z7032,Z2143,Z2143⟩,(R (R Z3014 u90 90) u126 126),Z4030⟩⟩,⟨⟨⟨Z194,(R Z4392 u90 90),Z194,Z194⟩,⟨(R Z1389 u95 95),(R Z5336 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z7266 u18 18) u82 82),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,(R u63 Z3274 63)⟩,⟨⟨Z465,(R Z4752 u78 78),Z465,Z465⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z5536 u90 90),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨Z2645,Z7597,Z2645,Z2645⟩,Z3594⟩,⟨⟨(R u15 Z762 15),(R Z5057 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1943 38),(R (R Z6906 u18 18) u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z2846 127),Z3831⟩,⟨⟨Z1075,Z5195,Z1075,Z1075⟩,⟨Z2168,(R (R Z7094 u24 24) u88 88),Z2168,Z2168⟩,(R u127 Z3063 127),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R Z5229 u90 90),Z1168,Z1168⟩,⟨Z2235,(R (R Z7186 u18 18) u82 82),Z2235,Z2235⟩,(R Z3123 u108 108)⟩,⟨⟨(R u38 Z263 38),Z4482,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u76 Z1437 76),Z5405,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2526 113),Z7339,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩,⟨⟨(R u76 Z594 76),Z4782,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5634,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2695,Z7687,Z2695,Z2695⟩,Z3671⟩,⟨⟨Z934,(R Z5082 u78 78),Z934,Z934⟩,⟨(R u104 Z2066 104),(R (R Z6958 u24 24) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2912,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4270,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1277,Z5262,Z1277,Z1277⟩,⟨(R Z2319 u47 47),(R (R Z7215 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u62 Z3198 62)⟩,⟨⟨(R u79 Z331 79),Z4540,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1492,Z5447,Z1492,Z1492⟩,⟨(R u49 Z2543 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3464⟩,⟨⟨(R u79 Z659 79),(R Z4813 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),Z5729,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2756 38),Z7729,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3729⟩,⟨⟨Z970,(R (R Z5112 u78 78) u90 90),Z970,Z970⟩,⟨Z2122,Z6998,Z2122,Z2122⟩,(R u62 Z2972 62),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4340,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1311,Z5305,Z1311,Z1311⟩,⟨(R u62 Z2351 62),(R (R Z7245 u18 18) u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),Z4676,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1511,(R Z5509 u90 90),Z1511,Z1511⟩,⟨(R u49 Z2608 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3553⟩,⟨⟨(R u15 Z735 15),Z4843,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z5843,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u102 102) u126 126),Z7768,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,Z3773⟩,⟨⟨Z1048,(R Z5173 u78 78),Z1048,Z1048⟩,⟨(R u44 Z2147 44),(R (R Z7040 u18 18) u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3018,Z4038⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4402 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,Z5348,Z1394,Z1394⟩,⟨Z2375,(R (R Z7280 u18 18) u82 82),Z2375,Z2375⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z483 u12 12),(R Z4756 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5563 u90 90),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R Z2670 u36 36),Z7609,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3614⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5061 u78 78),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z6911 u18 18) u82 82),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨Z1086,Z5201,Z1086,Z1086⟩,⟨Z2172,Z7131,Z2172,Z2172⟩,(R u44 Z3085 44),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5241,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7192 u18 18) u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨Z285,Z4496,Z285,Z285⟩,⟨(R Z1442 u90 90),Z5412,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2530 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4788,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5647,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z7693,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3680⟩,⟨⟨Z949,(R Z5086 u78 78),Z949,Z949⟩,⟨(R u104 Z2076 104),Z6972,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u49 Z2932 49),Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4297,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1285 u90 90),Z5285,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,(R (R Z7219 u18 18) u82 82),Z2330,Z2330⟩,(R u62 Z3202 62)⟩,⟨⟨(R u79 Z341 79),Z4548,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1496 u95 95),Z5460,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3505⟩,⟨⟨Z688,(R Z4819 u90 90),Z688,Z688⟩,⟨Z1817,Z5735,Z1817,Z1817⟩,⟨(R u62 (R u38 Z2767 38) 62),Z7740,(R u62 (R u38 Z2767 38) 62),(R u62 (R u38 Z2767 38) 62)⟩,Z3739⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5134 u78 78),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2135,Z7007,Z2135,Z2135⟩,Z2981,Z4006⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4356,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1366 u31 31),(R Z5313 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2357 38),(R (R Z7251 u18 18) u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u65 Z441 65),Z4694,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 Z1515 62),(R Z5521 u90 90),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u113 Z2622 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3566⟩,⟨⟨(R u79 Z744 79),Z4854,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1929 38),Z5860,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),Z7807,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3797⟩,⟨⟨Z1057,(R Z5178 u78 78),Z1057,Z1057⟩,⟨(R u44 Z2151 44),(R (R Z7050 u18 18) u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3045 127),(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4410 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1399,Z5360,Z1399,Z1399⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R Z7289 u18 18) u82 82),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3317⟩,⟨⟨Z512,Z4768,Z512,Z512⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5569 u90 90),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨Z2678,Z7622,Z2678,Z2678⟩,Z3618⟩,⟨⟨(R u79 Z793 79),(R Z5067 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6916 u18 18) u82 82),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R (R Z2882 u24 24) u40 40),Z3862⟩,⟨⟨Z1111,Z5205,Z1111,Z1111⟩,⟨Z2182,Z7162,Z2182,Z2182⟩,Z3099,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4242,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1236,Z5247,Z1236,Z1236⟩,⟨(R u44 Z2248 44),(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4504,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1478,(R Z5420 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨Z618,Z4796,Z618,Z618⟩,⟨(R u100 Z1753 100),Z5661,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2738 113),Z7697,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩,⟨⟨Z961,(R Z5098 u78 78),Z961,Z961⟩,⟨Z2105,Z6983,Z2105,Z2105⟩,(R u113 Z2947 113),Z3963⟩⟩,⟨⟨⟨Z88,Z4302,Z88,Z88⟩,⟨Z1294,Z5294,Z1294,Z1294⟩,⟨Z2340,(R (R Z7226 u18 18) u82 82),Z2340,Z2340⟩,(R u63 Z3237 63)⟩,⟨⟨Z349,Z4636,Z349,Z349⟩,⟨Z1501,Z5486,Z1501,Z1501⟩,⟨(R u113 Z2572 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3521⟩,⟨⟨Z693,(R Z4823 u90 90),Z693,Z693⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5745,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u62 (R u38 Z2773 38) 62),Z7755,(R u62 (R u38 Z2773 38) 62),(R u62 (R u38 Z2773 38) 62)⟩,Z3759⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5141 u78 78),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u44 Z2139 44),Z7014,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z2994,Z4022⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u36 36),(R Z4374 u90 90),(R (R u4 Z164 4) u36 36),(R (R u4 Z164 4) u36 36)⟩,⟨Z1376,(R Z5328 u90 90),Z1376,Z1376⟩,⟨Z2361,(R (R Z7261 u18 18) u82 82),Z2361,Z2361⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),Z4712,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u62 Z1519 62),(R Z5529 u90 90),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u113 Z2633 113),Z7568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4885,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 Z1933 38),(R (R Z6887 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2834 127),Z7841,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3827⟩,⟨⟨Z1070,(R Z5188 u78 78),Z1070,Z1070⟩,⟨Z2155,(R (R Z7085 u24 24) u88 88),Z2155,Z2155⟩,(R u127 Z3056 127),(R Z4130 u78 78)⟩⟩,⟨⟨⟨Z244,Z4444,Z244,Z244⟩,⟨Z1407,Z5371,Z1407,Z1407⟩,⟨(R u104 Z2494 104),(R (R Z7307 u24 24) u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4772,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5577 u90 90),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨Z2684,Z7640,Z2684,Z2684⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2010 104),(R (R Z6948 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2886,Z3873⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5214,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2186 u108 108),(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3110,(R Z4174 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26042 ok26042)
