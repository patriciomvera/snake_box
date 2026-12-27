import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 1098981670956695612) (lf 57349)) (node (lf 1008911880453062800) (lf 79172890460176) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15839346884) (lf 1134999473396580392) (lf 15839346884) (lf 15839346884)) (node (lf 1941739) (lf 666607517010395144) (lf 1941739) (lf 1941739))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 8043708236831480463376) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 9298239977124063477814) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 97866467393556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 16107044888) (lf 3825655849) (lf 3825655849)) (node (lf 999919527894007962) (lf 14228062292) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975676) (lf 107763548586026) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 131951865233436) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 666609717040283660) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 127557845188696) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3293533) (lf 1044953867785797712) (lf 1204363)) (node (lf 127005875314855) (lf 6862945479326081286160) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532684431) (lf 8855301942174068244526) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 7969741112153366380552) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 864780748316999696) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362412049) (lf 9298239956233342550032) (lf 4362412049) (lf 4362412049)) (node (lf 1098997070630109380) (lf 8265105217603160948794) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577650871) (lf 9002812830075578630164) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 878307492130979886) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 1080987063388209176) (lf 12416630952) (lf 12416630952)) (node (lf 12839492372788973043740) (lf 16912449656) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 103366441533496) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 16107724912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 81370236551188) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 972868784883367974) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 7046897705) (lf 9297942718657935556624) (lf 7046897705) (lf 7046897705)) (node (lf 47834460741651) (lf 8265105211006091182126) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991999184976) (lf 7453151215494289850380) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301739535) (lf 89620666875928) (lf 5301739535) (lf 5301739535)) (node (lf 4094107699) (lf 837765192095219736) (lf 4094107699) (lf 4094107699)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 9002893894868871446548) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 981891933365026870) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 7822203199355556839452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958062240) (lf 8265123246295321624660) (lf 123709958062240) (lf 123709958062240)) (node (lf 8658034753) (lf 129754989428796) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 1008923975214694486) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 8855256902879259574312) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582820) (lf 16375513183) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522875) (lf 846774592655032370) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 7822284257551779889168) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 113261912113206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 828739302619283468) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 131952334995480) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 927843783054671896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584173080) (lf 1008911877701107776) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 68727329366109) (lf 97867675353126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107210760) (lf 1008913531397734458) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187741) (lf 9297978754052024352796) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 9298167939321234718810) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 115462277578826) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 131952335061104) (lf 2214830105) (lf 2214830105)) (node (lf 50033081278475) (lf 123156577386536) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 909828285973217336) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 1098981670956793916) (lf 155659)) (node (lf 417827) (lf 6862891436130552741904) (lf 417827) (lf 417827)) (node (lf 129755929673868) (lf 7896026214343152943150) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980517101) (lf 97865662087176) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 954842293893496848) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 116560715481146) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706416615636) (lf 108861583835156) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10403094675) (lf 1080971123422527516) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 981897974504865816) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 131955757547606) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 129753781469226) (lf 1056891) (lf 1056891))) (node (node (lf 51129237069837) (lf 107215269593152) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557171361) (lf 8043708243428550230044) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611204) (lf 891789698409218060) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 16375513180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 134148203970640) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 8264898028930557345808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998018190) (lf 116559910174766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 7969822176946659196936) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369155862459121680) (lf 10469212184) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1098995421161226388) (lf 981886981401952314) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528305946681) (lf 828743701471100948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5704491029) (lf 1008901984982138926) (lf 5704491029) (lf 5704491029)) (node (lf 94902964506261946789871642) (lf 1135039055815114776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 8043744299713359953998) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 12348686392) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 6715398561528040243240) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 13154115652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391797) (lf 1098969576328790054) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 7822239221555506102288) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020455122562727954) (lf 981880384332185646) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124990184) (lf 91268860657676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745239183) (lf 102265520603160) (lf 11745239183) (lf 11745239183)) (node (lf 7852236851) (lf 1008901980485435416) (lf 7852236851) (lf 7852236851)) (node (lf 1777753) (lf 7896134310629814681664) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 7969903248337021779988) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 107214598504502) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1008922872817385556) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 118760409858116) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 1135024766928781398) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 8264979106917989695528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582760) (lf 972885278027612228) (lf 131957033582760) (lf 131957033582760)) (node (lf 3440961) (lf 7453331383668640809016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 15771984011) (lf 8855301925681393827856) (lf 15771984011) (lf 15771984011)) (node (lf 51133264076883) (lf 131953610063926) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 846753701128798220) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 138551552344088) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 102262634922008) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687700) (lf 1135012667536113728) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672658419804) (lf 108862791794726) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378251) (lf 107214866939962) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021021) (lf 837755300651417628) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 9298240000213807661152) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 134153975529546) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 138551552344184) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 8265069178910537269288) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234301610) (lf 1062968266563772504) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 1044936275599687736) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7969939303522319876164) (lf 1138821)) (node (lf 1368103) (lf 7822122127965194256400) (lf 1368103) (lf 1368103)) (node (lf 61028331806795) (lf 102266258800686) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484325) (lf 111059801817096) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 123156241842243) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 963849493148254224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 131953878499386) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147479) (lf 118757188632596) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 1135023662652096536) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 131956025983066) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 107764085456946) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 14362632278) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151800) (lf 8855392004271011168284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 76972190040076) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 6936804525309719674918) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1098993765584699474) (lf 4630585349)) (node (lf 1384489) (lf 6715398548333900709904) (lf 1384489) (lf 1384489)) (node (lf 62127843434513) (lf 131953073193006) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 972852292208951304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279629) (lf 1008895936393117712) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 85769960259608) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254355) (lf 9298167921729048674362) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 7453331363877431509012) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 954848892909928580) (lf 107214061633582) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 7895963154052764991516) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 9298122896727891165262) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 127555697705016) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846764701413228684) (lf 1080977173353726030) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459221259480481796) (lf 8264925063722461151272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 778320) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 882798991627550762) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 127555698237606) (lf 819734305072136208) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361361107) (lf 1080959576134516782) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 108861046964236) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 1597464) (lf 11745222791) (lf 11745222791)) (node (lf 7852204053) (lf 837769590141796376) (lf 7852204053) (lf 7852204053)) (node (lf 53332287348761) (lf 8855392024062220468288) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 972858889278717972) (lf 16846250203) (lf 16846250203))) (node (node (lf 48930482233365) (lf 12482723875) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094124061) (lf 7084369465202851627036) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 8265123247394833252438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 111063962566726) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 119859854639194) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 7822284270745919422504) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 846777891189915704) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906349227) (lf 116557896908816) (lf 15906349227) (lf 15906349227)) (node (lf 51132995625029) (lf 8855392018564662329398) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566579) (lf 76971988615180) (lf 8389566579) (lf 8389566579))) (node (node (lf 720655664502898824) (lf 878304192388087836) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1080969471201902616) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 123159127523406) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 118758396592166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85232590957988797898440714) (lf 12886237248) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091037) (lf 8265006121918684200988) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 630578720997998600) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 15570108496) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 819734300642705424) (lf 6509830161) (lf 6509830161)) (node (lf 13893197963) (lf 8265105207707556298792) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 76974940848136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 8707836081472738623544) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1098986069003305028) (lf 1138823)) (node (lf 100617059377319) (lf 702640714760290320) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 105564793733166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 9127559176) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206973497100812292) (lf 756694357259911184) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583686697) (lf 8855446040869469945872) (lf 7583686697) (lf 7583686697)) (node (lf 134704738771141) (lf 8265096210403906191418) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880279) (lf 134150351650836) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 1135024762163740696) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 15033368672) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 118759201898546) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 15033720928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 8265123215508996046876) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 882786897200971796) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 8560118003799113007142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 7895990169053459496976) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513271052884099088) (lf 927837188803641390) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 972852292477452296) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155205) (lf 89619862323216) (lf 1155205) (lf 1155205)) (node (lf 1089973376620322978) (lf 11274616856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415315) (lf 113262583201856) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747780) (lf 864791194952532022) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393259) (lf 6862972507520915324956) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537184) (lf 9298167932724164952142) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 12617121852) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 1008922877850550356) (lf 270359) (lf 270359)) (node (lf 14295801989) (lf 7084369471799921393704) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044840) (lf 14967046232) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359035) (lf 1098971775352143914) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 11208417415) (lf 11208417415)) (node (lf 127555698237576) (lf 8264979093723850162192) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953375891) (lf 8855274924974350483510) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 118756651761676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 117660831105048) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966112276) (lf 1080963973643681816) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526426865689) (lf 963875881427320896) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 945837291782946836) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 927848738104918074) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389140541) (lf 7896026204447548293148) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 8855446079352376918102) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 13288308806) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 123156242038880) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 113260972589096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 972888576562495562) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 7969876246530466807864) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 15839232170) (lf 131951059927056) (lf 15839232170) (lf 15839232170)) (node (lf 46734814781461) (lf 8855446061760190873654) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 972854491500707852) (lf 8389566565) (lf 8389566565))) (node (node (lf 87970662154376) (lf 927831143905607708) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 14227767320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 117661971955796) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 134151559610406) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698127515) (lf 963875884313002048) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 116558702215196) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 972852292678778888) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 14093615186) (lf 3408153) (lf 3408153))) (node (node (lf 15100813469) (lf 954842291477086224) (lf 15100813469) (lf 15100813469)) (node (lf 15906463941) (lf 1008898683561574440) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868452) (lf 7969624018563054534664) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490127) (lf 972880879511273532) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 8560262131081817030716) (lf 90117)) (node (lf 1335331) (lf 1134986279256260624) (lf 1335331) (lf 1335331)) (node (lf 13557596300) (lf 6863008546213539004462) (lf 13557596300) (lf 13557596300)) (node (lf 139104396091621) (lf 8559955857719852957704) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 3154468903) (lf 9298086833846011674640) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 105565599039546) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 101165002326036) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 5570256915) (lf 5570256915)) (node (lf 3825655833) (lf 983064) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967331868826) (lf 138552693194836) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 108863060230186) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 105561169854499) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 10469965852) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 765688908842614796) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 129756868477016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3342685) (lf 1098997064119550032) (lf 1597579)) (node (lf 100617059360903) (lf 7084306408210998558736) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 864786794020339758) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 7969759126551875895304) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 878307490117713936) (lf 9731940491) (lf 9731940491)) (node (lf 7583834153) (lf 1134986279257047056) (lf 7583834153) (lf 7583834153)) (node (lf 972894631594852500) (lf 8855401027962940342330) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528440393833) (lf 6936804515414115024916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677893637) (lf 11678277678) (lf 1677893637) (lf 1677893637)) (node (lf 12886417576) (lf 123153356161048) (lf 12886417576) (lf 12886417576)) (node (lf 1826911) (lf 8043735292514105196622) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 107764488110136) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 1335416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 1080949680529866780) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1044916484390510612) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 91265639776294) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 6863008529720864587792) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020456222141603906) (lf 8855401021365870575662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 666609716033650700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 107212852920344) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 864786790262095896) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061571222) (lf 131954281152576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 7969885233938512265236) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 1008906383028650038) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 7895990175650529263644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 981901275053113428) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969249) (lf 134153036005436) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 1008923977362178134) (lf 778263) (lf 778263)) (node (lf 12027736550504854511682) (lf 819747499211669544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080992019110461608) (lf 909828284765167672) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 9002857882564526833714) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 116560447045686) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 7969822179145682452492) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957261) (lf 131954482479128) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 981886979388424216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 9298167925027583557696) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329366077) (lf 101166210285606) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107194376) (lf 1080966176089964602) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139101174472891) (lf 7084387479601361141788) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 9298239996915272777818) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 118760812511306) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 131954482544752) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 131952670539816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 1062964968028889170) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 9002920936257845018680) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 8707908141265799938108) (lf 286739)) (node (lf 1368227) (lf 7084252365015470014480) (lf 1368227) (lf 1368227)) (node (lf 15839297676) (lf 8264961095818015064110) (lf 15839297676) (lf 15839297676)) (node (lf 16980517101) (lf 101164197019656) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 89620667195420) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 9298113855443775946768) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 117660227125306) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 111060607123476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 89620667629596) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1008919572671741976) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 14362280022) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 134151828045866) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569883) (lf 1135012670153392192) (lf 51131384569883) (lf 51131384569883)) (node (lf 141300197728441) (lf 9298086840443081441308) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 909804096918732812) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 129757942218856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1099005860212703312) (lf 1089541)) (node (lf 8486285992611741450374) (lf 8855193839290336739344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 117659421818926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 9002839845076273135624) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 954870333050617872) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 981870486713761816) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 9298140900131284402234) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 66527500640313) (lf 8560117993903508357140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117108525670547) (lf 1008913530592428078) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665770) (lf 138546787581976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 8265105228598277226574) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 115461069619256) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 954876383787122766) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 6862972514117985091624) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 13288128575) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 828755795293700138) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 7896026197850478526480) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 8855446057362144362542) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541484) (lf 97865930522636) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892722831) (lf 107214866432024) (lf 13892722831) (lf 13892722831)) (node (lf 7852154901) (lf 1080959575597105176) (lf 7852154901) (lf 7852154901)) (node (lf 66526426882133) (lf 8043708263219759530048) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 909808494763917332) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 783712105122873372) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 9298167936022699835476) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 13154091076) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 1008926176385433690) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 8855274917277769089064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033566376) (lf 107758515617860) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506497) (lf 846777890384609336) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082649227) (lf 864770301345923088) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369477) (lf 12214796342) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 8560136003903971360780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 12885426200) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564376788) (lf 116562057658446) (lf 14564376788) (lf 14564376788)) (node (lf 114852675792889672658419772) (lf 111061815083046) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 1135009371618508858) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 9297996768450533867548) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 1135030259722158176) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 14093533264) (lf 3326217) (lf 3326217))) (node (node (lf 4362346521) (lf 702640708586242064) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 8855392010868080934952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 127550328922204) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 1062950674377605176) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 9002956971651933814852) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 8043483056850111528976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535523139599) (lf 8264979110216524578862) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941733) (lf 9127460872) (lf 1941733) (lf 1941733))) (node (node (lf 15944059559947) (lf 89619861536784) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 9298122862643030704144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 12483231802) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 9932865556) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 783718705078321192) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 981902372551442456) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605853) (lf 14630715482) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 108863597101106) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 14362894422) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 9298113862040845713436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 1044912086343999500) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 7453313359374526644262) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1062977062656868444) (lf 1409392645)) (node (lf 3825541159) (lf 7084333429808762830864) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192721) (lf 11677925422) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 74772965359624) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 1008913528579162128) (lf 1187981) (lf 1187981)) (node (lf 133602945163411) (lf 1134992876326060056) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587159) (lf 1080966173204283450) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643491687329514818043960) (lf 846758099175309332) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 116558702747794) (lf 1135002774548742190) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648923) (lf 8264898035527627112476) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 8265123242996786741326) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 129754720993336) (lf 2105473) (lf 2105473))) (node (node (lf 846763051944411276) (lf 113262784872526) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565910645915652) (lf 8855220874082240544808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 14093639762) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 9002893906963499352106) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 9297978747454954586128) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410819158163) (lf 9298239972726016966702) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 111060070252556) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 113262784528408) (lf 13892706439) (lf 13892706439)) (node (lf 7852236821) (lf 864791188308672536) (lf 7852236821) (lf 7852236821)) (node (lf 66526426882073) (lf 954868682172563520) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 81370035126292) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 12483584058) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 100066027552796) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 8855419057754612645974) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 13288210502) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 1135026965952036954) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 8265006128515753967656) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960491) (lf 108858027245638) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 8560136028093227171896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92368641532038) (lf 3375485) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906201741) (lf 117657408552976) (lf 15906201741) (lf 15906201741)) (node (lf 64327672045651) (lf 8265105215404137693238) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1044912086343876620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724123619464) (lf 864780749122306076) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 105561169854488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 131955220676686) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 11140825126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 12885450816) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 8855301932278463594524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 666607518017028104) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 15838576720) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 837748699420622864) (lf 6510092321) (lf 6510092321)) (node (lf 15772377291) (lf 9298122875837170237480) (lf 15772377291) (lf 15772377291)) (node (lf 1639371844329750628) (lf 6789032397843495747592) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342667) (lf 8707908139066776682552) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1098987168514932806) (lf 1204359)) (node (lf 96218610196615) (lf 9297861653864642740240) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 7822284274044454305838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 127552476479496) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094371930122) (lf 878297594512916496) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4362461201) (lf 1008885489422041104) (lf 4362461201) (lf 4362461201)) (node (lf 119311307415701) (lf 8855392020763685584954) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 6936723450620822208532) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 1008913530189774888) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 1008926169741606936) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 138553498501216) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 127555295051826) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 8855419025868775440412) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 909808494965243924) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 846767994779959334) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 8264925050528321617936) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396716473473078771728) (lf 8265096203806836424750) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194665) (lf 9003056017858387312648) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286285) (lf 107212048367632) (lf 1286285) (lf 1286285)) (node (lf 1089971177395601554) (lf 1008898681950502936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415303) (lf 116561118134336) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 7748515297854340235284) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 878307492667850806) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 7084333436405832597532) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 9298239990318203011150) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 118759872987196) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 116561319755860) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 100066832859176) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860028456) (lf 778332) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391803) (lf 6936804531906789441586) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3195253) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 837748703581650960) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 105565330604086) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 9395994636) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973581) (lf 119859854393368) (lf 1140973581) (lf 1140973581)) (node (lf 1387172460931514388) (lf 100063611633688) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 66526963769369) (lf 981890279936835648) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727732084845) (lf 9002956945263654748180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054144109948558278664) (lf 954870335869190202) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 8043600157037493141532) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 129755660517446) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 123158389522528) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 116559507521576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 111057050501194) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 7453376419664914595896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (node (lf 15839084684) (lf 9664659472) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158293) (lf 1008906380142968886) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 1044912086343974924) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 927848736091652124) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 14362001432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 119860995244116) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 97867943788586) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 74773166784520) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 129756465823826) (lf 3424537) (lf 3424537))) (node (node (lf 12953329809) (lf 963849490866044944) (lf 12953329809) (lf 12953329809)) (node (lf 13624713357) (lf 9298167911833444024360) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091627) (lf 630578720796672008) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 103360267681852) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 9002983988851651575868) (lf 155653)) (node (lf 319523) (lf 6420169578360718196752) (lf 319523) (lf 319523)) (node (lf 129755929673868) (lf 100067235512366) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 91268592222216) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 8265096187314162008080) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610133) (lf 864793391090106426) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554908754148) (lf 103364025614356) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570453523) (lf 1008913529384468508) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 16912449560) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331803290) (lf 119861129461846) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 11409162282) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043618171440365453450) (lf 105564055994432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 138548935098396) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 846753702135431180) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 134154915053656) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3318163) (lf 127550328897616) (lf 1335443)) (node (lf 127005875364007) (lf 92368640737296) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 9298023799943902789678) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 6936804508817045258248) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 10939924496) (lf 9731940491) (lf 9731940491)) (node (lf 7583637521) (lf 783712100156669976) (lf 7583637521) (lf 7583637521)) (node (lf 1098997070630109332) (lf 963872582892437562) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528306077785) (lf 828743700665794580) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5704458261) (lf 13087653934) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 1135030259721961496) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 8265096221399022469198) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 108863999754296) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 1597560) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1098959680724262932) (lf 16577781927) (lf 16577781927)) (node (lf 3326257) (lf 1044926379995037734) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 7084369458605781860368) (lf 57728185999369) (lf 57728185999369)) (node (lf 102157552558725185994768402) (lf 9298122879135705120814) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 7969660049559096819724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 107214061027352) (lf 9731956875) (lf 9731956875)) (node (lf 7852204083) (lf 11677319192) (lf 7852204083) (lf 7852204083)) (node (lf 9076798002144061472918) (lf 12885884992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 909808493958610964) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8043564128240474112028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909216) (lf 9298140914424935563348) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 13153992772) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 117660831383638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 102265856147496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080992019110461608) (lf 891820484734795844) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 1098976173398655026) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 8043645186436697161744) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 117659958689846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 828739303424589836) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214731785) (lf 13087211544) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407757334) (lf 1008908577555300376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 1080969471739166784) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329235005) (lf 103365233573926) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 1080971125435793466) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 102265050841116) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1135026961187274842) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 13556744266) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 1135039058432458864) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 11275272232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 118753631895640) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 972878680488017976) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 9003056046445689634876) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 85771570872336) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 819750797746552878) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 103363220307976) (lf 1974509) (lf 1974509))) (node (node (lf 13624500363) (lf 105564055560256) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 8265105194513416765456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 119859250413626) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908639444) (lf 9932767252) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 14161191059) (lf 107212853674012) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 1080977167783411736) (lf 4362543145) (lf 4362543145)) (node (lf 53332555816989) (lf 138552827412566) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 101167015591986) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521677) (lf 13825761358) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197728417) (lf 8043735265026314502172) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274535) (lf 945832893937762316) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 134155988795496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3473761) (lf 1099008059235991632) (lf 872488965)) (node (lf 8486322021408760414342) (lf 756683910288834576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 119858445107246) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 846751502105542664) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 963859940119330832) (lf 9731940485) (lf 9731940485)) (node (lf 3959873587) (lf 1008892084880637976) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 8707691946493453205524) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117108525670533) (lf 1080971124630487086) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 92369446043676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 8855401038958056620110) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 118759604551736) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 1008919577168183374) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459221260487139394) (lf 7084333443002902364200) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500754985) (lf 13288333382) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506485) (lf 7969822195638356869162) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 8264961079325340647440) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 1008901982096457774) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541480) (lf 101164465455116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 107215269134360) (lf 11745222795) (lf 11745222795)) (node (lf 4094107669) (lf 95665565057048) (lf 4094107669) (lf 4094107669)) (node (lf 48934106603545) (lf 8855365002464456196160) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 9002920916466635718676) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 9297942725255005323292) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 1080980466855444564) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 129755526299716) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 1080983768276009050) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 837761897721184296) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1044942872669577284) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 7748479288848530505784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 9298023783451228373008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610195) (lf 138550679928886) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 9002857861673805905932) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 878301993364799516) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 954868679756480536) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163414) (lf 117661569302606) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672658288700) (lf 11140726822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 1135014320964337722) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 105563585773596) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 1135039055815180400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 14496235600) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 756683904919994384) (lf 6509830169) (lf 6509830169)) (node (lf 14698537163) (lf 954855488033030184) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 129749620613212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 1098979471933440056) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 972885277826285636) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8264843985735028801552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523106831) (lf 837765196256067630) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 115457848393736) (lf 2072813) (lf 2072813))) (node (node (lf 15944059559941) (lf 107212047581200) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362461225) (lf 8265123208911926280208) (lf 4362461225) (lf 4362461225)) (node (lf 134704470319301) (lf 138550948364346) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 127553281785876) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 878304193193394216) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1008923970718318616) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 138553095848026) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 11946033202) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 14631067738) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 8043744272225569259548) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 12819005460) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 828753596270444582) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 95667175669776) (lf 2751782921) (lf 2751782921)) (node (lf 1513271053890756686) (lf 138550143057966) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1062924286098538504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246853) (lf 1080953530431176720) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 783718697226534936) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 9298239979323086733370) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 7748479269057321205780) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 116558232961156) (lf 1135014320159031342) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393267) (lf 756690507358601244) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 981897976518230094) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 134152767569976) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413179532) (lf 1135020368882270286) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940565910645915652) (lf 783718702192640040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 14497079384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 972870983906623530) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 102264245534736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133604958691475) (lf 1135002771931463726) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679219) (lf 9395896332) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 116561319460888) (lf 13892968591) (lf 13892968591)) (node (lf 1387141674337452052) (lf 12214255640) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 66526963769429) (lf 8043744292016778559552) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 1062930883168305172) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 12482797626) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860061) (lf 7600878299267658596380) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 981902374564741206) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 115462009143366) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1826971) (lf 1080987066810892384) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 8855301938875533361192) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255266891) (lf 1062958370959122502) (lf 8255266891) (lf 8255266891)) (node (lf 3227973) (lf 8707709980683172020280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92368641532036) (lf 3391869) (lf 92368641532036) (lf 92368641532036)) (node (lf 15906349197) (lf 119856431841296) (lf 15906349197) (lf 15906349197)) (node (lf 51132995624981) (lf 8855401025763917086774) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389599349) (lf 1062926485121794060) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662170764) (lf 10940022812) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925158) (lf 1135012667535654936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 13825409102) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 127554489745446) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361547) (lf 13087801408) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 864776898415689756) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 9127583752) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 16375513168) (lf 3457297) (lf 3457297))) (node (node (lf 10805813393) (lf 864770297587499024) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 981877085797302312) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868458) (lf 6936606350433440595976) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359055) (lf 909830484191166524) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 1098993765584617552) (lf 1335431)) (node (lf 127005338443943) (lf 6420223621556246741008) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 7896071250339426730030) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 129751499767816) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094170578948) (lf 819744752043212816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583834159) (lf 9298167898639304491024) (lf 7583834159) (lf 7583834159)) (node (lf 134704738771093) (lf 954865383637680186) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 6936741465019331723284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329107) (lf 1080956280485314600) (lf 1946329107) (lf 1946329107)) (node (lf 106115288719529) (lf 119854821228568) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 16107110512) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 129754318340146) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 16107044899) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 945837291984273428) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 9002857875967457067046) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 8855220860888101011472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756624) (lf 8855392014166615818286) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584194641) (lf 81373255860236) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140973575) (lf 1134996725959720976) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 1080956277062172696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441649815) (lf 117660629778496) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 7969876226739257507860) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 95667980976156) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471083827036192) (lf 1135020364117508174) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034801) (lf 12617220156) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 1135023667417153620) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 7896026211044618059816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 15570108511) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440955) (lf 7305739413381651562546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 9297996761853464100880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 8855301946572114755638) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 134149814779916) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973577) (lf 123156241842200) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 864793387331960856) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498068) (lf 9298140903429819285568) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732084829) (lf 9002983966861419020308) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84628054252200188107210772) (lf 963877535123947578) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 8264961085922410414108) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 8855446081551400173658) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 134153707094086) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 1135030262339436640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 117659019165736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 972892974609006674) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 7748542339243313807416) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 129754989936780) (lf 138548129792016) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133264076869) (lf 9298167919530025418806) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187077582389332) (lf 91269397528596) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812111379) (lf 954870333855924252) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 14630469656) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 123159530176596) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975724) (lf 101166478721066) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 1008911880586788928) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 119857237147676) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1044909887320743944) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 134154512400466) (lf 3490073) (lf 3490073))) (node (node (lf 15100813457) (lf 1008885487810838544) (lf 15100813457) (lf 15100813457)) (node (lf 15906463885) (lf 1080956277599633448) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 81372987424776) (lf 16175177963) (lf 16175177963)) (node (lf 3211601) (lf 1044938474622943292) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286727) (lf 3195219) (lf 1044938474623041596) (lf 286727)) (node (lf 352291) (lf 6715317483540607893520) (lf 352291) (lf 352291)) (node (lf 15839346828) (lf 7822239238048180518958) (lf 15839346828) (lf 15839346828)) (node (lf 16175177957) (lf 93467615510536) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 8855391997673941401616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 113262180548666) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754132) (lf 107762072190996) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10134659219) (lf 1080953531236483100) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 963883575726948376) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 123159664394326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204256956) (lf 118758665027626) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1286173) (lf 105561169879104) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 7896134290838605381660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 882782499154460684) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 15838576732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3375457) (lf 129749620588624) (lf 1597587)) (node (lf 6715398561535624495238) (lf 7822176171160722800656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998050958) (lf 113261375242286) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 828737103596027912) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155211) (lf 13087408144) (lf 1155211) (lf 1155211)) (node (lf 7583834129) (lf 864776894657298456) (lf 7583834129) (lf 7583834129)) (node (lf 9002984002601856041108) (lf 8265123232001670463546) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306077753) (lf 7969822183543728963604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946329093) (lf 954870335063883822) (lf 1946329093) (lf 1946329093)) (node (lf 33539064487979) (lf 131949449314328) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 954876378753957966) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 111063023042616) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 16912769148) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 1134992876326813724) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 12819300408) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 1062940778772955174) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 100065222246416) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 8265123225404600696878) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 666609716838957068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 107214597963800) (lf 9731956871) (lf 9731956871)) (node (lf 4094058517) (lf 927837185984806936) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 138551351017536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 7748542319452104507412) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 8264925057125391384604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 8855446078252865290324) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 115461874925636) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 1135024764781297750) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 7896044225443127574568) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108541542568) (lf 945863680263340100) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408193) (lf 7231970454783723536440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772115115) (lf 8265006115321614434320) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 9002839847275296391180) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957257) (lf 138549404860440) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 1080966172666970136) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687700) (lf 9298239982621621616704) (lf 123159866687700) (lf 123159866687700)) (node (lf 68726792364093) (lf 107763280150566) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1946378259) (lf 102265521111098) (lf 1946378259) (lf 1946378259)) (node (lf 16980091067) (lf 8855274910680699322396) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1080987063925211232) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 129755928952906) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 138549404860536) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 138549740404776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1044953867785855064) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 101161244426296) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 7969903274725300846660) (lf 1106053)) (node (lf 1466531) (lf 7600761199080276983824) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 9297978763947629002798) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 107761266884616) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 1597475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 8855401004873196158992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 123157785346106) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 115458653700116) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1080980466318344216) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605909) (lf 123159932829786) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 103366038880306) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 14228676692) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 8265096193911231774748) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927719) (lf 972854491702034444) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 134156257230956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 9002984000946279481426) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 9297915697060171284496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412305) (lf 123156980039726) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 7969840191345168711688) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 981874338628845584) (lf 10537279629) (lf 10537279629)) (node (lf 102816619585683) (lf 1080949679992307736) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 1008908579166224442) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 9002839851673342902292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771907383428) (lf 95668451344430) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 7822176177757792567324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 963883578008715342) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 12348784696) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228692) (lf 1008919579315667022) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459212463387459588) (lf 95668786282536) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 13556768842) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359031) (lf 9002857878166480322602) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 8855256889685120040976) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 9298167915131978907694) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663525096) (lf 107761535320076) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892706443) (lf 1335320) (lf 13892706443) (lf 13892706443)) (node (lf 7852236857) (lf 1135002771930857496) (lf 7852236857) (lf 7852236857)) (node (lf 66526963769431) (lf 927847084408291392) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 945837291111841812) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 864793393975787578) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 6863008536317934354460) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 9298239993616737894484) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 134153572876356) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 119857707155546) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 105564391079976) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 1062957271447494724) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 7969840217733447778360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12684976269) (lf 113259361976336) (lf 12684976269) (lf 12684976269)) (node (lf 48933972369429) (lf 8265069186607118663734) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867123) (lf 972854491232206860) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 1008911876090232856) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163412) (lf 119860592590926) (lf 15034163412) (lf 15034163412)) (node (lf 114852675792889672121417788) (lf 115459861659686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 12885426211) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 7822284264148849655836) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 127556167467103) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 753744) (lf 3195149) (lf 3195149))) (node (node (lf 4362346513) (lf 783705503086870544) (lf 4362346513) (lf 4362346513)) (node (lf 15772278987) (lf 9298113868637915480104) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 1062977062656868447) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260747) (lf 8560262128882793775160) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 9002983993249698086980) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8855139796094808195088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 9297996778346138517550) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 118756383326216) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154452497) (lf 9298140877041540218896) (lf 3154452497) (lf 3154452497)) (node (lf 117112149942421) (lf 8265069188806141919290) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 129752305074196) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 864783498371137576) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 1080981565829988376) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 131956428636256) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 115460666966066) (lf 974943) (lf 974943))) (node (node (lf 85835946946058649289785356) (lf 14631329882) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 8855401011470265925660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 9932890132) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7969822193439333613606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 7046766631) (lf 7822203192758487072784) (lf 7046766631) (lf 7046766631)) (node (lf 1513262256791076880) (lf 8265069182209072152622) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211049) (lf 1098953083654373384) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537246853) (lf 1080971122617221136) (lf 10537246853) (lf 10537246853)) (node (lf 837769598262853778) (lf 864783491727163416) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 1135009369001230394) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 846758099980615700) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 954848892909928580) (lf 878304194132918326) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 6715398554930970476572) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 1008919574282502222) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067569) (lf 108864268189756) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 963886881576763476) (lf 270363) (lf 270363)) (node (lf 15369674949) (lf 9297942731852075089960) (lf 15369674949) (lf 15369674949)) (node (lf 13282196222757368004648) (lf 14496292952) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522871) (lf 1044928579018293290) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 7822257235954015617040) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 102266795671606) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 115458116829196) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 117658683621400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1387172460931514418) (lf 1008906378532012056) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 53332287332377) (lf 8855401031261475225664) (lf 53332287332377) (lf 53332287332377)) (node (lf 9298289549712696230074) (lf 7969939277134040809492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846089) (lf 13087752250) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 7822239228152575868956) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 9298140915524447191126) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 118760544075846) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 1080987068958376032) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 864783495485456424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 9002857885863061717048) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 12617859212) (lf 123154966773776) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158341) (lf 8265123229802647207990) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131093) (lf 1098955282677628940) (lf 8121131093) (lf 8121131093))) (node (node (lf 87970662170760) (lf 13087506460) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 13825064984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 138552290541646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 129753513033766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 927847087293972544) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 113260167282716) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 909801897895477256) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 118761349382226) (lf 3375385) (lf 3375385))) (node (node (lf 12953329821) (lf 9663873040) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 8855446054063609479208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441399517284) (lf 630578719991365640) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457359) (lf 945859281344397372) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 118753430536272) (lf 1597575)) (node (lf 100616656707719) (lf 6715371526736136437776) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 8265006131814288850990) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 134149546344456) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930116) (lf 837759150552727568) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7583686673) (lf 1080943083460100112) (lf 7583686673) (lf 7583686673)) (node (lf 134704470204565) (lf 8043744288718243676218) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946361877) (lf 864786796906020910) (lf 1946361877) (lf 1946361877)) (node (lf 12886417590) (lf 1135026961187029016) (lf 12886417590) (lf 12886417590)) (node (lf 12839366271999406669852) (lf 138554572243056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105583) (lf 134152364916786) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 16107462768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 8855446047466539712540) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 972858889748545556) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 945847186716491814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 3825541129) (lf 783705508053106704) (lf 3825541129) (lf 3825541129)) (node (lf 50033618231379) (lf 9298113871936450363438) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 6789068428839538032652) (lf 7584161873) (lf 7584161873))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 819750793317302296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 119859653066816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 882786896999645204) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 954870335600754742) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 7600842270470639566876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668568) (lf 9298122900026426048596) (lf 140752589668568) (lf 140752589668568)) (node (lf 8658034785) (lf 127555966140476) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 8264961092519480180776) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 15838576735) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 846774591849726002) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550791339) (lf 105562780467216) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 864791192066850870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 6936804511016068513804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 123158389325848) (lf 1140957193) (lf 1140957193)) (node (lf 93694038668630720082395158) (lf 12482723864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565912) (lf 8855446067257749012544) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 70926889558109) (lf 1098959680724238356) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84628054252196339615170568) (lf 981891933633462330) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559227) (lf 8855256896282189807644) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 1008926171352268890) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 13556645962) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1135030264486920288) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 119858042454056) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 115455097012306) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 7969903268128231079992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 15839232140) (lf 7896134284241535614992) (lf 15839232140) (lf 15839232140)) (node (lf 64327672078421) (lf 1080963974181027894) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664576213) (lf 93468420816916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 963859940924637212) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 15033171992) (lf 4362543159) (lf 4362543159)) (node (lf 1126021967331868874) (lf 131955623329876) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445872513900345131196) (lf 103365502009386) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 123155772080156) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 1062924286098661384) (lf 16443580645) (lf 16443580645)) (node (lf 3244315) (lf 14496268376) (lf 3244315) (lf 3244315))) (node (node (lf 15101075617) (lf 1080943082922508304) (lf 15101075617) (lf 15101075617)) (node (lf 15906414733) (lf 9298239969427482083368) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 7453151213295266594824) (lf 16175177963) (lf 16175177963)) (node (lf 3244369) (lf 1062952873400860732) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p32391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a2117c20b045d0ade10782b68577083c15d44658752119222fc3a908bd089e105822687b70e941ed44c78a62131a262c5310989130e29884c285e70e0417942f787020bda346c0cd0d190afe10782be8573083c15c42bd841e0af2136c20d04d90f761d283dc87b30e941ec43d5874a0f521ebc3a507ad118e1d48462897f14c425f44c18a6213021c8c37d07210e4e1be8392871f0df41c7514b8c46412a283c52f0a0d140e29785028a0314bc28045058a5e14122a0c52d0a8114fe296853e8a8714b42a150dd83ee437283ac53120e9428e10790a2a0f70e0483d45f9841617e28a4c57f0d09451e0ae914590561dee434877a8523089c11685a10521450e08681368f1b1e340e251418abe1a123d9c8690f6544fe31286468c0717ec301856ca27b0344066802887670e6c1d94ed78a4a1d1c29c498182fe260275ecebd08da12142408eba9d7b3b5c23d84771d793b5e76b848d202111861d48460a2770e0c0649064a27305ac0cd5137818a077289ac57d0b8d44ce39f84d50a2e404c898c1e71066066c3c4c7cf0f1144be36583408a7b149429e43bd807a0ef2896c59d0b8d44ae310861f0ad944a6415886790d2219a809c52503ce145c29c4ec18b3a170a237cec1202e11bc80950319dbe406423c9030a24f1c7439286fc88c319a423051258e92182c37f4461822e1182891cb0300ca29ea890c3a70bce15b21a1c37f068511f623e847108d23d2223ecf7708fa3d1a88fc051045944762d285a10e61446e12f834098470a7c61151198752043423051178d960d0a854c749215144563a68392a2270ea42305111807601c2887c3a50b360f62886c20b0b3a08a21a2c37f0689442e1bf86cb068944260bb81b0a20f1cd433a86eca20b07d4881c0af01e90a4e1c18292a2030df40fb838ea1ff0a3c314c62d0c5215b21d7c39b075d43f626984d11a310e5e3a98396a1f715d41d950f989a643de6198cc5053629ea6f9c0e301ce37ca87ac7370dd943ce1bf865b0cbe0d1a878c37f0cb6197c1a0425d840e01f412e50ef8d0e197425147d9904a1f62876c5830df61a12875c55d0abe1b5a826c5a7209943a6094819aa1cf135429c50e58ea6150a871c74d0e0543863a981ff0729437e06480f4a1bb0dbc86dc74d0729436639d8386a1af14943a184330a7543560fd8394a17f0e6c2bc83b08a8b07f485f40f98ea61512079c0f9039603ca869c299054628ca2a2c52d03fe1512868cf4d0aee3d3a867c11708c90b8e1bc82e28ed31da43e950cd80620ec2865c2e720994326014905105660bda3d0c8810f410666292853b0332431e41490c590ee1e0a861c4db0271430636386c50ad942fe06480f6a17b1784318422b841608aa826c20b209942ee1be8396a1731b2438150b783f603e2213c53301aa109a85ac6cd08a2140a859c0c901e542c63e5882f906220ba857c36d0dfd42b601f905d005142ae361816f065942a630f8730a14f14bc1bf86d50e6142960ff8396a14719a408b82baa14303240fd80ee836b196434441b38366071c0da50898aa242242fb509f8b2a012c1e4476990e21da284ec6250c95426e01f9099835204ba84bc6cb0e6142563a486fca1271b2437e5091830e04ba847c81111021dda846c6e10bed422e2a89089908e21bc41a50878c7617ca842c0d900d9420e2e785f2a10317442f9507f876217dc83ec7d51097218c425507b8d42053417b50798032004403643b58af600dc24683b4a0ef199c36a82bca0eb1a840a684c2a0e7079c0e285390f16220441347e98fd221bc3b650718322027a837c13f0d2241b60b086b520d71df4418886aa0d3188c325506783960724149872905f14196312829282730de409e869305ca1ad43d7888110c904ce364850280eb04e4009813280e701d40078072a0c714b42a245f98b3a09241768059045917d62fc85490be9193e82e812e8c93192438f864ea0c315342da505d8212041c0ee47958b6e41743ca44278c5e109a383c38305211c16382871b0e0d411610790448f3b14cc21347678ece1e723f2c8250fc9417e42c87dd90de1fa23acc7590fb94176437884090870ffc7b9480b8fbe1faa3afc75f10151d6e3ad88428fbf1d6c3ef505b8fda218c40447f18fd221bc423479790e21e5a146c38305191d8e3b187f0a0b3126c82a505790de1e5282ac3a307791dd642b8774a0a7051c0a58028a0a305240a28028872b0df41ca504f8c9615f4326504d80ba08b2825c52f07da109a824c7b9110221ca823c10b05752f0e034806b00511a36391871f04c20a42343c68d0aae1a1a5dccbb906220bfc1868bc297732ee462f830117ad2ee6182831517712b4e8239049062e0c145695049a08e317c1818af2a08f0c4417f830f15b53fce31f863d1fe54116085865f057541060e481cf036124b60e581d1036122de49688b720890b067948f3905823c5245bc8b71e852606391871b04ca0d12496d041059e0b0478f49218e461c6c0bb8342916f0b14787489b91362604451829f1241226e44d892d053622da822d0411e41410e08580290ad20af2820cf3505923c32805c63d0c7e402a81fc30f0622239244dc29d054e226a81ec05500b2077281dc29d054e28fa390c7210e36060c281503988d611f476c5037a06e40e40168e3ca07337f481bc02f006637c281ac1f3070d) (ReplayFast.packedGroup 6 0x37c0ac52318f06324a917c219052647360eb82f882d3049c16882cb037e05a4006804705bd1c860c191cd0e4148b62259074a457169c02e83daa4530d7c903522784be456606a9158a44b19c435d90f4a4471dcc3ed4167823a059a2dbc5b724431d6c3e9521f80c208442d58256a43b1b4c1338344a3d70dfc8f5521b80764364014521983a203da8bec6c922f94516305864aa027079c26b8121228a404a90bc49f20a948560858134a42715542b28688a407099490152118c1a09fa907c75303fe150a40dc81b105148363c387caa4171d2c8c452098e92182c84e51c58c464712903d1d704be0e540e381cb23a54816393919aa4070abc01452018ea243528ffc17302ea2f0a8e7c16b239d47f60b981750051473e1aa91cea3f702cc13f51f983f6436a8fbc179036106be0b9812b035d47d629e9145a28a058a8f9c71d0e4a1c0a8f8c77310a147be3a586cb0e0547b634c8730a3d71b3c1a186638cc61cc28f4c1f723cf1d441ca51e583ee44228f1c71f052547863e591df905e14f28eac17723a94776029806ca3b7097c8cd81d12215476628c87390a75475e12f871b0e3e0d140e8919aa3ab097c8e9d19b23a31c9c1a251cf8d820cba8e6d0a30685472e3a78542a393161c82a51c78e9e46228e2c7510c99470e42f87c6a383086417c81d720c9452e8a583ed01a6033c2808453005146fe0bc917ca37b14f48a28160a37702dc09681aca2371d0c88d90d6a3731d2c8b151b78d92460a8dac06b015603ca8d9c38722be05828d8d05105f146be061841aa35b1b54283416782ce066a8d5c27501e546a6303856ca34f02ac8d2c0a30051468e3068648a3431d3c8b151698c3245a28cfc6cf02f60ad41a3519d8192466e12f870690fb428c281478da18a1e323c4c78910f946660fe80cb01ed465e0b786c3065d465615782f2a32709b413d5191819244128c7d11b0a7546362ce822aa31704fc0b0518983f2150a8c3c59b084546160bc8504a307112c27f51818c3210628bfc1d101e145f61f68504a2f70fb421351038196440a8bcc3ed22ef060c36a8504a2eb04840cd5173816603d2388c711065d45c60648706a2df183c34086fca2db431c0ce516ba16214ea8b4c0c10831459e2bf85c6a2cb02cc205516383fa150a8b0d0c50ef1457e3be87caa2bb032412f915b8c4a1c1a8acc62f0e0d455e27183daa2ab16042cd85c6a2a717ac13d512f8ebe1f5a88dc6ef21ff217c414439786fa0e5a87dc0b10359439e41c8826a1cb1d9441350d9809a013c0ee47618ec21e3a869c57d0b8543360e2883ca193188c21450c38c1a41a2854c60d21394296312828e8f831f04419508d8f720cb283fc1170cd20af2839c09101e541c637685770ddd41be1c090c8a0cf14948395043873641fa148c20b052140d61c190fe8333079c0cc488989a641ba237cebd08dd221e39f90e6910b00cc8384139861604e2441c5772119220618590c290ff083c8214877806243ea43ac6c7215121c61c1911a90df0a9486948698a5a4392431c37521b1215e1cd90cc90631d443254825839a419a3fcc74f21490fae1cf83ea8a77149429d43c3873a0f0a1e4c39d07910b961bc82e4842f081410b4213840a084a10ac20504290f9e1cf83e685c30de417042df86f20b7a195c37706550a1e1bd82868f9f0dd481a438786ea0e1a1d8c39b07610eb61cd83ac888f0e8422343c5873a0f121e3c39d078d0f2e1ce83ca88870e8422144458742111227bc52709ed106629584188f171f3c3c547cd8f9e1f323e0c7cf0f811ede3e787b6838b20c40e2478790621e1a3e1c8310ff11df6418877c801b1f0c00647a58f861e923b9c7c30ee51dae3e1876a8ec320943b04821904a20823b8c8250ee12036412880c90ab215c42a47f790ae1fda3d5c8690f55217e43b8874903721dc40d47bb90ee1eea3d4c8770f5120e644088388ecb22043b24811910220423fac8810fe91ee644087b88f5f22043d7485390a6217a40fc853103d2066429881882e3218c0b8481d90c620723ffc8630ffd1fb643187ec8f47218c3d1481590e220523fec8710ff91e4e43787928eaf21bc3ab480590de201238cc8890e3120fe4418718907b221c38c483b910a1c6241cc87f0e31154641d8550906f20e42a84835906e15423c9c8350aa11e4641f85508f1f20f42a841c58f2207123c5c79303891dfe3c781c48ecb1e2c0e241718efe05c2006c76500191d863b0800c8ebb1d7400647578eae00323c1c1e70a4a14ec41488770f0605ac0cd88750d821bb441388810f720b2c196432986ee0ca2196c37706590cbe1bb832e896b14a425a441b8a56106a1f2c39f07c90fa61cf83e887c70e7c1f144498742112229cc5250a7140e624190389daf07cc76b452f86fe44ba1dec3a3077904ce2978132a22b0df488a439783fe0e5a88fc20b223d44861069120a22f0dfc88b50cb8b4e432a86bc1f121ad09762eb825ca2a307ec86f50cf8cd2433a1dac39b0769453e0fc9062a0ef083c83b50ab86ee42aa84fc39d213d42d629790b4a0cb0e0c832514d8b024162147c383051d10ae299842a89ff14bc27f43f7874e0fda823c20f208d10962998424884714cc21144298a6610a217ac38105e90be61c082f885f70e0417d434786fe0d1a1a0c37f06810cfe1bf833e845b082c11642298416)) (q (ReplayFast.packedGroup 6 0x477e8ef87b4a5e3194c22352ef89a6136c54652ed952228042688a9aa5d714ac06181c4a5d327c418489f4a5cf169c02e822e8787162c1e152e5896e4b8e02983daa5c301f42eb83e8a5bf01e404e52dd8cba1a0a8a6c0432299421e2b89086a5b7197c15c52d980ee027296bc0210269485e0219216a5ab160482a52d38cba4b462bf8688a59f15342d952cd8b164b2e02483c8a23312dc88c52c98cae041422352c7821a04d2962c58709320ef290bc587242d4b0e0219054a583161c1de52bf8b020ef295ec35910c54aee1bb86c1107148e60e581d124714ae61a9835919054ade3d787c4a56b4ad495b8cf1086229da95bc433085a29ba95aca7919e610bc68b52b38abe0f6495752b1841a082c14752af88b6131a331c6670cc54ab634982ad060a0b82955c6c10ddd1a56014913d0d294aa633f86810c514a9e383829304c608742b652a58e3a1312951c1cb0f3948d628586bf0e72079c8ec835d246948f60f880c1247a14f2950c0b1253f07d40d8529d83061b5428152378e7248da94dc0c5018e00a294cc74b0a854a5e0b592958d820cb2949c36722154a463a58615251f0d9c381528d8d3e0bea945c7390a1614ea944c36b07294a1e28c819ca50b1ecc3de50ff8a26067242ad0ff0de120b670582431e611906415882d10ce215435a87150c814a0e0888028a503124426350ad810608348564d4b8a2614446a55261a4c2347293fc42d170145b60f3816d0a1a45b429c4173861605ca172c30b027a1a4c17250fd95fe43f46835271a4e22c0a93ec14d098d46f60f691bc9567142c559527b8d7e312293cc1ed02c149de93b8d0b09b62bea93bc4cf09a22c0a936c6910d6105ce09e926c822b05cc0d54111822a04440ee5275807a01c2939c4d71a0149c626a8af8a4df004400c8070a4db1cfc0f684db237949ae0f583590e760c3c1c3526986fe05dc0ee526794f634742188cf4a4cb29ac2178ccea4c746ec5e68028a4c310b467a41698c5e03542144143828605a292fc1a720b9053e0a781dc8b6f16dc1d8525d94f610bc67a525b86e2185492cc0bb04fd495e0bb9116a4ab197c34445cb82da144487445c98b92154c2e5469782861a5c0e287b505c5088e068822305251c8638d8720a4a7112c26150e58a4a134409f90e50a7903760b5837703c603740cb80db01be1dfc3bd815881bb1e143c0877b0eca03740ac5243a48605f415b52518b061a12927c047042d3f063178fc0a49b075c17d5243a146490c15c524b833649260df8158a48f047c0f0819aa48b1df43da487d8f761de23c8c79103350036006887d1989490e3338502a48300ec036523f828a0bca91ec4190fef1fdc416523b81760d948844d4981762f360b9812b035921f636c887d0d0e2f3454f8a890cf635241b090e1153614548045239817606aa6a4ca5b1a9228028e6c2ad21553536156832c9a931b0433d873718be463c54d4c5f8a2a07b491c4bcd979a0d8405d91088f6f050c3db4bcda31e21f491d8d4d06d62f3462f86d90d0e35246578b2318f619ec09282ad1d723f0c6a1c10b056d317e6a1851518bd350e05d8c5f0a1606c40bc8d42979b0c745e650d7829a13125e6c2a5239a2fb45e6867b0a2a1b0486b90f49a9b359c39c8d4ca1af43fc86b523b86d60e3a6a6cd6719662c9c6a681f10d82145433d923989ae48de29c9235a1fe1bb23dbc52906ee1a5c156871985c61edc38c487d90fa463e1b590e09873030405f8c3888cb1194254487d90fa29ea624c739231d273e149821b04460c8243ecd1d10fa273c624511ba27a0a4a624c9db13b20dac05d8395125a06c40d9871f02e605d40968029054a0a7c5fc911b1899273e28589ce97eb0ea41d38500939f0dac05d8395125a06cc0d8871f025604b40bc817513a2273c01482a5053e2fd4624911b84360a4a7e0c0d5052521f688d836b10fa47346578c7b01760ab40d98fc102560ada88dc36b18bf02ec88481b102f2317c88d85eb04fd05a634b82e2801b00340b48cc4a46700ec0369231803604ba912c0d100d941c61f690709dbf19ec0948edea2c345840cb520782861a5c86651cd854a0a7c5fc8987189941c638d871f19b71414669c1d10f39317e36086bf1951261e18e90bb0e3a1c7c91749838f12067243ec29f245231323c8c7870f7d05a64348d1882831dec3bf400d82d200345ba8ba3143248a4074c29f1695003653d81691a3a1e44611851921ae20a442f90c510561dec21981e70e72097c074915919a6333c0608619001a317c0a08095054a2f5a3c8c51921ae20a40f390c510561dec90347838f121bb23bac5190f0505a60b48b828d2b0984383416994f605a468e45ed86ee1ee43b2832d02760aac17b41698a321ce4219923082cf0744282414185fa2bcc08f819b034206fc91940e98cf604a437881a10bd6024413d409584320a3c1468729239900364c189870e7214643c18c8503ce4764414885f244a43140b3882d0eea20ac3d988270a4a0b741bc8095223643d48388839001a17b434a81a1033a03a40b48790812b1ae435f8cdb030621f41a3400d812a024c1bc8983130e14640f387390a4a446c83888390bda1a5434b879119b200340a0876502ca05b466d86d5246d481e14f82a506be0e3c90382fd176a0c745669235181948de2258502a46b047c09e81a12467) (ReplayFast.packedGroup 6 0x49c69399270a87731a4a1cc1ed09b61a4c09e873f0a7a20aca1ac77b0f66219ca1a54378d821edaa1ad3dd02ba0b2c358443f96062e0c6898d0b1a02047c21f54338e6a19d4358543181c63962a17cf81046e3bc2a16c051009e0beaa15ce1f2853039c7ba54278e7e07b426d853ca84b3dd41628f149dc30b2c77054238f8621aaa10c79b0fca427aa0fc4c901f15016a0f94051f15507e31d863f1ee5462e269918aa83b07cc8f0541b84320c7aa0cc2e5256e0e1a983c0e7260d505e0fe9062a81b07aca0654158f9a0e1aa09c11f228f451c29e541182ba503e0df8196a81b136c8f0540b83ae03ba858ced721621f3a8f0c74723c21f3aa04c1fb2175501e0248768a6d34da429e54058c7a3dc204fc6930d69026e04f800301351da60188768a807014c887476980ce1da442b5401a25214f29ffd3710d694ff6064828ca7f74fec188830f164d4fee672831715e14fe633a83111fad4fde1458630a7eb07d40d553f380a60f629f8c62f278d4e5601a85b58b6a0ec2999c2e7272a4cca9f7c2371dd94fb6393871f0e0516de2ba85b6a5ff134c97f4695a5621a52953c629254d1a5e2948696a3eb07b48fa50e583da43924e7c0d1139d41be2b4906ea08715e482153898aee4e22443c735110d49ee285927aa47b10bc91e528783ce4a1a62fc73918bd3b7e28d8ede8eeb0d4c3ba48d983ce23629cfc50d273d4c7e23a931ea12f0dfc84b53eb806a0eca975c37b25d5352e2868d4aa4e7136c93951d586ca4752440c73f11014f8612593e0a7831d4485d52af82924f0293ec6a124f9493e11e924ea443161c91052978d324aba948c355252d44662499118a3b31b2c948487783ce47621cdc39b10ed21a60fd88688ff30df43fc47cf8e8e1f3a864c0cb21913ede7db82831f494fa60e381d101e94f9e9f393e912d60d3448753e9869e0d6c47753e7929e262c1aa88f2a7cb20b41208e1aa7c700ec09a50d78d42435a9f0c57f22594f7e2cb85990e614a260fb9288910f135444353dd8d260b8a9edc08300fe1c1a3fbc53b0fee106a9ecc44b27a94f5e6878a75085e33ba9eac1790a054f4e0fc8540a7a300f403653cf8e521c9c335912aa79b016c1eb53cb839e07240d653c988ae140a959c01b028e4aca2f0c5e107ed4f1e2cf83d8a78b1cbc3948531029613149e1c05703b94f0610f82f8a77f4efc6fcc0e701c637e29dfce3101be39ba9dec1f5018e07729ddc663057914ce29980cb03b94ee60f5815ca4fb49f40a6849109892366286853891af235c46c856ca76f07940f781eb13d54e76267939ca76b148476cc81d10112dbe5b78129023e2bb25b7caa7024a2dba21fc43f0a223b629d9c2ad05b14ec61b691f8a75f189c2b653ad87da4eae8388543038e072c28293a98e4e1e729d3c71f0e4e1bf29d2c16b06a21cfc0f3850d0a7220ac413882910ce1ee486286b721560b2c0cd53a3819645ce0fd9172a73f05b49cf53a183ce066a9cfc1e703394e7639f926ca63f040498f539b895e4b229ccc05100d94e5e43386b0971f197c3424b8d971a2e3a408d26d1022219299fc4f3267e4c62949c25f25254e5600d82baa23f091c88f5393807e4e4605d812ea71f014493a538d861e4e2e0ae915fa2be0e1a9c4c6e10cf9353e33b8d4ea70f0a0c3cc5385804204da9c1c7db0ee601da9c0c2d90f561ef29bfc10b025d4db6207936ca447488c1d8478f8eee0582005c4f3073e4c643f787630ebe1e3c0058448a6fb00ec123934aa6f7010c9bcc58520a94dde30a8686a6eb197c9b9c10b05794dc6433883aa6df341c2168d08a6db012c2ca83c6a6d710b468f5369a2521ad29b3c31b11114d962e784f307c54d8e2988533229d4d8624783bca6bf1b64342535d811a179c1fb535b8cbe0af29acd2611a314cb601a932ca6af470c375535585f60c7a9a9c043093604d258fcb250cea2c8a555caab26a62c6c28c8b1ea6a714342898b24a6a320543e9534f86e21c0a9a6c1f30e8e1afc2858359257a470c376534b80a201c2867c3a9219d4d26296853109d9453e02983d697271d2c8a74b8d9726142c5c6531d8af24c729a3c20b04a1221e29285150ce6221c93fd1290d612ace93f8b7695572aac5598aaca44312541de50978e92425a2dad2210b6945fe0e3917ea5df4bbc97653458096085238cc6930e314d0e41f93418f760cb2704ce09059637f299fc54f08914cf639384fea6771a9426e52cf8d9213fa2f8d2cf0be14ce603c8098a66b01e499a533789e2110a99ac5cf07cd4cce173822ca6631b2c37f524f8b1a493a997c2e705751e8e350927c8f33085415487a30f314cb689783b2a6571d04994c387264f4c8c35853258cba1a2232bc1050cae112241ed2eb107917de2e885f6a6471f344364cab995632c42868b6a909b214c42653218aca1a0a98fc4f308914c761d9907d0be54c6e2e88882a63301e427983e8a62f037c04c53158b1616d2405c80b07cd4c4e14f9311854e3062561c29f054e2b0a987c57f09324152986c64b0b814c2e06f89f6a6130dfc1c19304a60f00c41d9876900cd4c1613f82770bbe09b2981c7e50f1d4c063d9877ea5ff04fc93692fda0d6057260dc2a7053e306a6d3c38106fa2b4c6d352fb8aca1a126d3c31f1b4d4be6041826c80ef01dc04c52f78aba08ba97ac37f07064bce2f3808d04d9))) (q (q (ReplayFast.packedGroup 6 0x14f2a74c51529d1558609e93b3055a53443d3555f8abe1594318555d8392150aa3ec12103d60d6c28d88630f921f2c3bd878728f9556ea89912aaab3066c3c4c789220d555e09e869329b9052617b82f5029208aaaaac7270e3e5502aa9c739023e1464a93555183ae03da0a0c13f0281553e08f92fcaa9b02c407980f527d22f340d6803b2535552e0eb80f4aa6f1c9c39482b12a6e0beaa84c72708961e8c27f859f217b0fb485e5327aa121312894c31924d619d4993417383da535c8948172aa931824a9a554786a203720b9c4db0e7e05caaa2c44d0985550e0bc90b4aa83182437e54f38a3653caa9fc73503ce5492a9ec5670c6154ee1ec87a2aa7305ac1a890e8aa6f073c1a3510383ea440aa9ac7270e3e19fc37e5245823e0ab40ae924527b954ce228953187da13faa5bc4db03da04f439e9439023e18fca5b815caa5f00fc097507380c241caa96c20b041e0bd2a95d1290d6554a6393871f0e0154961ae9524aa4f078429c882b10521dec862947da8fa0572a92c5190cea540ea818538aa47165c2e155218a361e46948835502d61e42a8fd3c70f4554762cb85c0aa370c74a0453af8c564ebaa89c4e32a25546639a86730d613ab63e487ab05b13aae756863b1d554e2e0f5938aaa2f19d497f5515824a19dca6e549b85fe526a9c5c11f06ae4e2aa89c44d2a23130c25f814b07b1543e1d483a5097d487e10783a90cd215b24c3c31d130e477e10c882482e7477c0b9921f013d543601c8070aa170b2c78c5509889a13ba416c12510594f96106820b27f920b633b81628d6f414c26246b38d6e1c2c359423fa7ca08fc416550781ae0772a82c7af27b92fbe33b867517dd540e415882910ce217c358870f220d540669086771a053ed67d082831f6953fe92282e296c32e9ca1c8b60a9fb141c0e784c6965f049459754fba87231b2a7ccc290eba30caa7bcc4f18aa50e460754f58d7e05b4a79c6ed0f12066aa78c13f23650cae360832aa9df219c42f94bca81b0c64a0654ed87be141aa5ec675297953ae3d982e2a9c713b4a7184eea9d30d6485854e786b6519aa72c48f098d4fbe9f78f70a9c7112c3d154e1848608d477a541586925052a6fc681274d317e0f688870ce61c3c62f54dda5fa1ac2a6dc3172872291aa6ccc0b055a304a62cc11f18b1535e26d94d58e7e14f2a68c7af29a1534e010801b01ad1c6629586c1055a04f438c54d18f720b7c141832aa99f16fc302c6050c91066608f831709b61cfc0cc9146a99b053417d547783fe4a620adc11f06ba21dc28c882b10521dec862815b037e4e8262cc35d28ed215639f86750a3221dc1ae88549723047c0928b908dd7136c39f81ed287214f462c8c810dd620a2a65c06104a51bae42f86750d821baaa64c1ed0a7a20a4862811f228e47d40df80df032d44c6898853aa98f086412854c5a18e14e2a61c3fd0849530639f8bfca2c305ac8b04f1b9d2a3c6c7c654bf9eea3a341658f148ef319d439a87790efa217c43594bd8dd61c3c35854bb80a6109278dc2cb1e354dc635f9370a97304f439e817324f218fca5bc77d10d6027aa5acc6116ee321ca53c16b294d52ce39c85150a71423e8478160a96314641ad90b0833306fc0cc54af9ee2090c70954ad827a4f72a55c50509fe05f4889516b8e8e45ac3e754a98e7e477aa53c13d023e4582a52c6910969477e0f691dea9471d0c29e54a1827a0572a4fc7430ee945860f0916102b952761298219063e0962a4dc3572839477e17284db23bd526626d8cc4a92f05ac0a0c14102b9457e0f5811f06ae457c0af549582260772a49d06b02c1506ea0d82528db71b6c41c549189de112c276548f895a13b2a46c4db0e7e058483586b0a917053417c5489807a4e629f1d3e3290f006c03653458b2a4d12a42c2bb0685520e089943ca90307941ad8862a8ff07f407a5475823e05620dbc71f22c5067e378819f036e0682378c6750e6e1e143c3886710f6441c378870f28e91abe33a887722521aba0dcc44b2539058e35b886b0efa057e0b181b902bd44ce0949132a497078c28c887728ee20ac41480df0ef64314925547d837e066aa3dc2ab05b151e627180f8a8ef146443b90c7034151d631d86aea8e719d408f8eb8a8e31ce43ba546f95422a1c76f8a16a8db0f64068828ca7e3512c02e93f0842b16540259421042951ae6348307160151a60bd8bc2848309041198ef4a8cf1d048d95465a8ca0c5c18289f0a8cb29441818a00a8c7518c18b830515b1518e63f8303164d518602c822c9f33090c11a8f98a8bf08fc1198e04a36707ac8d9545d850639faa2dc2cb1cfd516690784ec9e273d7474482cb1e25515e02784c6a8ab2ae408f8b2ca8a750ec68b5451985e30cc56294391809513e68e8b011a2e136c68f8cc31a2e2e0428c90b0a89b060c1a3544b80ba08aaa24ce05046e386aa23cb01288b347426d8d16a887136c4ff54419f0218ec7c154198f521ec293fd20f256938267048e1e9a9f1d040f594189a8f07ac587c38726461ad23aec677024a136476e417182e22c8426a8b0e82e3136c26c8d4682471cfc34980fd8cea49fc29e407b8cea353a006c00d1ad9018e33a8735018214ac0f486b110d621943be87c3038a4aec41c815d02c2106407e807b0d7e047c091806302e21d72a1fc05b097a0f6aa1ec3330579) (ReplayFast.packedGroup 6 0x2e0c15685192bcd56d6ada95c92c8e5932a4ac72f0e5a043ca4a4b518e3e02cc5a890d503f60d7c13d954b226d595e31d8aff160a2154554549f96462ac4595949f15d1580608f8b80ab8b2e7c6b4958118f1564e0f0959290fb21f40ac534f8e4e1c7c9a74b51ac0257540598b5103ea5714b28c0b32a9558068818b50ab8b01ac13d827f2b8a44daa3ad5f92c721f243bd94752bf92d46b0091b916a144de397872d2c2e593c89b560181662d44aff95d500d609fcae28372a8d305fca3455c5aa7a577c394827b0bc6099419895c50c6157fe0fe80cb01e95716123831f20a20beaa27c745070d2d4605995df2baa0184aff8b5127f6513cae294471602330cb1587270e3e57e4b1c87c90ef6057c5c88b63281a58bca6f86fd0cfe4ebc8af8ab2ab8b02cc1a4827ea89f4fec9d2d61d289d2d46afd8b51062e57fa5a8d5fb2baa57fcb2480b32c0209fc1a4836727d2552c13d825b2c2e031407a81df16a256ca5b1d15f2b892d4639e87292ca22d4431f842d2bfa320c65c93a522fa32fa5a8c06123ea14f48de8b51104e06fc3dc8b6306520aacb2ac2f72ca7091c17d4b63823e2d8ab28d40d0c7e5632b27c0892c2d5806aff9649016656cc13f834916e3570414e90b1186a146459e4b5196a2047ca1c8b70abff575403095b52bfe5724b0093fb19ca51143a3915eac035754aff95b500c2591cb269601198959363a1915f1989592e2778f2cac9356cc26d95fa8c63571c31885a104a1591eaff95b52b9a5262b22c4db1331590e0f6948cac831ca417b963fab560942b1ec20f02262f0ab1dc3db084958e63a08386ac5f0e94b1756379a422e0ca588cc4ac6b136c2698d589fff3ffc31d8ffc96a3047c5a856339d2e0b2c78e4c5d98ba32045af94b118f158c632f82baac3b56dcb0e562f874e54f4b16c0cb084958ae39f874119bd58a66b38b271746554c6b64b0f8e822c3aa62c16b2989589e393826f0686585ab00c3112c01351e3a08d46a80f15e4a03562580b256aab11c44f098558860f981e703da2a9a005c59500154d561249354ac3f1cbc396864eac3b339c1ae8b72ac37579457f561989b2134c67c4afb95f22bec2658b02ac2f178c1365615abfa56dc1ae8cc6ac27346433a8d1aac230af49aa415382a63b42b07d0d721f958362bf951cac171604a8e56098022464ab03c1f5015e03bab02c0210579580e2cf83d4a8170724a055601861e57feaff8b269f773f5c75182cb1f755726ae48b74abff2bcc14e8accabfb57645b655fb95d60a7456255f983ca07ac557829d154957de08f95bcabeb01749e355f3ab02346a93bc7292a22131490f93c700ba4d5412750fda4ee43f2af8c15d18cb04fc09e8c64abdf4abc83746b7aa1e1adaaf6d03f13120c5c46655eb86960d5c1ac8b6aabd34c9c276555183925542993c729098e4c9c1d4912aabcf047c3c855e59606568c58255e384f609fc1b2826cabc304fc9c55281825e12a22c4c4ef09da1ca49939281098e123c2c4912aabbf083413d55d18c62571cae855ddab9a3312ad9d5b3198156a6ad48cdeab6756cc68b55db8e821d1468e55d997020a7459e55d799fe0a74614520d86ae559c90681a0ab77042cadd55d5816603caae9c5972ba3168412955cf98660a7468e55cd853a30caae5c57d2a3957265a5829d17455716ae28b9eab8f1cbc393872d0e3e4f7ca8e85550c61571614e8b46ab871a4c63955c196da331ca9f8cc0995305b40b58ca8ab7756ec94d558d8f9e1f249d388672b1956fe1ab8b848ed315e43b453f986b24fe2adec1e506ae559c9068196ab7715a415d553d8ac254f2adbd5b7053a56e61ab8359169956de1ab8359174956ae39787270e5a1c7cad555b59ace338414e8c4cab670a7461755b1810201fc0ee55af80ae0f62ad6c2ad028556ae88e822eab53339ca9f8b72ab4f0af417d55a5a4e243f2ad1d53f155148660e39218ab430844143559f89b654faacec4a309561974342559b87520e8c2505281a50213b2939d2731a31566622684ecab2f07d49f481acab2b136c4cd5593823e5562ac8c30b2a9d563e106820f12f651344a7558d8cda1acaaa5c1c92a9551f618c947ca22f1c9c38f83630dfe479c32f81c7222d412682492aaa8fb1364a3e46098c125554324866d2b12562e2d586b2ab131884311872909b2134c45388a514e2556c539558788ae4f3aac2ca472b022832ac1d55b1855560608f81e10e6a19d4aab499b8c42188c39484c909b243f4a88899b19fa2664abfc44d22554a169428328aafb188c30b87350e31556635f851302da5562a81c6750e7e540aabbca09140e1b043499576aaf701840b05579827a1a4c0f686752872039ca465577a86a20eaa62c519298a4a1aabac13f0d22545626c83172a294bf697e86b4aa9f1cd4aa74719991e346c6338cf106ee1c62ab9c4d92a29553e0f084d9024219ccaab550583c2553a52bc13d14ae54145048a1127ba19dc09287b10f524ecaa82ca57055a282252bc1e1027a1a4c08f951502ba295c3bb82ad2a0955c62168af6a64f4c9c263556f8cba19fc2779510aadb50e45af4b178a6a132426781712a8a2c5a0b9c30b02e550d609e8693286924ee466830b1275172e1ab85caaad71ca4957907b029a4f1c90f84c6aad300741ec556783ca0d5c1c355658416093aab1c1f1085e)) (q (ReplayFast.packedGroup 6 0x15b41589627039e4d520a7c3370c1a053a0a9c35316c9053e19b864921fa13b40c58fb70692054c0a78c7b06da4efc7da4c7ba1fa13b4a098df918f5053e397872d04f632bc1af831d0712585cb2780190042021c0a74cafa1fa13b49df941282a73edc1a483370b7e43f4276818b1c42093ca4f836d1c46054c6578fb594f6283453b8a7d062e554a711c20b0e5200fc0978021004e006c895906f2b5538867db826f01220d2419b862321fa13b40c582fd0492527c1b6835f063a52d47da945301ce10bc7118e21050630baa4fd0fd09da527a0a9ce3102a63f9263dd0fd09da31ec7f25117aa9251d27dbc3370b7e43f4276818b0e3e09fc13c820d0106585ca61839105fa0c745b888a71f6e44ac88b8a7ca98743f4276818b293f2dc4a09548d9c52039c7f25413a1fa29ec5068a7314ee297c09f873f062e4e2a9fdcc2f053629da5b8ce17087f039c7b64337a1fa13b40c5843f16e25234a0993fb06da096417e831d066e37e4a29cfb714f93ed67da9450a82743f4a2953fb831610fca09948d0bb22dc487e84ed0e4e1c7cae9825904a6574413b93fb28a60e5418e81df038e56ac1a1800f00360aec851865f025e1294a7c829f14f629cc538873d2ae9220631f8880a91b2dc421f90fd09da062ca209412a8eb0dcca9b831ea82743f42768a791a3a342468b8b8103d237e439f813f062e504a5b8c43f21fa1cbc393872d0e3e4f7cae395cb04fe09ec9fd835f06ce2dc29fdd2f32c2e0064043963a887f43f421f85d92b96574412c825324564fecad5831d28a718545b853fb80aa530a21fd0fd09da062c21f960b288229e46188d1d1a2e2e0414d8cc3062e54fc68f93a586da4fb221fd0fd09da062c21f94411eda29e4657c0e71c2d10fe65790fd09da062c38f87292a3a571cb068557274a0d7ca2982fd27f642ec12781c9039648ac17b842520fe4dcc25383ed062e10faa29c36d0692062c796831d066e3e0c31e962914f2345c68f957918d14e96b0690fd0e4e1c7c37e8b70995f43f4276871f195e51049d2839105fa347468b8b812a7e4fb468f543da4d22a7a9d2d0fd09da51040c58a79226f30c469dc29b198532be87e84ed03161c9c38f951d2c1a155c37f827901062dc41ca8391063a071c17e9627208e428c25394f9195e3edc14f8d1d170256046344b71ab6644dcb1b961516e24e9219bc385069234ea176c72f0e5a09ec12c8253063e0bb419b81dca7f75194a31829f180a0c2c6195269942e2a84ac08a4ea4c7359c6b68519174546f654d8aa30a32286289bd3fb062e577269dc389063a51446578d3b053e3edeac28a7a9a77514c0064caf94fa0a7c68f4cab952a357414f8c4698f70c5c43ec30f1989062e0c591a110f931de393872929f921f6aea818b0e5231dc43e4337866e593a63bc0b32346552c126824b05f121f638f887d18ed0c2649d8309118d31deaea80690316188c9e3860d0166468caef954b049a16fcaf4932716c743f47964b5da1fa3f925a8cb5d18fa564c63b477f8e6a338a0dbd053264d062e0db818b0e3e4a245a841b7836e062c38f877f2a362d46afd8b008eff062c3bf8b0090fb0bf4a048ad28eff57540c5877f18ba01a4ad58b512b961c7cafd90d527620d7c138887d16c62b1262ed57115fd2d8eb2b8fb690fb2c8c930949e8eff062c3bf8b00905b1854594477f83164e8cafd46eb855e0dca36ec72f0e5a1ca417d81dd292a50f2318c3511905062e0db95d516a2572c2ec818b015e1b7437593472a9607d403580690e5e1cb439482f70c62032c2999269292a05d483782bc8dd71b74aea818b015e552c12380af03ea01ac0348729195e0bec13b820f06ca440caaf953d26e647fc0d646ddabaa1c7c0c5928916a2572c034831f2c7d062e416944516a217ac397871f10fa062c86a81fb2812546c9d8835f069209d417e95c52a961bac9f4853315660b96aa98d1e850b54fc69d418b96a21854aea882d27f621f4b15944516a2572c03480610c2e1ca4b0e818b2b5251d4afc8b63027606fcb1c940d0f921decb1780b30c26057c9f48b91050a0b94b29964085cb56a4b1c87c50f7242c4b15820f05564ebc15890b506e609dc12d832916ce54946554285823e2aca0c5d62b18ba04f40c58cdf173e539c6b4418b827a1a4c1bc852503da49e4a4687770ef61ebc41c882b05ca14e436e8ce7174a314ca33828503161dfa43ec82d288a1c7c43e90d528124ec41a482fd2c5121f641695d51746359ca22806119ca1d1c9fd915e905b20b443e8b510bb2440c318487d90fa0c5c38f882d28125772416d5d500d601a4030871f05fa091c43e9289015e0c7c63d9649105a0dc413b9041195f08340fa872f0e520bec89b8177240614cca9e482d8e3e4a24ad9873d015e1c7c94481f50e5e1ca4aa582fb041e0aac657834906ca46f431f842d2c5e4fa407a882d0a6603149318ceaa37b07b48de940d29ae06fc6638c83104e1b048464caf815e07d413b9109226d31ee17e887d0e3e4a24aee487d96a25754030871f10fa31ec86a951b27620d7c1a48caf16fe30bc68d961318ce323cadac11f0d825582a5cc6c129a22192657c4db297231b4a9f8b5298f7592430a873d2bfa457cae0487dab6a4354a8d835f276257245bf8c7b195e35ac0f0811f027a0ab443e9290ab9307b46358d211926) (q (ReplayFast.packedGroup 6 0x388601c806c9847165c2df861f0c4655aa0dbc4ed0b2e16fc3118c23049e41e401c93f300da007c00e81b69847188c10595f52c4a57a2497c6230b7e165c3948c2324e643f4aca950f2a2224bcabf4337866e4ba452bc3190616291219bca6b14020c1c52841a183160bf471081a10b7e0cdc18e8a57241e1c7c94486230c8613249d294592aba2d4c636953f18cd557638f92892c365574a1c95792ac710bc67b555dabe62dfaa2ccc6b0e3e4a243118cf517062c0c6908d1903c6047c09e8739085e451a857c7390fed295e38f928909920bf42d58091215e43841a4835f06da514ca2c84e329f21acc43588650f0e1df43dc8a5713e22dbc5034a5794ae27ac4f98a391405295e52b8b6f0e6a286aa7cc6750cee2a2aa29ccd7140142be38f92890c8613242cb84ed0c461ca445389f7114a44aca29956f215d0cde05d8336813f1cfc04f8cb910d620bcab15255853656e492a549b961e56343498c0a9f6f2cf47db8693181652c460754758dba4234ac68a4d29f22852a1ec35906ae286a9aac6230dba297c393871f0e0642368468a7d141a0794a588b0f0d262932846c35914f91b765358a1914a22a6c92e949a866f068471086dd287a138c19b826f211949560f7829b161e1a4c602508d8c46187c2df86430492165c394831f211a05341d283d926aa007492a912b274e51d219bd43d0342187c2df8643066e09e2a9cc29b03de58e4552835b159d26264c4829b12610cde2cb8729066e0e94846546f948a29b4530954f141550f636e81a10b7e190c710824909d651bc13c95392aba50f4895555d8e3e1ca4107955d26a954e6a9a9474a8df190ca37943d874e0e8c2005117838e150a36ec1a11c42062c10084ef09da50f413786dc925f261414d892e8dbb188c30f85bf0492165c394831f211a0534ad791170db950f60d08e210c8609e4a3783a528792336466829b1189529e492829b12e951be2df8336a87b187c27685bf0b2e1ca48465411870a0bf41a4835f06da0e24a08508d863e05343d1921f26a9359e45a829d1141068605d8d67241e06825a1c693286605ac36082ad211a219259ccb3716722d34a1b8b42a8232b0c006829f16963034a538c14834316ac71095cb2c1a359c89b84c905fa062cae481a0948750f439e8a57140e29245298a4303c2146c378953896df078408f941094730ab494841a189920bf4048818b15b227bc51c84e314664e9c03a946f053a282c5308b6f14da078428d835d0de206826b3c5970b82572cb068e2109920bf4048818b2b5244dc18e90af2ba6359c59095c5ab8a0a7ca28cb47181656046274d67abca359c2198b81287754fc68f4d67a8a20a7ca1d4c4d989a0a7c6b355d39a3a574614f8c32ab53132417e818b2b52572618e90af2b69571e54e89fd149a560450a55b5a8a6527a857c7270e3e42baad4c18b18862b6426482fd0e4e1c7c4f784ef22de28ccac98a0b2a7e29b2ac9d593053a52c450b4e218176388248fc97f053e247aac9ca41053a2a82ac2cac52b070a6c575555b92e232ecaad8cbcaaeb188c39489251246560c614557181f24c4a710c71f0a7e3882a9ec18b14f54c4633a95b49a774f14988829f1a754c4698893c4aa0b41fc83a5311a62230c27dbc1e51f6d53e60f286931f6d28ce5198a3d140a1d14a61c11f271606fcade53c583162c9a547c69306b62c3a51cc18b15b20bf451c8a8f0d2204fc9e28a69142e1d049c553c5853a1cf450595050d6928e65198a3d140a28e43a295e0964f297c5938a789c433884976c6432b95458697792ed1642133c4fd4a31947a2814a5b8a3099af294450c8a5b027a047c1a89160983b30745478a389887310c9e24c1d983a0a7c14d8cd69c43165c3948e21298653e42df862321fa5444a87944315fd2cae5588b2315d22cac92e9470a9f3388481dc18b293d310e81d82a729f1307660e82a718854f169e28a98951f298c14e8a8e9847165c0c58c230b7e27dc311872921fa543ca8894432a372bbc14d8ac8a88749c4467957ea6273314941c29b18652bce626829b19c12b36579829b1599308e56c8c23226f4c4c89b503b99be0a6c6254c239846510c54c4c2394be2c9e14e8a3495b32b645938ce505363142593d03b18452b669418a9e95972b6414f8abe95872c9c566829f140127be5658ac313ea0a744f754fd94d2559c50b54f9853e307aa73c69114952b2e57889ff05362b2aa61ce21049a062c5b84b2195922c8414f89fca93f27dc580829f158949de93b829b2b7149de1ab8a149f6f0d5c5874b7196e227da710c5970e523884a8792771f6e16fc31195112b2a49cc22689a322554f1651d829d14cd4a0e81d8a6aa4e749c493984d919f949de3948e212a1e09342cb818b0e3e3edc2df861f0c46544490f80a7017249dc18e949f072a0d7c1b6928307b2035c0db961f0ad61a147b68e0901ce2292941c7292a1e007400d93c52256115c0c252778b2e09342df861f0c460c7c0a692769f6f3884941831d014e02e47db949f8e52071c0e48389098609e48519626a82709e41ca8083038e589a941ce210316080405380b91f6f1ca4a8785970e5e1cb4ae385c10ab6414c35b84c3079e10849414fb58d262c3a710c24d029d32be26d84d3188131ee83f937509450cde18f871f0e5e1cb439393df0e5208342f180832c2e) (ReplayFast.packedGroup 6 0x2d7ca9282e51901283ea1c84db03e21cfc29a8b372a4a0b94a7b41b79136062c5b889f7063a0bf438f92890e7e136c0f68a3106f606dc5079269142e293c1b69529023e19b4aab4a0f8e3e4a243938617085a0b940f684db0e7e149448f8a0f140e286c34994352aee20ec35f91791425247e0f684db0e7e5494a5b8a52836f07b426d831d05fa1c7c944873f01221c9ca6b882b10521dec8629439140e54945b78a53069206da44dcb71013e062c4f7889b123e28cc05d8317268e07b426d873f01221c9c38f872916922cec7ca8eaf255e3eb40738433148a404c8b78cd0946702ec48f818b13de07b45b884db0e7e027c048813914663edc5058a692a4a29b452b86151fe53abe12c825100a256aa48fc0bb123d333642f86e8923f0bf45b8818b13de136c44d873f01221c9c38f8eaf217a2d2459d891f1f5a039c219842f20263344666861522de54d49d74fad89b61cfc393871f1f5a53225a4c2a70536530c5a450bd831602445b882fd13de07b426d873f1466297c7dbc29d29fa285c3e5811f27160d5c3c3940e94af07b426d873f0e4e1c7ca6b882b105220cc3bd90c50f9a53f452b8a0b16de3eb61a48fab8c2a1c0a757c2fd13de07b426d873f1d5e3e54153829b169254946294f958e7e2ceca928c249d5f0bf44f781ed09b61cfc5199593141654945364ea5853650741a58c149313262445d4e2384b2094401c939896e3027c8d18b2baba654f24cdc60b0c911e165ba829b16950b961b681b78c2a438a0d0cc55053633a20cbd2832931027e0d0809f072e0b9457f818b0e3e027c94481a1072e0e447db819705ca34642df836d04de266c3c2831728a206dc7d6948d0506092c7cb42e5832e16fc38f81a1013e42ec0e4839703160b945958e231d4a0c1456a8729255e308c71084ed16e13a9638f809f03420e5c85d81c9032e16fc5958e2307220db494495e49c471ca426490fd11a2510c2614b2b85ca065c31185bf1f6e027c38f81a107220d7c1a48397251202440c595950f0a0c5c0db94b5085e3f92172c1970c461c7c0d0809f07220db41af83972512062c59582e5060631ac3c2c1970342027c1cb871f2512062c39492af184638840a742e5832e188c0c5925d0342027c1cb871f07220db41af9289165616fc85d81df04de3eac5c18091023e31647528c551c460a0c7ca41979f6e1c7c0d0809f217607240e381df07220db41af8349072e4a242cb809103161ca41728b21189a0c5c7578c4b195a2e7c6b4816b023e19d436081972ac21e1463c87ab28f60bda757c727053e2d1c627811f2ab232ac85e850485cb3edc38f81a1013e42ec0ef839106da0d7c1a49289012243e43c4831705c91e2639f887d155e2b9c594816b0a321b043c4928690fb0a7c2198aa515821dd456742e58b56136c43e82e480f701d45c8807b0d0e3aba172c2e5170121f626d873f053e10cca5194c9105621f45a64c0d853e303287cd5d31f6f068404f8397031629dc0c580910e3e027c94481a1072e0e441b690bb03be3edc311916106be0d243948fb521f249549578c231c42053cad18a02a4ab062c048871f013e4a240d0839106920d7c1b690bb03be0e5c7db862322c23ed487c81b71e5945865008a9b14322a8c92e8c589f6f1c7c0d0809f217607241c8836d06be0e5c944818b1f6d43e639f831713d6280ca6289f2a11b132483a91609f6f165c394960b2c1a170453d8fb7062e527a7dbcfb714ed41be085952e9f6f155c7da8f2d2b6a13bc17b937320fe12a27dac4db13ed2916394842f199a29149d74a8f8e7e1a44267936894af559c14e8a0490fb219c33a86b28dbb1b7443e8acc813f3ed439481a1013e4abc2df8a8f0e5254b4a538a569f6b44dc547c1a10e52027c957818b278a16fc394952d114e295e8958a45aa5a029c05c906e925f045c23146dd8622182618b8aea827304e4535831713e904e618783111401027e2cb818b1a7616fc04f84c9027224bc30486dd15d621b6311872921f21364a53955a8dbb1324ab8460985364a0c7da8ac4827304e453d958913ed04e64fb959514f5027e69d86230b7e190c393871f0272027c29f85430dfa071c05380b9261e10042f081330cba1244344409f8c1204e469d86230c862b4c2d5908d013e1c9c38f81ef0536526c1a487028c1304e469d85bf0c862b4c2d5818b0dba4d3c4368a6b148a27d4505813d03c2047c0ae877d10d61822436d34f0b5602440c58a570e824d3c9db87270e3e4e9c33686b30e0650544364a578e4e1c7c94794528dbb2b4c05d8a5f0c464d541a494748273295c0d08ad30dba4c4c2d5813915d5295e56986dd262602ec2d592548dbb1b74569818b0e3e3edc52b8a4513ea29b4ac091891415295e0c58d3b0dba3edc2df85ab238e50f49db8a57151d3ede5698a6b14022944551813d0e764e2c05d8a188dbb34ec3118ad30b561b748468fb7013f316c04f8cc09f6f0a6c05d8fb6a11b34ec3118ad30342062c579925d036e3f9236ecd3b0c462b4c2d5818b0dba02ec8468a0b148a27d4ac08a6c8dbb02ec36e52e9a26e2c9a5b9d4230d592cee5b9829f16753096673829f18491ad614d8ac4827307a462d8cc70d2604f439a86b525d204e27dad0f909b255d2547c9f5066e3ed44f84a5783d6295cac48a7d148e2a3c50652e9842221ac127877d2af5))))) (q (q (q (ReplayFast.packedGroup 6 0x570243ec29b148a1e162178c26836f58845668785034230e408f835d0e7214640db8ccf24ca31643fb924b01be0efc569815b0992134486b8cd8836f146439c835d023e0c3c0db80e324951e2609c878914ce2a6c4fe8a9d142a4edca1e8791ac7219d408f87c90f560b6a3c4c1392c4227dc3c48a0b14da567c5354789a87a1d1c1c387c90f96219c417878909b629f433a958b23451e2650c8aa324ba21da142cce30536313a0efc13f292649b2006c71f001a4a2469d40e986e21c9c38f8faa801b062c393871f0e52003469d831d072242ec1cb834906be0db40ef81c703920bdc155907f0f2203a45618b210e7e1e2443e80e3155e2b9c3ba8b2881d30a14074891f053e2e945b38b9f0cea1b0426d92370a16140c5cd491f968e2d3418b84db2a06142c2818b4481d303a45d14285923e27c408f82851ad255642818caa850b0c5c39f84db2992038c217828493e30a7c18b811f13e2313c609867527024a424f8c3170e7a136c21994c8923f313408f891f1966281c6b6491f853e1d0c2198c150eea31523c8d08d0f222b0c4f589f314062c8433a86c10a3248da3c8c9f1123e1e445508a09153127c650c8a1b142a0c5ca81850b0a06284a3c8c91f0e7a0c5c08f87910a0627c454e9559152927c6aa9850d152d1e46a938a9d0f22296248fca5b154646f4af3482d8a3645d2378c4d32bc1027e271922c801b062c30b882d069234ec1af836d123e00343788acb06f21a4c182809f155e2b9c59482ad0d821cd4502409f860a1cf414f887d013e507c59046f183d227c4378946316be320408f87350cea282497f8c7918ea51e403a86871dbe31c2378c1e90e7a0a7c59b8c03181e047c18b816b0cea4bfc6048a09181651e4603851b0de243a2504c31709b6554a4f8c61706f20c2c34989f114122e945b38735055a1b04a5687b10f661eec41d81c10659282618581e9023e07fc65a87352a9e55e433a8c9b195a4bfca3c8ca283ff047c09e830b03fd27c609e8693061607a430b873d053e27c45a695732af22ce45a09479168d27c614f830b13e252dc08f95810cea132407c830b182653649d99419295927c609e830b182e047c0ffc2ad02d6551ca56871326821ec2006cac3001a303463f400d83d20e144f8829f174600346598d6d023e07fc1568a07a4c61e424f8c13d060630545a58c55055a047c94895470f7a1c5ca75491f8c2e5194528891f13fe27c44f589f314061cf41bc8693055a1b04502d2910f7a1eec3d9883f03864f7248fc61714a251945028a4f140e294c39e81e1123e047c33a8a4d25fe292ca3c80750d0e290c52484c90eb9281630b8a5128ca281426484db01f22a7452c8a15262228ea502c13d14a21a4ca328a5d140a286c5049433055a52e252ed58103c204f49228a5c94a351945618a9f14a2286452d8aa303c2047c15686c10e6e1e44a9087b7237a2a24a3c8a90959f41248e7482d905a438489b818b21c22c9a507c18b13ed20b603d818b04fe30f475782fd165635644168b21141e28ce14f8c2e941f511430a95c4905b356403d827f04ee083461e8eaf05fa310438f839503be072459587270e521cfc4168433085e18543098a0f11c62abc5868b29275e2c5ca924a0f885e10cc0738a33174a55e45af482d8e3e0e540ef807b04ee096c13f85eb141e2b3c557885510592b3e2f5829f154a215430a8ace941f1cfc75782fd0e4e185c26d94d7104e1e84507829f017e55b4143811f0422532c8fa4d59831629dc03d827f187a3abc17e8b2b031618547da95b4995f574c53d4c41925230f603d95cb04fd2bd6567829b15e9306e14d8c4f188232bc546477f8e821dfa5a4c0c1017e30da5a1caf315352afe35b90fc94630d74aac492b83920e5203dca3100f506de08f920c833f537ca9a912a80f702ec3938d3b05ca34ec907819f1a7606dc0c5807b1641067e69d818b036e2d24495920f033d2a3633a873503de0c4495e932324d924ae69d872705c924a618f8eae9167306c4598cd082e307ac0f08a0a813f2a945678ac116862afa03dc0b9014e07a40c581b716921ca403d84c9013e0a7c4ea89d7173e35a40b89635023e0d74829955924a6357204fc4d9099224a4657892b168e313c61d9053023e0d749299559195501ee0db80b9014e062c5a4831703d2027c5468b9f1ad2047c1ae87350cea560497f955918f235646ae831d2a1201ea546c71f0e520a7c494945112562d1c18e9051023e0e44af782f704ea0d7c9b98eaa950b309414d8c5291670a6c61e419f81221ca45908a99116222cc50a8a9d0e7a078408f835d2ab20c5c33a92ff1956067c546851b150a029c05c95090896414cae384c9098528de51b8a60833f0d740cf4cd79fd21a947f64b719fca408c3539020946f2a1c14e8a3696932b645618091169231341cb90e1063a507ca084b4995360e5c87082fd063a0d7ca0f8cd6948b0c445224a5783e20a6c8f092bd0696305a522c1f1053656e48f041b7836e28c604f91a2836f027c0c581b71c450a1618b84db0e7e45b4a9282852a62358a44dc433160106de44d81b705fa0c7481d871f25122dc43938a3101ce10cc2178a3316be55e41728ba49467136c39f811f02be1dec41588d905ca07c439f84db2a4a047c29282851902358c09e91792a8e32d2518c4db03e21cfca1c8a0f053e) (ReplayFast.packedGroup 6 0x57600680070c161c7c393928e800f001c907815c8343181c13f415d82ba56140d046bda6461aca35dd32328650a1e553829b154906de56e829b15810686507815d82ba483c003415d82ba062c506816396da0a6c59e415d801a18340d086dd0d5e0d240c5800d0c420a1c00383c90342057443681b70e6a468c2d58675023e1acc0b1886b01be1e1c3be8b6e8d5f01ec13f45cb9cc2037c713428782ba06dc0d08007001a0a6ca67947d0c4255d418c87350de106de006800702ba068466386230c42187c394831905361d04adc8933126a1bc4ab38c450f921f2c3bd8787299e15b4a898c3f09b2457c06f8b6e834305740f08007001a188c310861f03161ca409c81a1036e1cd41e485cb1142228c2b68675023e556497f8a6514c6115ca89946f0d0e0a1c9e782b106e5172e0d081390b951a5e30695de8bdb083413b45cb83c21e421e4d4cf001906de0c581a1027205740f08007001a188c310861f0e5222f453688bf14822a0c3a096390186047c37887c90f961f1454987ab0f0e1e840db856d2a261a1ca7c8a8b05b2172c1559587152d0a1ea7c86ae836f003403d86170e5216fc303892904fe09ec0a6837304b60cc4ad082fa834350f40cdc35d14d9057666292832a79056e0d08aa2800f0034311807b03161c9c38f81b7000e056c59189fd155a2c2c5928b1f15922d240f1835d0a560dec0cd835f07220e540e38343050e0bf40ae428781c6533c5c78e6c83372c94556835d0e4e1c7c30b872915ca05ac360819b15ae0c7485d85ed038e072443982f7220e41fc2818aaa83371b0439a8693055a20fc3dd929082bb0dec295835d0e6a1c9c38f861707220e5418e81c703922b5c349815d162a066c851834315ca05ac36082ad2685066e30b87290986131c26483bf0d62508c8d7415d95ae1c9c30b815d068650dc572415d95ae1c9c30b82ab2146050c34b87b502da1f0c58d94ed0831056e0038d19062e2dfc006819b299e056c07181b7000e057403d86231a321cd40f48617023e19d497f921106be341c38c831d1cce2e3c83d419b800e066c5bf4063862e134c348813f00c5066e0038d19062e00340db800702b605743118b491a321cd40f4871f0c2e1ca40cd811f0cea0d7497f8287063a0e4485d835f03920bdc155907f05b21eb43d387c30f72106c94883bf0f463282143c00d036e001c0ad815d1a320a1c1af957c850f00340db800702b6057403d86231692346439a81e90336047c33a92ff06ba1c7c3938729072a071c0e4828706860f245a88c730d5e112c28392f304ed1abe03a86871d710f260f4811f06ba556439a867525fe5604aa781ff099232646509253194d0a1e30b87290556428c16c87ad0f4e1f0c3d7841b295a0efc2638c7283371cd40f4871f0e4e047c33a835d25fe55646958d33033631bc18e8391217641ec1af81c720fe140a0cdc1e9023e0d74aac8d330e6a19d497f8d2b0e3e1ca4ac0954f03fe13246928c9724a60d7c495415d8c4635ac5d08d39062e14ac0cd811f062e07a4393871f0e5231f409e954719620d7c1ca81c703920d0c15590a327ba1ed43be815d0992134c2618d5a833734e42958ba10e3e047c394831d255e0e4485d835f039232c417b954720fe04fca8f8d5a82b7001c0c58a76800f06dc006862300f6056c5078b050336001c2178af6800f188c3198aa90e7207c438f82310e4e185c394851910ee209c3fa867510aa1dd491a85eb050e03043fb841907be001c17e8305072242ec1af81c703922b8c56882f720fe141a003c39d0a320d7443b882910be441c35e86bb0e1e215433a882b10ce1ce49ce86af0b1615c498a88410eb21e4c00383c8850f2b841af827e83371ce4006862300f6062c92e8ab10eea2ba41af921082b706dc006862303da1e240ad873f09b6066c143842f062e54945bb428789b61cfc0f6871f001a188c03d87270c2e1ca4a6b882b104e20a443387a10fea217c3bf83170cea55e49368287018248f420d83df077e21f418e839121760d241af81c70392540c17b850b20fe14143d18b9490fb185c0f694d7104e1fd420d83bf09b61cfc4158867062e19d49368b59123e0d24a818c5f0a162d5c43e8b5a923f1c9c38f8729072a071c0e484c721460d0c5a783532a06142c2828b5a850f19d4936871f0c2e1ca459f8b55170e02fc18e948b072208441a48287297a096c8a9419b82b6136c39f878903da1c7c0db800d0c461c9c30b87292ac6535c0cd882717161ee491e831707be2d8418e839121760d241af81c703922dac17b82ab20fe42ac2838b9c8337056c26d873f0f121c7c0db831729920d241c8831d29f5056e3c481b7001a188c0c58d2124ba2e0c08f835d0a321ce40f6871f0e5231643ba88772496037c41482fd02b643141c890bb0992134426b819b06be07246528c9d24a632a243ec44b10f91e260c5953d14fa28343bfc3172b3d0a1683f87a2836f0034311818b0f1206dca8d818b001a188c3c481b715e61dfc1428cc1062e07a45a4829b24ee306c9358b47186e1f243e5947d023e1dec3e18c3b2ab2311c225887d01c6039c92495bc90fb185c20d8419077e0f7c63b41b78316003431187890c2e06dc43e8af5123e2baa10bc04b042d247e188829b2a722a9456387cb085e20bc43b487d8c2e062c00686230f1206dc26d887d062e)) (q (ReplayFast.packedGroup 6 0x1d3c29f443b81c610ea5d2c04907892e8e5a28436973f1d341c84b8b8b9e0fa25c3c7430a752dae0f9916a8bff17fc8d44b6983d201949b34b5f80ba2d7a5b3d2a30a812d8681e822e96bf169c1ec4b5b8d3a13125acc3a9089e44f25abce8705963c425aac55d0aaa171a5a8c66305712d3ea80867b0cea34025a6cb2d00ca2aa24decb4d137a19dc4f44b4d8cf619d44dd46658cca19843984b4b88e63d1a5a4c4771ef12d1e887859b2b5e01748324b458ffe1f525a1c65b0cb21cc25a0c24922592cfe3669532967715f42e047e9a6721fa499a4b39827e134ca524b378e8607c4219853c965738f41658e4a9653516c77d4b2783ea06b2590c30f22bd2c7e02092d4946f15742b2846300360f62515ca1d176628ac14d8bd4916722cc51b4b178bba0fda58ac5a30e612c3e9ef85c0961b2b842e44af597de2bd2574d2b915d1288e20393790805287651182a7053a2872511cbad053e288a585d22b052618bcb014afba56200a489e805105252bd65f6867b18012bce5eb8a2d054e2ff2576c015003a01ba564cac917cd2ba6663834b19292b9e2af868895c715fc2e0855f25a12b86127859d0b812b76905868695a3158cab44acd8abe56ba565c06f009a014c2144ac997ba2f945128a8d179d2b1e1ed80570f392b0e1b590d495831c9c38d8646956302ec0d94aad8e4e1c6c3254aab8b7a16fc8604aa58b361712502c2490b91247e3a1873919cd233648f88cc8bc7178c502483f8bd620fa0b8c1e902e12a8e34c954495331cf4b154a93861652b2548c61d235d2a1634c92b295071a84a454a6d8b4e512a532c147252d0da61b4925694c72fd48a54a5d80a6515a2d0c5a127e124a6321892894b7345c688850d1701296626384ec94af41f41d648498ffa2122529c03527060ec2528c013003601c2527c5970b02171219dc0890676044c0c24a4d802a00740384a4b885a267a241c053278d11ae2378ebd090611ac76d48a39146292c61882951985292e14c82a3183129262cf841d27e52916028893294871c9c39484c7039e140a497c92f1d3128ee39e92fe943316841144a0f9fde090c714491f923e0a541518c4a940f2f3c5f28319157123364668bd2940b16849fb4a03890e0eca4f9cc5d16011d86025876093e33de4749847b1f112626a709448927715ec7c64935926a386c702823b1c1524d67cc824504723bd2499c5a1045524be23c8f7c925733fc675842d19f924a62cb90d2923f337c14c8c1e919b2fdc14e8bb0917f554490c80f70a6656ba451cbaf179e0a745f1487d97ca2f842678bdc90db21b4709487397ca2f8426d8ab890db3dc411e8eec908319a4497483f8af24342273c4b709cd1fde27794e509d91f3618595568f8307ac18c8691161d1eb657d96191a02133468547a183d60794554479182da14349d0471999821c646614789a4e249cc57f47858d22570a3bac4c521f90c26184831912751cb634982e08e3310b465c46dd89b6330235ec3ed08491ad605984048d5f13bc22784ec894f045c253461f84be05dc1b283448b13097c1b3827888371c9c0bd9495068d0f26059947e85b70434335428790ee1f048e741b789922afa0cbc197069e0d6c5b44197974e0d3465b418b853630d45468c2a82c7160c5c740fd8e7e03f2074c7c50f7203a4a68415b8e7e133ca00939c80f701ecadb835d1675053e397872d0bc609b4b27808703b904e69ee80e9837e0cb203dca85054e3092006c67309aa145491b4007801a001c8e3800d0c1a001c07480070e3e4a2409c9585000e1c7c944814f1982053c09c800d0e3e001c944862305da056c26d814f027207a4006807b2bbe1c7c00392890c46185ca6b882b104e219c3fa83172872331c33a939d0d6616ac65c80c108360efc4ba8c5b0b1232f20a7c139053630bc09c829b001a188c3c2815b0272053c0b1415b827207a400680070e3e4a24311818b168649740ad81970e7214f441987cd24d6331209cc18b13ee062c38f80072512297c0c58a7b14ee062c38f8007251204e400684db0c9216ac53e81a18cea1af4935416383d2535c41987cd09b60c6452b414f800e0d943574007801a01ec003860b029e05761b6827e829f01ec00680070c160b6c0a783c92bbe057403d800d0c16187cb04878882bb529c0cf414f829e4764003414f85b601ec003800d0c16577c310861f031608040a78acd050e23340ae81b7034205ac2b683510d6a2bbc899954915d9053e36e831705b6058c00680070c160b6c36e818b040205740d0814f06925654311871919821cfca6482ed885e32e20a7c07b001a001c30595df0c46188430f818b0e4e1ca4892827d2c2e008c83c856d2ade053a0d0c00d00f60bb40d046dd85b601ec003800d0c16577c311861f03161ca44c48b4324ba0574b0486dd05fa2b4c95793c700da053c6118589829a162486b46dd832e3a9466242db831627dc0ae818b00f6001c00681390eea0f2450681710c16187cb0495df0dba0d2416d88a3033e1e2682a840a85b7047c393871f2c721f243d586fd0cda0b6a3bac00d000e182c30f807b02ba5824aef818b1312067c20594cf20a91c66006959500f6001c30595df0c461884393871f0e521d049c5915f027601840a786fd2ade4c9c1d2912a85db003403d818b0b7e09ecb0b808720f20bb236ec60b27d9) (q (ReplayFast.packedGroup 6 0x205e29192991002072c40b8a7f07d61e7253fc52b0a4e33ba40fc81f19e91b4636686d10ad9117e00184c909c6483c22f48578c461e7222fcd010a5633ac57c8cbb0632117c03080e7233229c23ebc5290a5600ac1f68ced00560fb40008dc10a56148c42b87d714fe138c40b8d270cf634f253fc52b0a4a00ac1f68cf08faf215c01583ed000600046e08deb0fae14ac4008d2690af00ac1f680030002370429588571bd61f5c4008cea8faf000c233844b0fae378242bc001074e00ac1f985250a560fb442b89ad008a370429186751a7229fc33b8d2494ff1b242258133039e074c263859b0b8255543a4873090af00ac1f6852b09c633ac2918001102e3704295881f8ce633da40bd2990e961b240e69541161d00ae2648dc10a4e2e8c3e984e30056205c33b8b1c902f483c0018dc10a4e10d46898cbf24160c645be81210e2e06f40e1870d25f900ae271802a8faf000c6e08c09181e37bc3af83f907fa1f5c6e68d930af64faa401c0cb085120066f58487091637349618da28ff754742e0859b08511f4e29385251a1d18e62938d0e88bf1c5c0de81c30e1a41b221bc729083a131a21accfb1a2a19cc68943eb8c4654721eec52b0a4e149469984e31a450f1633d8d38878700540128130875b00449c240458b321a642b64003808a36ec00186391b8200042958525086a200440f880308ce122c82a80431b2d038601e91dc808b370400180451b51015e021849720a901162b98bd70ffa1f4c42b40039b8201140018dcf00ae121c6f640578ae6373c1e28de9075a1f443ac88050786303c6ea8c151bc5000e02280571b520ff46d780031b81015e022840301c201146e085730a56149402b83dd17de0eb21eec0451b51015e1f58dcb08e6371c2458d99021a361c233852b0a52149407184370ff61d641e18dc5096e446422f855f07da4b9453f8d2b03fa03c402b83dc87d715cc2958525090e12346c88da1006a0ec43e887d30eb21ff41e18c01086e374c01d8053210903860228dc107d6038440b8ba5981a372240bc573078a10ee23f8dca87d715cc1fe83eb078a372c23f8c3687d737240018dd881c301146e0857301c237246c780e3181503860228dc10ae60f1460d8d870876205a022c0011b82149c29280e11b7e0ffc1fc83eb1b1e37946ec80450fde1fac3af881f0ffa2e946bc83bd08ce147c60781911bba125c6cf43eb800237041f5846717da1fec3ee8c39008a36442458c029873119c6ed848b2586366a5f6c00107d6119c1de8dc11802122c6018ba517d9300e9618d80980336445d28d7a87d700046e083eb077a300c607880710121ff43f68c01174a01146bb4c018a5614946008d7098070ef429585290a4a30ec6c68d711872362460183c298770ef42948c3b008a375c6bb8ba50ff61d649668c391ba130ee1de87ef0fd6207c3fe8ba51af60ef429385250a3e06445f6d2c31ae52e96295852517490fae29385250936123c1f58809181e36346ef8dd71b3a01140c887ef103e147a1f5c5270a4a1fb440e8bed1b22362c6c0851f07d6064c6c182711b092fb640e87ed0a4e14940228ddb17da366a61cc4b719f12f56020905481c337040708c3908fe37b2070cdc10a5614941ff83f901c2119c5ea40e1800237042958525187211fc6c88ddb008a1fac3fe843701c20ef46bd4c399b8230de295852517ab2f5460d4c258a5614a469745dd8bb6177427f47ff8ffe1f825d2c0e1086d000e2b9852b0a4a000c5f783b0800714ac293852500060f945d287ea9847205442d443b8ffe14ac292863f08750fae295852700fa175c1f54c1f8e96505a60bc74b0a7d00060008c170b0a1604324863f0a56149c2928cf31a2e4eb46884c1b8a52149499d4c17800216046de4001800236a2609c1a920dd2f5640b87ff17a900066e08c130001305625b8ba308020fb423b4bd78a5614945eb4c138ade14ac292885717df1f4c5d2c7fd17a92e8e29385291a09215e5d183ac88ef14ac2948cec878b14a429284810d4a0eb49a884dc808b14ac2938bee8003370400083c50afa01142b788571ae901163eb881f008a35fc6bd8487100501163e887590aae15bc2958529006211dc0228481090e12346f28ddf1b4244645d28dd2808b15bc02243c58ade35f46f58487008b039c605400180023702015c52719f50006015856f0a5614a4000804500a62e8c1d687d10fae1d6440f83c51006374a5d1c4871b7500060009241174530362438de4974700ac29585251b2e0ed43e987fd0c7a10d2401c5270a4a200a23bc477182500ae6068dbc80030364000804500a614ac2948525086e1fec3ac83c51b59000606c85570a5614a42928c150902123423b802b086e1fec3fe87590fa642fc00083c51b5a365c6d991191b6d00ae06c856f0a5614940158ba30761305606c856f1815304e1d9912f181f149c2948653088500ae0158c0d8afa36fa605c52b0a4a10dc5a283ac805700dc01a802b0ab615642918d6f1b26368c07680eb20ba4692604c5270a52194c2398c091db2110a604c5270a4a1b84239851c980f021401448038dc214723b5c07f010a1e721f1c52b0a4e173c1f1406780ce1dac4014c038fc21ffc600c0e7086d0f0e295852907852fbe03c83e497db064428f4bd78c7210d25eac63f08692ece3ac92cc975b14ac2928cf0974f) (ReplayFast.packedGroup 6 0xbec5c4c21906452d9e0be84530a012c7682e81349637092c58cd2ed05251e2e1bc813d0f15206e19182f889ef14ec40d84f6865b1c3c1964b138ea20e42588c36d173d2c263a894088d17154c2af868a82730d4c09c4b078e4a0d0a57ec403162e102a57bc5630ab6170249dc575127529fe911809a899729fc26584d9163129fe69f84d3162126562ae85550b81260e86b8a6d1505218e019818f01391fae0108011025d1cbe39781db0f391ebe0f581ef13f91e9e257909e8ec308143b04717881e12bc676470d84964e3a291c73b0622218c3e494ef0f8d11ee080847b0a0f194c22443e382fa046209cc305055a1b0433a81390f4e0b5a09cc7af0f7204e21eeca6d01aa2d7a0e1c51903ce48da0e0c3830c5a1cc2001d12b0c990006294870d038606f4293852b0e2e000433680030382148c1f18d2907ba2c2469a850717121fac18c920f1995141e29583e30006149c29181c10a5234a42718add00010f8e29580030382483c65c850713060f8a283c1c1132a260c00180010e2e14ac0de870d0e961b2494c81c727921a242c1870319ea0c442834995930613ac29149838a460704001852b0a52138c676482d8b360f5240fcc170b0e15040e3881f0e27197424a86828a47000c295852719de070407c80030a56305c389882d038e207c291844b19d633dc65c8cf528fa2bda416c54103811c4e001852b03824f4c5bb45238382305c07c8003000219b4389852b037a1c342948cc91a622c1c1ad853f184a1d3c18c85231a59207e281871b0a7d12060c084808ffb00e460347eb82421364a6e47d786d6479a3c1c9830dd907065d68003838241c400145238c7a4d5cb1c41c18006149c29181c10f061d4c57e8319197d1e0e29285270a46070418b8b1a884307ec1c741c18a4e14940e08d0e87eb15fc2e041c18a4e14a468280030e9e149c68880030e96108400081c109c61a0c2c1857f0c7a18fc6f741c180061d4c000852703821c3465f83f50b06161c9e9840b16fa2bf404895f687eb000c29389950e3a543c210871f16ce15041f781cb07ea15b231cc1fd0a81148e2938d128843000c31c874b00021e0c336865f0a461d4c264842109c61a1a210c7170a4e06f438685291aae33546aa87d708424ca23c1c5230f062e8a3ebc5270a520d241ad834f172a248464f47d38dda470cb1c4783800618e4000865d0e3a1f5a31cc5230fa5189e24c84ee8a47000432e80030e3e1c6c1f684230c721e72001c5230fa6189c29180030a4a0fb440f844b19f91af61f68cda8c4f2c74291c5230a7e138c0018527275a33ea291d3ad17451086293852919aa0c6458940038006108423384eb0a7d141e33683492c7214fc3e484c9272d12161f684008843119c00086870006000429385250a523544364846707da52ac32e881e878b060c36a83428057166c97140038a4e0f1468983c50a4e149468780030396418c26483c500550f8e3438000878b0f141f6800303a245f49d681db0a4600045a184670f121a0c27785830afe0f8c6f443c58e52000c0eb8421098e13149d6949080070f1482583c500061af425b841d103d117e28d8783105910ee2c39055002a15b2015c52700550f1600184c90a4e0f14689802b95fa0c5c01544358afe1a0a015c5271a2600043368717037a070c386802a87eb18ac1e68428878b119c277800280575374090918916f9000e001853f0fa5000e825800307da0f12001c00100561974394950f0c4e18ac001856c878b00042bf83c507c70fd41f18dae87eb1fac3fe8bd71b790f1600085831b7d00ae39484350986107428340038a4a4eb44cc400180560fd429f800100560f141fa8ba50e3a117c53f8dc10a5610ec675400180560f141fa8ba50e3a117c53f8003000237042959055001e010c2a081c9098a443c2428cea88bf117c9294ba58a5614a46768a7f87ea4eb41e244859bce12146d1448182fa00a221dcba5090210ea1fac52b0a4a33c41e2802b0002149453f83a9163a115c4cc93af17da0f34368856d07ea336a5f6d3af084610a41fa81d716b615b258ec5290a4a341a53fc3c507da207c1e24507839e075c9d485068c73074420f8506886b130425f81d70e5210a21e2c5250c7214a42938d05086a00ac1e287d78986117e0e48540886b00ac38e853e878b1f4c015800108be10d429f85410e3a1c7c0e483a90a56149c2948d0519de265422684c50f3a0f341e244358fa600ac6e085270a7e1d2c21a445f8056072c2a043c587de15b2015c45f0a4e14940158d0e82cf108c212872903ae131a015c3c50fae059c22f8a7f0056119c2734a7f878a1f5c40f4167884610943938166903f13fc280872719a520062cd84c6878b14ac292845f1b8200ac40083c4902f060c8d6480188be1f5c364949109fd00ae22f87d70a5614a429288010056205c6958d25236e34e240bc7d708be00aca4888170f3a074428048178056117ca4887d72679200622f8dc10a4e149440086751abd200622f8dc10a56149440086751a6d20063eb8801102e1e7421181d1096e140240bc7d710021c9c8c1845f0a4a33f2400c5290a4a341c22fc45f17461f5c9d5847708bf370422f800100061f5c271881714fe200458e852b103d2c763ce842303960f342a1874f0b8129fe6e080010006138c22f88012a3a165c31280070b8d)))) (q (q (ReplayFast.packedGroup 6 0x66404883a3074e1e2c48d893712b31854200493793a6277a48dc975196e024447b8199241e24543c58ca9136248a41d183a7080209d430a8ffb12070d444b64833804e0e8c00b83a919591e2e65489b12452240c419878a922b33441378bf4906715642b087510c1a2fba3c5c1e30f16067448a82a512c91e2e862882910ee246c15289d68333483c0cc4781926e232c4b4958112d906664c381e32452024465489b114721e044ac893701821e2c4b68cab033214344af478b8a4a21dc4148833218a2a441a48cd11196257c0b6878a95234a1c9cf8cca8333232c0cc89688f0332a44d8898703c651c41a88a910a1a4e7c3c090c50f7220a48e6853b0e7e2522548c525152233244a64a9199562c444a088db05fa50e44e84a39930e078c914809112c2251454889df196a06743c087b914712a4601383a7075232ac1b6952f1396237c08f8351152126c61d183a7080218344d889d7086226ba4d8c42f086626c2669c8ed0f4624025fac3a707522fd427f81d10e4e1c1a668c3a707522fd427f81c7199f1c6c1ca4c4f86aa313a4e9c50d13a5332e4af816517e9332648888e9027a047c1819546996f0e8c1d38402996b48a465a49039206144c28c89ca920724142858902996b261c65a88f111da04e44864cb58a3225844a2813913b532ce659851b0a3226e2659c8fd0a2a2412658c1290cf653ca656c12f094532ae1d383a9259d32a631783a5074e03542154ca781761022652c6230845328e0bc8bf49377136c4dd4ca1874a0ea409e813f17e1327e2f5840097e324fc3d189b695233ac475b84f31d6916869ad907f022604ca241c75106450f76a4c8aea818716842418a91018616845f883dd0906466c02980732a1a48441ee91050e921d441b94c81869e0032613d22b1f82453a5f4c63d050d1686061805317d201cc915904d0186014ca8685a12196309a606cc0d1d320b247404c0d858e0b4c78f45a1818648ac2d0904d119a053483d8c0d0986467483f4c0d8b420f745af922b209a05340618383193e14cc3ce81fb20f6014c9b19159119a5434aff8071007a00ec52885a7096e30346408755277532061c1833d0eaa1cc2606d07b09de30341588c812241327e029950d27d132767e093c70525326e39884f908c52b3e1aa8ace99031a042544c27a2a22e52606d35b09512d165a2843897e3030c0298be99f824f1c14980c900e52f4e1b9827e8187030c0394bb1853228d2231c66508c52aee5e7829b175d2a46325864d0b3644d2514ca2917ed1fd614f8bae81872aec9d180c2848305dc98240c395764ec4061805300e22934528926f2a1a2ec45369363077e0e948a783d9278e157464f8bd30bd609049f787f5053210b461347f58a6a4d6439f823705fa07eca238b011a3e50bc0f684ef2a9a5494559424199024ec43fa930506920dac12047f58a6a21cc0fd835f072a1ccc55c81ed0a7a209c3fa8baf15222f625e9c27f06be303255dcabb0c1a228a55dcbb10c92228a4cdc4b7095123362d186a125c5030e0298a4d14a249bca868bb114da01841df83a5193a328464d88cd229e0f6419185530abe2a0c06188a30e9e000a061cbb906f62fe45e98abb10e62fa45df874103d614ac061861d0d2604f40b091b30eee0d243b28839260a059435c9484919b57fc4668bf917a62aec439831903d6440c4cd8b3916662fec5f8835b0646519c541813d177d32865368ca119462f8264fc751193e5022651ca6d194232740298a5117624d8c11b82992746453c9e38d17193f0df43a8920106be327a64eca6d193a30bc650c37d14a2014ca8693630ea643841cb95ff06be453c9e38c9f86424eec6124c9d975e326e5d88a6d19330c8c11b4c97965a51c45e24c8197c631fe2168bd898fb079c28691309893032c1e44bb180a645542cd91352a1a102a120cbe3175e2f9c5e28c491659022e04583f6846f090411b4b5780a649d2241c6230905245e5ab8f4e92272474489829d122d28a6514829f176117662ec85db0e6131e626d813d061649e263bc91711320a6c4894c75ab62541a624c6c10a32079c6278c49050618fc77a4ab5956a0a7c4f64c2198420e5255bcab7054a0a8c4fa4c738c2618042b64c71a8623db2637c2a314c12abe5c88129155d317e76880e31c8927fe4ff8abc98ab1c6c3354c4f8e7214645674beb8aaa4bea578cc25022e41d24ffc9ff05422bc255bc9ed156e0a9c55e4af386d64402535caf317d60a941518a6a97d72a7c1508ce4950f2a1c5f582a119a12f4615282a717a12ed68058ffe945b2ed414f8a2c989b1c9c1474c1b8e9a4cc2534c565183528f64378a69147930860e5829294d30a5c14a8a68947b28f41508c20846f3b8c11b8f3098971d243264c478c4a001a622c27f010609e253fc57501c629fa620c109160d30fe3058278987b41fc83d4b3989a604fc8478b38987703241494c398196215a61bc1f129a9309635094cc9837098c81a4c158abe155c2e047f18fe22e2a549c13d26022a4a0cec16b06aa0672142c28520f5303e2aa9320981b004401c9192981740841268fe4981343bc3424c07893e01d2601c36d0729300629891ec97df171c89f4bed8abe155c2e34bd7a39e05ac3df878701ea02449434bad8e9e2e96306864a974703241e44b9f82d60ca23ebc1f70fad2e560a686a120f6) (ReplayFast.packedGroup 6 0x2404377468f8732070c2b485590d0a04841ac926b0f921dec34788cb12190e662b485590d0a23420e1c121074e0ea417e95ed038623941cb8af313b6243439c81ed06ba146408f8539105243143c886c30731070e17e81210cea0c5c1cb88df15e6230c1ae81c30d821d8e35f8762918b23a481f8141118a0c5c49848e98ad21564342812111ee239449888e90281232e65188cb13a2276c28590b091ef04842b485590d0a1cd447d88f70d222a3489487a9112923de090809d0ad215642b385610d1e235c27188f711bd1a3e1ac873502420e8c1d3912911a207ac3478523120317ac65348f786b204841d183a703e6327c29148e9a4d61f243e5877b105e234448688cb1946276c4e8850b1dad234601383a3002e0ea40c39280919704841d183a92b3612a4271811b138a04fc9dc48c78ad215642b38561074a0ea4348869311ae1e8c4634863874a0ea43488693122920f639b873513c520ee2948527137d20ce1d283a72c591ea61d183a70f3f02cc201478b863252023b1c3a707522592361c35522711a3e1d283a90d221a4c66944d78c3a20f21f3c121074a0ea497f9557078326fc3d1894086d33334414413b8242070c91b81ed1185048601383a3002e0ea4264876302760f04251811b025e0ea426483a30ec604ec1e084a3024223da09dc3e70ec504862648121074a0ea43d18569004e0e8c00b8135057612841b4866d02760bf43c58ad282771d8c26483a50752048426081c92a1e1c748318729074e075c21584d70e4a13fc09d868f0f461b0c472894913a225a40f6816f055a0b8c3da87b125d61ea449893b306960502361c76309920e941d4812109820724a87871d20c61ca41d381d70856135c295872509fe04ec34787a309b61cfc46388db11960de436182ad27ba1ec43d987a910764ecc30e834b0f3d1d8e26483a50752048426081c92a1e1c74831813b0f46009c1d1801711be276c4a284d906161d8c25084a30cda046c822883313be04bc1b48961055a4f743d887a927660d2c86e897490670ea41d184c902420e9426081c92a1e1c7483188df13b613643b184a10ad215649af44cda9d61ef21d7c74d1805048626485690ab2159c2b083af099a235c4e18121172623dc4e284d9136d048626480270746005c1d48cad075e133448085670ac215642b488d7004e0e8c00b83a9136e04c409090391d7e11a475d44cd8992218c41984cc911f108c46948638992218c5c988f70999218e46f84d313b5135e4d789b311a50f9e26b83e6902f09fc13d835f04d91e7e0a088c4899b2344266898e8ec726ec4dc447d8f8646021f4c0c111550f9e26a88e4878326ec46a43af93261344468439992d2205c4e8425d8d7e1cec37641d583aa1cc2119c2331de1081e0bb833e820b41dc27f409d840e097479d83a91eee0e9c7b183a31e92009c00b81051cb201e404e876d0ee61f743ed83b10a924c647bf409d90c602748488e90820b0414783820704ba3cec1d38f6307463d242b4855904e63e0c2e790430db21b8c3428f8484bb0e8c7a48027002e00d401b8e5927223a42103c1051e0e09bc1d383a3020a3c1c1388408820b0e947ab83a91eee0e9c7b183a31e9215a40138399040e01f42eb83e90f3e097419282bd1e320c9c79d8763020a11f47bf4105820a0ebc3e887dd100a1d5c1f383c125911d8e1d18f49004e005c01a80371cb2426474843e9874e3d8c2eb807d07523ddc3b183e909e63dfa220c3a90746110480883a7201e223c65588e9132d223e4d284410ad215641d189a90d0a19d480b44419c2e223c1cc83a5074e0ea421f88a70166240ca058f631eee3d5c2608079009211044c949038166396247dc1411249110601a80990eda1dcc3ab87db08820eba474c4f320291e065d987d0842f165410b44cb87460ea475e901708f33b7423c902e88d713242354417874a0e9c6524199816609da0a0c9d70332274c4ba8ca9004e005c1d283a903f648a40978417240243841c782fd028223ec48688c312222424482842d11da19d40f687a302b624020a0c1fb072a1c7c8b8825b0ad2156434290e12452132c0a089df13b651cc46f44cb86ba240a0a0d229028225b44b48a09119505062b485590d0a07ec06483a307522f5c4f484a90281105e4d285690ab21a141a48017004e04bc91483a5075228e40a088fd118623b43ae87a3241e13a20a0c9bd0ad215643429229074a0ea40a0896d12b6232c39a812909b20c5c0f092ff0f021e8c4ae41418ad2009c91482bd0282105c49b88e8882f05ac0f0811f1d420ab449f894d0d821cd4658414182d60ddc2b4802724520af465483a5074e0ea43d18f13125e0c5c0f0811f1d9a369454889b51392132c20b81409523047c0f0831702d61b0439a8cb125fe26da497c3a3122e0ea44978af8947315a42ac868511e3005c013812f07460ea425448ed91e2244409c88ec93af06649d8897493a706644ba80c9003e158400b960713a6261c03849d381922b0cb038af30e3e447c14949b389b626ca3c6c13d06f21e3492349b18e520a3a4b2c8db102e232a4abc3a70752255c40b899692bf0e941d4813d027e24564a287a3138506664538915033124de09c88c692370dac92c491587460e9c05d840291ef15a42ac83a307521a14250478b83ee0dbc88a419992ea32dc48a920f11ee)) (q (ReplayFast.packedGroup 6 0x23de00b920291e3005ca3448ed802e47fa474c017275d239600b954c91c7005c9544695802e1a5246fc0172535236e00b92a691b3005c8564629802e18a246bc0172435235600b91a68c07005c30148d3802e44aa468c0172069232e00b90c0918f005c82848c5802e414a461c017178500a600b80288adb005c2b642e38f921f143d987b905c522ee9f4808e91572cac72e48a78dc217d244cd31b109a4e2244ac20f04163b82447c20b1cf921ee1b2812e90f32634525899890df140c57e41d583a6075212ec35b04b9218e1b391da907b21bc50e46f18e821bc2358c56b0d6115a62268568857f05ec15f483b8ea242723d7c1f30f5d20ce3a3891e8fa700046d847a9802e0a04235913c8f231cd4a5e478d83ce44c20ffc35103fd1e2e28994f48f030c5ca5b4763860a50d2378c3190de11bbe18c8d468d631a6caf7468f841e56ea30bc3052b0117b61ae95528ad3157ca9d456783c23162293c31928cd0c1e1838d4e8a230c5ca1c44d788d6135c14d829f12fd135e6b3846a874b032c3ce439b804a00540974341853611aa196c74b2171008e1a08022840f1ae435f86c12b1d008e0118025002a0cb41d2890f06ae04bc473811f040d0cb61ac820d08d6082c77f82831dc9081e235820b041a3a741418e9a8047081c011898b08d615ac2ad820b041a261434286751f3a0a0c7d7420780460cb4011898b040e0d74479432d874a4f9a17ac2f512e20a5423542f588d60a0448941658ab6158c2e34023865a059426b82f50046251c44e8393853e11aa0b2c3930ab615ac342816508d60a7c28888b90cea3d0a0b2c023116a11ac05f820f041a008c47089e103d204e44b1813b07360cfc4e6890702ca149c289835d0f190e4e26b82f5117a252c2b3802313c90bd6107820b063a0bd4179871d03920e4a2b3c8e713ce0c2c87089dd086650e2294c9c7184a252a26bc52915da008c26b455982d632c2297c1f723ed14a6011846b11320a7c48e4511841e08341a9835d113e0e6c44b44d78ab6158c2e184d680470834011423984723bc226bc20b1311132e38f81cb217511e626a94b288df3c5479482c31d1911ae49183e7a7ca4ac4105820d214a00742ad820b002a5474036898904a624621e0c17915f90ea608f806502bd0e9e107820d06ce14ba1d2c0bb0bd90976289825c840f083c1068365040d0e8e1b6820d187d0d06106861504f10cb6106819885c70cb41714183867e071c66783408277060c09d4081802e032c1c0814d0d425954299963d010203d2193c1f903590c2626d9502857f0abc1a341c59a362dfc2898d0e83873af4237846b08f101be01e806e837b144428d85171ac105067348ffb03223aca09dc20f041a1b541a34137947a28aa090ca8717a231bc513409d956e27fa013c0c923a9008e3068278803f1ce429c40178a5226a400b80230a1e007c4ab40178046269433980230ad215640de8683004e0e8c00b83a9026a40c2011c1bd131d007e0de898f004602743d483a50752007c3d18ca3134a0714090920f12e904863608385069e0c2409081ef03d62252090c6730e6a04841c387d30f92143c43383c12a3102764d281bd038623f42b485590a521a0c1928121004e005c1d283a9026e132c47687a309d5008e0e286c1038626940de8023120a23f4659867306a604ea011c3e7038a26940de8023013a04e449f4023934a07142b48559037a14a43418325004e008c2b383a3074e0ea4339851507d240c404e8141057e09b47e28fb9064e40240d4840287d31b040f98c8087cf07144d2809d0272251204ec3a507521e8c0de812109ca027200fc7a9003d071629489a8838714a44d481bd0386146c4c741c3837a070c46a81c30d1e0d544d287350d8205ac1bb81bd03c232840e2892707ce26ac1f48833017e22aa1f4c121074a0e9c1d4906713724eb40b384231076185c86643e78a56135a0e2c1bd194207844d28121195205044d5831921621e2c29589b90f9607145d183e883870d544d286730e6a1b04376887b0f0e21e4433816b0242491c0e188c70d61007e0de8121003e005c27583e68d1f26940de83a507521a3a361c729098d1a3e348869317e10f061d283a90d221a4c1e0456183da451a0dec1bd0a530e8c1d389588883001c211415b83e60c440ad44178e7e23621f3c06d088106f60de89a887370d84103439986b20c443e741bd918a0dec090809d0ad215642b38561038606f447288c70e6a50cc432839911be138c46b8529073620e495d87628737186c30e88e3082e234a1ccc121118e50cc432873506f60e941d385252a7e230c65188db0d7e20e430b861d111d06f60e188c50ad21564342846702420e8c1d283a907321a3c4ba86c30e6a19d40de81ed11e2328c254811b07ce4bfc285853920364064415877b10ce057c3598781073506f62b485590d0a009c1d1801707524a0446283990d1e25d4361873503860dec0908ca30f22186c37781bd03d220f443189cb26e250ca41ec7531586229a3c8c1f706d6479c4d046ef8d1e25d446283990d8619d439a81c3024202742b485590d0a04841d183a90952046c97f86ef10c6257ca6e46ef89c6264a361c90d03ee0dac8f3883d13c61b0c8c789da8d8707b4361835312d205dc14f81b1015e22ea361c1211946274428585391052217c35f83a3074e) (q (ReplayFast.packedGroup 6 0x250c1ab874702b5251e7f68fe70dc23faa4a2d065149e0a4a4a1c4d1157124fe31c807289fb10e40394295946a297c14a8a2483ab13f40ea493d9ee63dbc3738f38885f28942178bd885db0bb452f493994fa33dc2178d1a92631b4428248378b9e0e7c2bb86532116420a1cdc5770b9e0e7c2798653106e15443f6875f073505fe0bf8028924b393479781911d05247e07a93e90232237a48ec5190a162df247cc581122200f447c49118c46548a487cb5b11d5151e42d875b0a8d00b601693169217150429f81c92549241e0a2811881e3237c07848ff92623a1247cc803159523ce5f18a2517c2200c63f48ef8e3a1ca42cc930c84d709ac0bf91d291d716042e348e78afa2a92472c33120fd238602c805503b9237604481dc91b307dc0bb83610355235e145961691930774480864e918318348b243e18e52168c1d283d880b70f8402d48bd87c2244245cc3e1123d22d61f08b5091630f8463a45d987c21762457c3e11935118e1f08462915b0f8458e41c187c20702454c3e1277522961f08b0e91430f84ad8466587c2199244fc3e1168522761f08b60912f0f849de489587c24f7a449c3e1212d198e1f0866291230f8492f488f87c22362088c3e1022122361f088d691170f848f5487587c24362432c3e110e91d861f0911c8c9f0f84327473187c24172377c3e10e6107761f081dc8cf30f842bf864b161d10e60fa88e483470f840d1864e80cf103c0248067087119c61f0805b07b10266004800501311936028824b2319156e2af855a8b2305b463e455b8aae170a298d14f0b5114b64fe89fb099e2802295c00f246114a63ee8805267d13de13f827b04ce0dca186ca0706260c3457544d7807604ba1f0d3491b7214b429890fc874f0b7415d43a38a6e12bc683439b9716002428343938ba242221bdc63b1a3d0dbe50d8a130a1628520adc1eb02b50d060f984cf0d221aea103c13f0ac1068618b81a08007533c46980030c9616f42ff42038e92451205bc17914c60ee405b4165981638c209dc25100e504764928147098103a62bf8b8e817f1e1c9434015817e0474311801501d2059432640e9802a04743a8846b0502156a00ac203127a03a418f89a3119e0054103813b11e9081e011836106de254c09c89a68277008c0ff835f12a500562358025041a005409d812f112e047c73f8283111d04ee011836106de04ea074c01d002a03a2101c2030416083c61280230692007400a806d04a616ac4b888cf1346264434884d30ddd080e00e8015063a03a20adc13f271904ee45e8139113d047608e88a4824f134ca78411d823a008c23584d7053e0a5c4a3891d13c20c741b6836b11c20e5c4f289070efe275208ec02308d6135c14f89e106da0d7c4f2813912c503a60369564817f02fc45280e9023a483c4b8411d931a10bc4cc40e98682229205fc46b01d20a7c05f40e981d202fc44b8633116a135a074c0bf01d20474454889f0a56049c45e873708d6186c09d886502b6227409c88b882b7083c1058c25115a224c45c84d30d220c5ca19413b841e082c3dc92bb25220ab444e8c25115a1a4445c41278c6624fa08ec393017d03a605f863300460d7c26b40bf8736267c074815b024e266401181f104060d0405f83a306be25ac28c80230692259c4648317061102fe0f8852508d602fc011834906f622344bb894f0c3a04ec1d3897b131605b428688770e72081c08e927a8407008c23588ef06be0a6c479411da15e48d441384f718fa173c41c86790239049e0ad80e90736225c4588203113d0476338889507c2049c08e85910ec1080e09d88af0a1a05b4011834906be0e9c45088bd0e8e2dac91a82d118f9056e074899f073611ac1bd820f0406082c452829b0a52056c4d6889112fa18741d189d911ba277409c8063128630944e0452988d60dec1078203041623e444588f30c3a0e8c487890b118204e403188eb184a23fa0adc46b114a02fc4cf837b041e082c0b5815b074651c44f388e70e7e07fc872852882b72294235829b12e103a61cd802308d622d4074829b12ee25f4295861d06ca0dc44a7898b0d821ce40ad8939027226120adc46b06f6083c1058c2512f22614267869121ce30da074c023041e082c45888a106ca0dc444f88bd0d8203a444e8c25115a22e433a815a81d3008c1a4846b05fe0ab407487ce916b0dac011439b88d60e6c45a894513ca135c14b83971292247418e896313c204e44a3494986be008a4a2c39b127f008c1b684d687370e6c4a0846b0502008c1b6855b8ab631dc14a88a0873724fc1cd4941988e2eb22adc46b05020a5c63b439b8ab615ac342820f073652fa49fd1c7133d24de0bc893680b7016c9e1493783ea43ea498cf4305963c3a497c0d30051249e0f8800c8ab31b042ac44f782da079c27b4925897e435c34c82ba878f4c0c1e349238ac616742cd805f00512036406884e923f15b443a85c0922b114c01449138086043424b81348b77508410b45b98cba125488945478b76151c2dc49118b3e2c52486c4550cbe046205bc17914c60fb405b84028d770c4435d92bc802f005c6394909802e446a482c01714d110ee00b843a8ffb005c3fe46d1802e1b42022c0170089120600b84808007005c0014903802e2bea480c01723f923f600b8aaa91f7005c8d845ff802e17fa0cfc017033d) (ReplayFast.packedGroup 6 0x126c24b8ee31e4e3c947968f2b07f23ccc3d3863d0fc2212c4534111801608cc1269403257e3c94741849b092e3cb479784491e55040e29b8cf10c72258204cc0a51185002e95f8111092e127c24d82330496119ca01800b020602647ae8f891efa397477c8f851ed20fe47ba8f8f0a6e038c31e87a70ffe10f204cd403257e119c11981110936127c24b800b0206092c0c08f7f1eb23de472d8ef3095e194c7b780e30f4e1f9c3f187730ebe02642234181a8064afc23381110936125c00581811eae3d547a886a90ca60fe47a98f5b0c7a4e2442688a68303500c95f84670222126c24f84970016040c0c08e571ec23ddc1fc8f6b1ef614dc071863d087a21244534181a8064afc23382330222126c24f84970016040c125823103023bc47b1804b0b2a0fe47b68c711f0618f43cc9387059e0b141408f071e76257478c41818ca6500c95f84670466044424d849f092e002c081824b04621aa42578189031a06047b9889927123c1442c935d100a4cda0c0c6531dd6394c7b3938910b2218442e9057100a1dc44259345088e0604453418d87f23d7a0c4c4af0ca614dc26e8813102a1d6442d87a727123bac1fc8ef682070ffc1fd8f671ed23d8c7af8f611eca3d4435484af0a6e194c4ab938880174afc0888497093e126c119824b08ce500c005854b07fe0e7c0818f6f1eb23de47798f87081e194c102804b0b2a173c2bb83c682070ffc0818f571eb63d4c7aa86a90c7a173c2bb86e10ca64e2442685ee82070ffc0818f6b12b23dda081c1031f063bc410285950735040e32984f30d5212bc2218807100a1f7c42c938910864db477b400ba57e044424b849b0466092c23394030a9e002c72c8e5b1c92395c72884af09e6194c2ee400b8222153c95f8497093608cc125823108ce500c081818900163d5c7ad8f550d52173c329938920be4c62005c39f00163dec77785cf0aee1b8410285951106422442386510caa415c78b821702160e9a005c653031a3e0c77885cf0aee002a0c6c65309e601e435484af0a92110c162880f101220143b387ed10b24b845c5867d1e123bdc78e86e5042e3d0416e87ee83130e7c7bf8f591ef23bcc7c384af0ca608142ca85cf0aee1e4c41a8551106e1db43cb875f268a060422341038222153c95f8497093608cc125823108ce500c0818f6f1efe3d647bc840f01c61c5c537954b0981040e3e9879b1eae3ba47a98f5501c614dc3f284130822040c1418f0304e20b3c79b410389e61aa46d58103101e201c4048767102a1fb440e93190a3a147c2a685d50dbe06340c48213240e0c0c27041038ca613cc6d584430a0e12cc258810312161fcc41193190a3a147c2ea86df031a4332485c77301311fbe1988d428fcb13cc07180790fc91e6e3f7879b1dda112477847ef9ed63ddc20780e30a6e29bc31c8cf08f3701e4279879b1eda31c420787e587ca1fcc3f787730ebe247a3cdc653095e177622188070fbe1e9a2a7d2bf092e127c24d94030a973d747c48f7d1f0a3dd4224c40f12c9060614f809882234afc2a5848f1d1e500c95f8467046608c4125854b0932123c74681110892005401e8e931d1239f474c8e8b081e08142ca84f307363a5c1ff92ed1c7a038c54087e516ce14048bb85dd0f3624240c0826d28ba4d12224c3fb07f23a241ce8e931cfa3a647478e971c7a081402585950ca618f42bb86e101c6229c8449387108e213c73f88050ee2023404c854f0b9a112427883f68a97242c746454989e615242a5931920b6110a4afc7dd100a2e2c004844492b729cc14d8cbc929f0e5c29f806d0e3a1d3c9578336921708cc126824b0222258c4ad890b007a253c4af8961256a311c32589670ea20c44176496794ee33c462f840f07f63b22485d40307fe0fe44b3890b081e38f40718a6e92cf391c76580e3081e29ba485ce411d923b1c0718537095e29dc4858a7292cb1c5c29b890b19e1258e4ad8111046600f4a018ec3129f092c126894f12c30e5c2a0853f03961c7c3a7829325d1253ea01894e92b7500c744895b1d21257619892f292b748844ad83fb12b9257e933925d1a32311c3a7864a92bb3a3474c8e8b12b31aa44ac495ba44204447468e991c7a1aa40718a7a92b3103c67a411182223a3248fc0990a0d0e8e46284c0822302cc95f8111007a4c3c31c84952806552c26083a28c0736d4aa5824d0c062b4c0fd9409123e1d345c746038496093417c82f30e3a1c9439485990d362e3c45286030cf10e8e7498e891d220e8c74741119d32256c06c8233049608c495f846728063a4c74b8e891cfa365431e8205009616549c38e7f041a256471e80eb014a0fec07688c31d1604441cd8e8e92b3083406c82310122101c3cc808d26ba179c14088c312b209b24adce990466092c118940307f23a2473e8e8b0fca1e6c9a282831cfe09c41678e848fcb1f949b6495988a64a724abcc2309b9254e2e090fd0b3212fa4a7c06d21fa013c260494d802a092ca8e806d003624224a5c04514b90cde19b894b054e51aa4a5ccb90862330a119c23300e5250e2e491a109d908ce93a801d257e10e4a01804f121e013402891730792250c29584ed21fa0c8c1198ea6929342d41fb4943a4ea500c0278943121f4afc2c0890f0b8e123c2cc84c6928749d402683c922e6007495f843915722f845968bdd179e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319a3efcc3d20e91e9e18e82588f37347c6488c69027234723ccc725066a0bea3cbc5bb0ddd12ce00c84b28f273cd478682cb1d051e0e02d83d68ecf2f3ca0e8be08ebf010c82c475781ce31e238bc4c92c1d08b63b0822c891b0bbc377411da1460472244c4891e96122c7a74489891212347c445db8bb61b3c2b644b3801e12ca36fcd1b0dbe3482386cc010d3a15b237bcb05060631b2372caff18ce185c5bf46df960a144463643058d260c1407e46d39d22542c7c246d183e2249c38788868cf304e468c4651960a182656f813915a9180e5068a7d13ee1dfc53d45ef83da27d22eed19f068e1756369856c8b771a7c34d856c8a5b4bbc29645b58e7a1cfc68b45959876489414944d989b204940af4551910252a22a7cb91155e2be20edc0f703b622fa2a5c08701ad152646188df011d13d627a8549201a1aa480145498d4e1aac8024537933613ba28fc0cb2b5d14763578a588a0f072c8f144fd808e13ee073876889eb3f5c7e986a51f9d13868bf93f489bb1374734443d8b1a18fc21e44df8e360d0a26ec0e301be38b2259c01b1205084e1098e8c8963014c5af8c9c8893000406188f8888b2e2418f430794be29ec523830713ed110e15a856c80cf1bdc44f402f805e019a21ec5750b6910562798b9a882715d49ca441183f603d21f2c2d11e850f8e3048cc487971d8411743a7821600a219bc57914ae17ca0b6c16d0d7e1e0a193c04d297508ce2c38712842f085c092812913d5085e4fc811f142103fe9ad82b9028a03fa0e6c8cb0df90606469864a82071204281400b839a076c07a4001a57e002c24781030e1a044400080b327d2101c13d935d253a140c9798727187504460538407012f023413d4001807a1604386800105fa040c0a892bf0016123ca01804f003a0444276400b842e040c00082fd0e1a002ca018581007a06049108097002a01cc83c8151129e4ad42de83370e5206dc11940978302040c95f803d0166577c203809700d209ec9ae808d1229025e08180b32bbe00f400082fd0e1a49d4475926f009a166447d809683034afc005811b042e040c00082fd0e1a160401e81810032013419380b302a201cc4a792b5188e01cc2de8336873f1b4427f432782061c3495f8581080e09ec0c6935d0b2e4a7414992f28303500c252832700e2060403680b321fa577c301404f809e59440364327898212fc0ec871d0e4a1ca433c423385a23e1210bc10300020bf4386800b257e119ca01821707f608cc1098495064e0e7c13782c0873f3dbc7a98f5f1ed63c147b68f1509e64e6c82d92e0864f00f42c082fd014e02cc0a882130cbe02cc19382ba82a3005446382f902a20e3638e87290c9508ce000823300150cde2e0883115a50c9e00d8e20842f040c00082fd0e1a002c95f8581007a09ec13f95df064e4d74477808d11f60e3410b8336871b0cc49214337820609ec193935d2bbe1c34005811b257e160401e8337092a063494e859725e60a4c48481d707c50cde1938581020609ec477935d257e000417e803d011a1c34aef88fb25ea09fc005811b094a114427d845309f24484014889510ea0e3456943278206101a0a8c0ff009e01b2081c60d02060544000800b280616041198f6d12a648841094233a57e085e24c821385a23dd20a8c60d07fe000417e870d0b0200f41cb85c10ac616640a8907911f62b4a0a8c58105fa0e5caa580ff15a5040e306800105fa1c342c0803d020601b495a804f072e03fc19b41038c1a0ffc00082fd0e1a1604aa580ff020604461cb8ad282074d64a31831718b903fe17c85990b81025e8b98bb880f31b9c372902c8003000412680730002093493a804d00f203d40fd832280f3000412685c9000209341ff85810b8e165c025c83106450006a018001046249d4027890f0096250c039404b800208c493a893f2806013c4878b62803b23bc2634001a57e01e4025800b00020fec1fc8581007a1c3400e818902360fccaa1893702f23ca400a83270ada16f495a401d8236249400e88f504f602349ae80290902114c85a929d0a06448497987270b7a30ec4a6401d83120074336811b07e63ca404b844b1295025e00e80970ada17042288c47094a192c3a784ec812f01a400d80190b7a165c95a8903072e4ba203cc04b07f6002c08d92bf24ea007427e89251659012e79480010e1a002c95f94031e4a3c9c771804b07fe103c10285951e5e01e4264810280f3119c7998f2f1e5a0e6c2478f2a8097103c1ce811b1dc63934492820500961654019807901c6025c3b687590fba1d5c1e583e5020203fc25684f11e56433c78640018e1a4afc2c0800107f60fe479a84950222054413d818da6ba448494e90b525e617040e8906482a30fec1fc815103134d7413d41818c7201b20a8c03d261e4afc24a94030b3212fc2de85630abe160440f8151090204cc342415180d24ad45ae4111a57e12541fc83fb0e1a49d400c804d128a23ac2ae83f7253a4bcc13d40019e52000400592bf08ce500c01e81111fc63f6c7c98dc31fc24c3c24a8fdf1fba14dc257810302021e9c2dd84150fc61d7c40c84452736137426f84f502a22a4a088d403257e3c94797811109323cd2088c40f02063cb2005d2bf0466093400581111d06127c79a4111801608cc1268f29001608cc125824d28064afc0888f2f1d06) (ReplayFast.packedGroup 6 0x1ccaa5800b12c618e406185c9133208dc028822c8ad31d3444c44cb864615a4265920f09dd132e039832306fa552c9f481fb0a66258c07c89f30ad22934528926f111a030c4d7811f024a132c5bc456980e60c8c5268a5112fe00f49f4837d03f621d4aa5853324de01c44d98869064213b42b489b529c62bf24dac3d916be157494683f703720af24d9c07306462934528897f06fa552c9f481fb0a6649bc446896301f227cc8dd897b023e030c4d7c3210e2e3a424d6c35f25e52696aaf889e92cb0dac297492981961042475c2b305f5171608f815e89970dac475407180e201cc5268a5112fe00f420142f5884a132c211407192c6030c038807311f210142be89290b8a16744d24071861a101c4b182f512ca1324201803d0b0a0ef4038934b00e610e4026947f1932185440f489794a2225c03942c985923c524d5c9630b91225e888889709ad26a68a792e30c560e924b2c0730c7225924d3c25f06e5269661d88a2934723dcb0293049327043426b496580e64fa400580c32c5a100c01e89651eda264c4d0c1fb133721d4038499392c6030c47c832326b21c64188896892cb264c4b28402846f21cc38b823693330c8c4cbc30d1e59264e9c78402894f042c253422d8eea1c5c38e87250459053e212842302d2072c0eb814e93230cc415e496596ae23e44b28873046f0c8411b478b823e1e2a3cbc3810f2d263e7fd8e71031e3b4a4c6c07312c6294417a80c32a96102c01e807111be51fc3fb87290966228a4c5c177011125de3948976930b1a4c09e964292ff237c208497d8e521c9c33588e888a311441cf497b95662dfa4bbc7270cd525d64bb897492f30a7c5d4429992f20a641528a4092f32a8414b8c5292ef25dc14c82a5147d25de6288297153d25d65168bfc92db23a4214496b8c520a4a27cc4f90805088e1118694824f1d040934969a71e08dc4b3c8731e5917f62dd85fc92cb2d5c38b496384d201ca103c4d1040d049e18c81268ab30d4c2ac48bb818a22ea26cc31709b1258601a8a7e92134ac448449058aaa241246dc3e711b523461f388d091eb199c47a481d8e7a207247cc8f9000109ae066826a92bb05148ca48cf886245a234bc6970029117e0f0845e836f233c0db46418e7a190247bc20f11ed256683d8225243d254e041826f25f22536014844382f6110a2f4c269002a17a2109c2131e510a5614a829705423062405cbbb17ca2f9c596861715711fb60f087ec84d34684134464d82d6491a179d5eb05e50bde17b952d118d09a6059826885e74ae46634269abaa1834326954b04d20e3417b82f305f6202c025491f95d6047c5b648fb84f60cc4136464d81661932198c27b066209fa326c8fb1612183417982692a9603cc1c6864905f2202c326820322ba46445e948fb8c1a0bcc13482e7064644ec3a881fb21aa0d7c4a6827a91d707d49f480f327ea49bc47542f38c1a0bcc324456989da15a427742f3923e183417945fdaa5a23ea179c0b304d219242fe82f289470d9c83f84a2924f0c3c58148c18036443a134c0b32baa23048d185bf0b7a1834aef827b124e13b44a993f304d2552c00e426989da13bc357844d118609a42b6495389da13bc13d827f2bbe092c89d85bf0b7a30e4864912125e6023425e84bb096e2ab49f48331118619ac24e87fe924f230413d95df0b7a254c9f9892716120e34aa5877512af2b4c796495380d601a42df85bd18724324890808d07b60e34461845b126d233e4d19645119d21265918ae510922c923bac4c90ee9110e01184430689253e08981dc91832304aea494daa96053c32548c1a3461124460494b977e2fec5fc81391791247648e8b829293428c2544945856e2a1415c4927924e0c82478c8f1011119e633c8d1a8887099c2218342921b1a1c4869250856b008c1328343056a230a4a1d2e704a524de46284c28bd3234c2f44927a346247e12695d4923b2d945c2813916a524566908b8328e2324a044c08904d91a5e05986968a771ce41b4853a921f23f437745fd843244ea179c0f32a96193417c82f30e3a1ca42cc838d041e413c2fe470d8e1a1bba485cda700a24864470452386b2148a322ce0b046a3b8a2ffc7490e0517f61c086450bfa17fc2dd866305f523d619a82b8815325242b640a1814202a401448ef866a22a2475ca51111922fe44f92d091331b24377423b9e423b9411d8f3e910713b435087f68ec3369c3b04881984a29b43d141c5838a24745c2850d1a2921865f38be10a322cb2240c4810a01207e5968ab917ce17b45f04683913e1a0a0a3c147103d117622e813290171894522437f86fe0772284c5091739175e24c8686881f2d1485f407d8bae01f4207880b26d9195632a8f74848b3e041228e168dff1d2437f485996a62e0c2888aa8909b2d6c117484982722b5a36ecaef0dba338240cc0ed103120fe0eb85f90525180e3018a76906b16ec17d482383ee4f022f4c5e90ad9207e22784c0903b1cfc39a8d68903303ac39888c2902b15ec41f8f8e902715fc37a88a48bab0d1c36785d4901f15fc44f868490130a2c12748078b362d6a3f9c7250fe51ffe357811883b31cac0ec87751b691fce2f485ba8dab1b54a2647ef8b5215b23f6c11f14611f9e83d922a8ccb199488947e587e21e72184c1ed06111f8e66387e18cea331233ccc8f0cf2)) (q (ReplayFast.packedGroup 6 0x2dfc57f8d19142b06e40f1811f1462343a42ac1f110b221541ae891524f606e46894a138dbe17ac4a489e398ce2dfc57f86171a31252636f885910aa17b458141838306278c4a44a118f520a32507cbe717ca2f8442a8b2c941726c45364943863a250a4bcc97917811ede73880df1c65186e30d87b69413331c68f829d186911169db963883375754222825303351b5e4d78ae903f248ea0cdc9890dad01ee03d819a888b575422292e893cf07e4044c1b122120222151c6d713ce29e41518a5e940f32ec67f82a714e100de01880371bf9280613980f293ff506c19149cd825a27324fec2a718d127ee01f952f26fe042419f49eba45641d497349e9964e0dca499c4250846034c49949e7854a0a8466149b1a2b22d7c4688acd051905fe0bf825282c7058c41a48eb988627bc1038c1c906b2fac41a831e835707440e581aa8bab26c4475421fa83a32ea0bfc31f05ce087c11083730c26005c2ea919f02fd0cce0e7833305f50b6e14788d1051a1ca439387a902160b6a4f2c9db026a231c08582fa91d7234414681d711d61ea24f1d0f124a1054e4f181531709278e1ae835119290b1e1638e8c8857347c68d842d19ed089e53682271432015421549e1944a2f8c2198be0879f008c558892d025a23242768493079e131a40ec81d0e721d0c6b6492f819e24ba4efc055085127761a58b6485930b2479c49db80224b5a4ecc08f11891846011861111961c024ebc8c705f527560c78e7a93a71c6c88b496794fa347c2188cf6924f2bac5b68cc52b22316a238c92708e22d2c7a749279f122d247a5470d8e3a1c320bcc1790a01143e5d0850f173123762d886408e1b1c94394870c88e3121c2388f7c915f0ae4aaf88b4901700d472a42c985923dd2395c7250e521cac38641c38cfe23fc85181c319fe29c42198cfc8cff3ce47ba82d31d1919c64b385f28c8b1cfca0085ff8e7e1ab22f2c5e505a20b1474f45e59d720b0c7e145dd8bba459a02dc05b03ba19c4067802889bb13740cfc0e301ce37d2043c08711b9052e08588a8808f1834324860d049e011c4e4814b033e13ac541874f0c96165c0a591670992471c9d3880a89fb17fc32543e391fa42521b4c4b9115d067e12780470e9e2e9c27184c913920da413480150c96067c5644369872e011a06bc01b01ae253a00fc73906d2007a19ec33d0bc90cde1f18311124d011e12783150c1a1924205867f008e13bc23384fd0c6609bc19b44fd89fa09fa2ffd0690bc113f63228aad13a608c42ff80bb09f9066ea1e819b141513f64d784fc93a719fc023838d0c8a09a400a80a7017213bc27688c5045a09a400a8fc120ca2d1c5ac84c68c8b1d441349069049e19142178f28866f3c8c19b8f3293a3174498e42ed85da33024b3d07d076101f67928efd1e523b8c03e8f268cff1834264824f029513ee55486df28e22b7a0a5c14b0c910a5633f86810ad908b614a822c82972e9c0a542398b0244b2023c2391c523e5c02384fa89fb3f2c7c88e251f8e13f47ea44fb9fb23fc427d8fe4845b2aec512414b862a2fb44b3859d1b4e3cb43c490fd029608a4312822d089e097c15e907b209a0e344c149679392259a4e6c12b0d29260e86b89829397008434a49a18b024b0a416cac710590cde4e38336832f065c4d046d7944a2f3c1538be28bcb179436b470796be1c1a217c42f17c12726a2f86448b9737cc2e549c78ba23bf24e2c8950ad908e611c8f2c938716ec17c470795060f549e685a305f109161228a0e845b1c1c8ac81d700aa56bc11649c18afa44b24dfc5811d8105260a4910c93732c042d88b029307518426248f991c246322d2c51315290c0618089b8845341d482684bf09821694a30414b9306089c536822902962d6a18ac31511f126f618b8be491f323e45f249bb8b022a924dccab906062eea11cc2391c2d0c561898315160526de2c0840a936b253c15e46dd87ba1b72180c313062a0c024d9c7292499145647484228a1306f428a850893432684642835519d126be4d78cc706ba2db211bd29d046d0f061e081b0935f0d64adf499b93360f6a4d5ccc71982142c65f49a793e6047c4bd46558caa3c52174c2e90666077247fcc0d11fd26860cb8b74933743ac45e407180e201ca2eec6f5112905ee0bd85dc93330e044a7923e8fe71ca43f9498d8aa64502038c0b300e125a615e955f1151253e087894e81171004214808a92c71d2c343496196523c2a47cc31715711e2e1b581b2899709ec4d3827e86ff58c432f8113021e0dfc15c430186022b6a11bd3d506e5026e0b8878a80e301cc9f4800b00e200f44d084ca80ef085c152854e80e301cc4d584cb00e208dc7a2915101b23dc472a8f6f0aea00d41d887db0ee6026c03b81951e0a26b479c44cb861a08dc1918f28846f08dc01e84cb00e6002c9f48960899708dc01e807300164fa44b1807327d2002c11b803d134201c411b83f9131a08dc5ab88f9099625a24b1c1fd133525864d0830c846f258c2e48236912f2ad455e4237912e26642058237112e01cc20880c50996502438d807127d20e5c58b949110dd249630a827b04fe0d9c9794897861a01ccaa593e90016132c44b8f311c9a3c8c4928960846f030c11b80f90996258c03980d92a965024494871d0e3e27cc3ba88f306263cb24ccc92900e5226618789f2846f) (ReplayFast.packedGroup 6 0x83c21c937f095114de2768c49229d119600f81c300a618542328537131a455c343453788ca1804309801f038600540388247099218542f584ed097a058c044831d05fa28541e94465803e070c029806d002600ec23284bb097a14dc3ae920f25d11d76038824701fa3f04138825f27e643842af96108a6f070c00f805300da004c01d853708cb13b4275914f25c64eb42af846487a7180c4a486de83870f4c00f81c309f329243cf44a784c228421e9c01f0386014c30a807100d60f4c0279251131a1a1c55183da87a7070c00f8071048e01ac30a80b3009e4fa400584a701f207f4a3f95ff063e0f4c0628ad115e2230a253c0b300164fa4038806b009e13e425381fb22e624a41e980c527e62b4446185a32c45129e0298071063e1d5446696550dde129c45488ef11ee09da27cc0b300164fa4038806b009e13e40fd917312520f4c06293f315a2230c2d184c308b22bf227cc06b063e1d5446696550dde1d7483a84f910811d7610780531352453c1f684ab055e266a1d6c3ad228624da255c029125e1f920e1c01f00a618540e1858300da00ec6044089817602220e1c01f00e2014c036801300761d7418e84ab01f21e2436982b706be070a3aec01f00a601b401d831f0f0612ac3ae88b28f07309c07e825f2a0a2e523b1cd4326fe07dc91d475d93de1d7456c473384ee268c47f46e98a262b3a372ccff0b62340236bc31f26fe59522cfc59f25c5186e01c80711c42091c00d8a108bb724bc3fe84248a6711ac4cf829d12e111de221930487a714cc3c1433384a60c8a14cc38b0ea9066e07e92e682bf0a645db8bff053e28ba07ed15901f9048e58580d101aa0f5a07ec9b116be154ca36401fabaa007c09180fd02be463c1e0415f8176180413889e7125a281458c40fd803e176c2648615024615f42f582fd06660d2413a8271140a17242e092ed051e2634974837d0ea60d7c18e88a5116a247435c90eb275a057c2718477033603f40f183d31a3a31ac6858c9318661cdc30d415f89922d3c03a8e0902be037c72e4641a1d61e5a199c01f024643841e0812321c2007c2ed86150afa0bf413985c10dae26347a18b4f09c60cca2edc12327a65754091801f0bb609c407c83c08bb7048c87092e9003e15f42e081230c2a4bb45a090e105fa0a3c41f827304be201c179833389ba066a0c1c37306660c7a0a9c1cb0a85048e09180b3024602ec00f86150246190413a82730b920c7450a85db0306054c79c464184e60f06151824925da0a3c974418393f6060a091c3c1216e048a30bc8071675048e00f85c90782185400f85eb04922654091861701130dac04482768c2f28544f14123863a29dc30189f714f6287426d812281134a240fb871f125a0a4c04445db8d0e2d3c3c484ef1f09159e11a8e12878303cc1e043338bb60ccc1588346829f4bcc0a743c1803e18542be8a050b824bb4974855f05263f04468826104be072c95a827107820bcc79c45618c2a15f44c685c089f7064c0ca8e4287fb008c979808d1299066e4fb8a0d023e27dc53c8a7d14f6283453981e10e6e545a00fc19b241e007a1e9c7790c12047caf840fd83c62c146368c9519ee047c632837901f9057e4fb8a7d148e185c53d401f8336007c13a90b702bd0f3e5f38c9717c1057e0cd801f06d60d7c1b6827102be4ad48ac8a1513c2262453682fd0642180c50987171435057e2f583cf05fa180c5078a1302be245426d8a18879f0c74113c6df123a19e427d877f122903f60609496803f066c00f80b3216d007e00f80bb07fa02e40538273012218043098615033617ac17e83cf14260f4c95a89e101fa109c4c48a6d0e2e089a1e9ca1300460bf419085bb118e180c507815f1312282c3ba43cf85fa0c7450a86030dbe21541e78d191606159c5c143cf8dca54fc42c40fd9436283453e85ed13ed007e30a819b06fa17ac4dc928903ee1c7438d83d301fa4ad48df81231426007c6fc84ef20820f3a091d2890e364ad48df81f7063a048c91d86788247007c2198d1f1a3a31a409c923b1921007e53e89f714f629d40f686bf0a1619d400f40fd86fa07dc944871d07a6048c50982fd0bd6048c2b081f125121ccc30a80fd17ca0a9468e40fd8a7a20a442f882b10ce190433a80fd0f221c3c1a986e90a1614bc8f28c8c8c83347c46e8be68ac329e44fb8a7b144a16c4a1384db0c81048e944871d0e6607dc30a837d0bd60bf418e86df07a6048c53b8aff1a3219e463381e90cea236408d87cc8247048c50e43d3804613243c490fd156224b4820812d11921dd455183d3002d048e0f892890e66048c3b18c6b027a1584513c11b15611d8e0f892890e6614f4414885f1056219c3b1879118d20d4c14f8c5724523012091cad502462c0a50ec9f729b629ea4dcc615033626e450a8a130c06287421994469427284c53b4a1d85fa286c3014a1585fa0c743018a1d0f1243f4a2384330cf22dfc57f8d19142a346a50eca1b18ce2dfc57f8d190c2e346a50dc4331a3e3474a9f8b8093731854011819b0bd60bf430189e314260c840af84c90f1243f438b8873029a2a8c00b85a71311057e0f8881d103e14f441589b90ef601940af82a52c0128661528b0094272f841528d1693732c0455c89b90c822c0a4f1c5eb05fa0c7442a8a129293278c4a488558dbe1e2487e88550cf2))) (q (q (ReplayFast.packedGroup 6 0xa4c4b581d90c5a1142132c08f003e2ac430a83ff07f200542c282bf0b8209dc2af859b0a2a01ec26e867f24ce1b5c132947313ed0afe0e1825283b31b5c13287350a26076468882a7197d09965068b8108622dda0ecc6d7141a29543748a7483870c7c10c92e882c72604014414189a61a4409f88110969033627d8140811f0c8c3008615003e0fe40478043229a00542c28913019a058c0bc93d306ca05fe18f85c125da1d5432040cd803e161404792c307fe0924021824d04ee058c0959041125a1704066855f124609949b94163849204bc9bf8107019b0c7c94685c0811f058c1388615003e0ffc1fc804302360bf448981c3093605fc09581a5034e4f4c066808f04a5033600a90792482223402981d8811f00540c18da70356238495a8029011e075c06684c109bd05fe1388615002a48cc0bf4163803e010c2c283ff00ae058c90a849b0c2a0fe49bf904127a64dfc085811b05fa0afc129907924820c9c02992b50982137c4818729068f06dc7b642bf85fa060c173932f0356130415b8667256a187c26f4299863e41d487e41c3a6f6007a0b1c615003e0ffc1fc85851226010c08d82fd0386094c1de849b246641e4920868f009e24b49e9832700a613040b192b509bd070e13b804302360bf4961849b030606ac2f181c3025641049e984c1256a137c120c21b0d29070e13b82fd025e00840a381c30a7e0c7c38d8219044211da0e1cda70236080495a87310512137a0d5c1690881060e5af842713d5058e481897711b5028e08683a2810314fc2838540803f007c0408089849a01c2040c01f00e2185400f82470102028c1be925101124e8c0b1827107164ff44d24163814618540408089016607ec00f806b24a215ac1238583171e435438f8c3b0fca12f4010897e8113007c05182470c2a02045f580890bd6483c18e82fd0c06285442a83d28147020430a81c30306028c30a8081015e058a0c1c615010206ac00f82710306070e2b592508307091c0c141ab814602cc0d541638b06058c00f41ab8c2a02042c1801f0046028c0b1c2472a96058a051c01f014609cc30d92e88307160c876898d0cb2060a051c01f20f218540408247002a160c0b19251039e196c32e92e91f8221ba03dc2f304be01ea040c1ab063a0df400f8241096e091c04086150146070c13a838b06be0dac49488af123a24a48b18679297e4d644f9877f0f3d070e0fd806900d6008c86a871d0e361c7c2d488ff0b6e1e0c309897f018a13e498240a38356007c120806b096e0204051827507160dacaa5812f00ea264c0129163094213b428e8a650d3a005a051c1fb06fa01ac01180a30fca25fc010810b097906ae12081ab04ea070cacb8615035609c413a801f048201ac25b82470a660dccaa593e900160c7c3cc82bf068e237c175947f05320ace00386ee8387007c120806903864414062806b03560d9443f910304ea552c1238081063e3094b2a928d0e3a1a6c8b1871709da3db443c8016838709040d58271003e01ac123861526fe070c18f41ab8046007c120806b096e091c04082b3015e441447680c511be06ac982810b06861c9439386cf0eb90ace011801f048201a403584b7048e020418f800707fa23fc17585b70b521ccc2ab866705650ff61c0802300d604bc03a937f0146008408483fd160e4c12120c01f0c2a1ff418e868f04820d7c1b582b724660c74a5f8f1b0c7e1e6a120c7fd06fa12dc00f8615106607dc55890790d1e005401d9241111a01340d18240906743849198a150cfd1ff625b92e88fcb008c13b85df11e11e0e13b80230f060084984894e8f07230c13282b68ef30dac5584775834e069443a475d8b52005a25bc01f048e18547e084b704e24ff4146804d24821d7418e92290d1e0adc78d94bf0c7e499c4b38c69027232423aec01f048e12dc138828f051a072c9fe827503a2013492081ad0c2618b41f380170e5218540c144b7803e091c25b803904e628449fe868e896f007c12380810c2a09dc130825f0eea464425b871f25121d7225bc4b3248212da3aecae90eb91dd612383e70ef230ecaa580c928fe4544461872905e61dd428e8f3a8ef3091c7e0877924660c74870868f256a0adca5f477985e61d767a187e30dae19d453d82a71a391b5e53e8cc7054e347a347c013290d16de07680eb11aa14de6d3894e89f30d7c22144df988620cc47543fd820e04ac36b42b3880609dc1fe808d1212231c1599654897b0e5426f93048977162c2db44b7851e0a4c13981aa88cb24bc21441c389ae0dcc08481070f320d1a040c01f010213e40e140a3814620620e1c01f00a638840408a490805020600f81c300a6185423280810a6e12dc271868b18920f6225bc01f0a6e12f42c18071048e01ac277849d01664fa49288b8f121a15ac4bf88348103007c0e18071048e119461d806b0c2a14dc25d84bd096e138c0408ad110d20f2446f80c501664fa418f82fb13ca0abc4f49304810307f403895ff04ea0204870831e896f070c00f861508ca14dc25e84b7097612b4038824700d6132403085eb05fa13bc233860101664fa43ae81fb063a45cc4948089018a2b4446180fb095221bc57e868f0e3606e41ca83490f0627cc9ac897b0b8a1de43cfc67926d633da3c1cf45127619547b58e55265a111a3aec01f00e201ac123831f05f6) (ReplayFast.packedGroup 6 0x4cca033c7490afe1bcc2fd864300ce271219cc57f0dde23f434142c184d21c644f9935912f62a6459040f780d201c2077c07101e5025e04b81fb01ee01c41be80ef2142031406383a70672043420282c086730dac09742c180e207ec1be80ef01960ce429a811b05fa0b021bec0f70672025c08d81fb06fa0bf40d4909b1826193c08680c90196101429a82c184d20b041348ab917c62f645ee842d040d116603890a0880b220419040f7867209a45f187431572008c04b811b05fa03dc06280c70196237c1d38bd9021a10b4103832117ba032444040f783f603da19cc86917c103de03880f685830b043a194c085832fdc39e8bf882cb0d7c1e7414780e242da04bc03f007603ca03ec2690e3209a444c402b80e201ac1348af700560294010897f028e01f4125824d02ca0b0404b84048583552c1348af7132a15f430b89c321fa255a0b2c02b018a029407a81f52a9601c4035826915ee00844bf814700fa092c12684ed1506059402294910c2a2b4c0e28f2e82cb0294205414784d200042c080cb0ff500ae1348af700e201ac034802900fa092c126804f0056132487e8789150617f40a3940327462b4c7998f290c7a511a015c0b3001601c4035826915ee01a4014899500fa00ac0b2825f058247ec208836706721d544db88a4858300ac1348af700e201ac034802902ca02cc005804f00fa093459d92ed04e218542fe85990b36200c21084ed0eaa429c19e82c104d227cc9ac871906323cb20b2c071049a092c4ae80b300d6013c03e85ab00c209a413d827716764bb42fe835f0b36200c2768ad3104a0592015c0b300e201ac027826915ee01a4014899500fa0934015845904da09ec59d92ed0b36200c2fe84ed10a917f61348b3b008a1abc403445984d22654038824b1f82032400083f716361012015c07100d6013c059826915ee01a40148995049600ac22c804504f609b40648c3b193a1b0a022caf7132a15f459d8045100100ae0598269132a01f4038824d09da00ac2fe826d04f64bb440188559eda209613489f326b21c8618b8f2c8bfb02cc038824b049a437c8a88f2d104a2b4a03ec0b328fe0314aff940300021c84038824d049601a4035826915ee00a41348af7132a51fc062954b2bfe0e5c205857d167617f42cc8855098e116458b8ad300f92156a3f80c52bfe4fa40fe8855080607f41fb854108a613aa42ac5430e3621ba390c0b300e2083441f824b00d60934aff800110aa07f486f95ff004208342be82710bbe17f498285430e422bf242ad5ff10830004205483f80d6237c461808328fd19ce339952b296520ce37782eb1169207697389df045d20561e684c49027256c6154811958a560c4fb411983a204623fec37906ea316a246cfc10c5e12323f7c71d18a91f969b78cec8f6f09a44d341ad835a407a3d7c585003d1e7e134926109b627ca331cb8316f6134c554433d8cc60cf4377447f803e577a234c46908fe40722b3c5671dd9104620880c5102d1e6e45e83da8c6318c41ab89dc8f33347c2d88d208f07344c2d88d108ebb007c1ff80f28e672cb45c185b11701087e10f8cfc8dcb1b945ed472bac663e3a374c81521a11b6e2a98ae68daf0ff426341138cbe044a318c63116d91a6e34d8be08d2f34745c0943b1a2d19f634b8be08ae715cc33e46cf8d523e2c2bb8f8c8d5315cc2b88f8e8d3734642d88d168cfb1a9433e42c79e2a0b1c79c469797be143459646358c6a1b6a2f7c7af0bdd19063d7864103d2299a333c69329cd04660eb8119125d196e5e58bab053e2882320c7af0bde2bba29ec7390a7918b6010844f126d047686b811c8c3708647e0448989123a1a2f7c1f10bdd06960d2812e83831a7c0e045e5a76e2a9a2f1ce3701be39da2eac60d003d16de3b0822e88870084221826c8ad70ff426145699c5e090c80145499c72037c73c450f81be390a220c4410f6d0aee09a92c705751426144854a82c70abc0b141d38cbe005a0d1c1d303450c2618b830882f700940bd40b78d2e02da22ec17d08b90d861b091e48a0f14d440e44fb86fa15a227cc3631835137e1f38904874f083c1d3418d8afe06321a2c20d12a503fe32f80fe856b0ad41a243c780d615221cec39d078d137637c881282db144c0b6439b88e60e6a0d1c1c70345077e26981de89a3256454144bd971a142428744b7859e411c45b41cf839e075c4ec44b588a206540c98e3e8943386470f84871c1d11de48081b0819b03344c744519d463f440c88e5e8883039c0718dfa8577041c263411385760ae4089910a87cb086454142cf88820b3c1f28e84859f0b3c1668e9888833c8479a82d31d050ff638e872a87a73ca47ba82cf1e710f065b88cd70d521aac81542bf8bca3eea132c79d084a18ac1ed41178cd2045c03d41d996fe2dec2688aa880df014403741c39ff23ff43529000835b40a4352902482ff2ccc59a84cf166101360268322811f109c536893280f724bc474879c809b007c2c28601002a0c7c2dd81c30c2a0ffc1fc808f009a09c403d836527960bec83f817903b2094c2e0817f0abe07e4a4181ac83b300f42ea92e880f70c7c2c28373078200542dd8253007a01b4a1685d500a60ac400387ee809b070c30a801f07fe0fe404785850bd62ac4132803d00da0ef413b804d064e01ec33f92671e7a096c00a92e904be)) (q (ReplayFast.packedGroup 6 0x204c9ec8a748317136c0c5829b186a17b433a94e9167a4d3461493d9185909ce32494cf0b7a15b205ac0b5132108364a584cf177a2fcc09c8bc68297275c190411583c2078c0f289f481df27c40778e9908ea3df2077c47309163a3a005c07d001618e203eca0100e201a4035802b0c2609cc138800b0296177c10693e92a9601f42dd965511ee41fc83a80ef003e0b04a6383d324564bccb16803481df0ef4950937f094901f6139954b00e200ac30982710016052c2ef80ef0bf60b041de831f00d600ac106807d21aa4e8c8a8871d0e361c7c3168531088503be3798071236a01441e98035019603bcad592e7100503be10688c911b60a2c34a881d08b615aa005c00b01920f24077800b04e642ca077c02b001604540a580ef051618bc13882c1006a147c33f40ef801601c430a80c905261bcc10c827104be108408a82f315a63c82005c273001603ba0c7c0712ba9002e13980f30056002c2fd91b52a964fa413881150bbe0acc26b87eb26fe09b41a187250e360bdc8b1818e8567002c138814b059d002e13986150f5e007c07791b507f20834079806926c2120408a82710a3e002c0a582b30e4a1c6c393833d11fd0ace3d7801f04e618542ef80f301de01a408a82710a3e46d49f483f9029608341598343056a23dc00b831f0186483c01a867e856703bc00580f3041a09b4010883f12fe22cc3aa82b287072b8412c418fa5ce14720acc4b508a239940c78ea8822b09c40ac80c9070607d410682732c0e098403888c30e6204520acc5df131609cc138929e82970f2c2c182730bbe28040388069005609c410682c10bf60fe496092c5242e488417e800b2a9610e431c814b13520f84261414bac5a1c340ac814b1ed90f2e1e5861524a10f2e1388a0100e2091c2108da70c2a0f2c5d1828b0eaa227a1e5c6590cbe157c500807100d201ac117804f2ca90d6e4eb831e8583007c2fd416191d20e9204cc02b16be17ea03ec09912fd00d6160803506b601c403480b32a96002c0b0802b0bf62d7c1e583bd0aa608bc8a8807d0c850f2e1db83cd0e3a1c9434c83cb0192236a1e6c7f709890b060388247006a0d6c03580b32a96058416084ef077a4de42a9855527e613143948c3b08220c7a160c16100e201ac1ad8035058201a418f8269076e10e49ac80b32a964ec44bf8a85089e1a141e887b709363a6433a842a858309a443c403580e209a4059802b006a11fc9a3403581660f340b080b32a9601c4034803507a200ac03082c1098e2d7c12842c189921c74277940908720b021e8c4c30982168c1ec4035816601c41e6835b00d601a4aa581610056018401a80c923224544258843d098a2d6c3308017081500d605983d10872113c4bf8035087b1324160403580fa09a411880b32a9621342ba803487a308c4059954b09de1e2442683d1006b398c7ec8f971fde00d421e43cd8baa102a1adc07100d209a4059954b02c201843509655041e0f341ec8707278e2d7c2a9855f063a30ec31583bd06b518ae134820f08720b042bac79f2b650f3613480b32a96058435080712caa083c86b87a30cd2220c1adc40b003e005c1108a8282c30f440acc0b304d227cc1e6871903d64fa40ac877b0f9205841a4827f0c2a10ac950835b12f50586a27857482b30f34134887913e61c640f587e5027e01840b081592b4a10e43db45758f9e345a1e8c26913e60c5c9ac43cda1fa09a49ac89f300c21f9443c85b5079a437421c892b169e1364835926c879b09a49ac87e513e616d487e81fb00c225ec0f088890c7e0ebc34b43bf8fd60e9a12bc3ff003d076657f889b13ed052e06681d88283050439f87411981050668c8747198904ee66084331985033e7b885751e89030e315879d03ae072c21183cd0b360e943978427019e468c2a9855d0ac6169c2cd80c3131204ec1df813705fa157c2a9897504ae0e54944836d06be057c32d86850e6a04e433a8795251a225c0a581411d32047c598425792ea04dc2af85530e9a1d4c0af887d13c21a1433a84ed204504ee4e191a3026e1e541c78b1106be057c4ba81390cb5033e31584230b36468c315879d019e108c1e883a5084e04ec2d3859b0aba094c9748e2100da205c01e801e827718ac1d284230b4e166c09d8256852f29e4618829717c523267e085a702d106560ca8732918f08c403848b7908a214c2b948b387fa13b238ac7150c8922be24e84ef15ba01d2456c8c50dad216639393d50bc10a468ad829110b208ba2d2c5190b492136973884c834707440d1479592f2287a391d2f704d9147e24d807485771e5424d83bd0aa613bc0fa803b22c61c7439184eb115a147c15d47958d1e4d4a11ec23d0f2a493a44cce2100a217ea446c499163d2206b06857f0cba234a43fc12302d1069608481a490f7042c43d8d4290eb047c597486fa40a21c240ed22b02d22072386c70d097d21662de825890ab161c24c8bd4904b09244df48078b360fd2400c5c9225a011a3fdc043093648521f5c00107d6477400a803b0d1e119237fc40d26c919c62bc86708de7091c03846c3a0fe1e8c4a24285950629b414244e9864613a2357d42709b654aa341caad0dfd185e13486168c871e24b254617a25a01cc02344e9861a56942748f2c8bfb1b5c27545fb84a201c22fbc23100e208fa202d2d923e217da1bec5570aa6) (q (ReplayFast.packedGroup 6 0x1bb43518634833b48a43fa409797ca2f9c34d8ab9012e1dfc3994097804e0dac0578096804f2f945f3869b179e0a8c439830d29621ccc0ce8027000506765e78be712322f141f4843917b502c65f28be70d3602c45e7834f281a2ae2058c69b17ce06743998be301622ebc1b580bb053e289404bc42100e2025c27040b18d362f9c0ce8733048602c422c42438b9248a426c869b0a4a141c1218be7144a2f8c5f28bc503e20ddc360819d0e6600341c0850b251618dc31d882710721a8c29d4243a4521e64284819d0e6602ec12180711bed067628c81e710ee431c0ce4509992616c464844d99ce602ec1e78071295d09b618a826c88bb0084909868908ba0fda26bc4992391035e6d389690042035a136cb2d17ca28945f18bdd157251540f18a3a810f369c043826c899f0784a50448180221202262c36504be09e225ac365047912c618c963885c3096c38793fd04220b82253c5c501be0d445b743e781920f9c04a82191332098461d88c3101111fe23f83728903008425342418482242223fcda70c161d244878646852f08c414b82a5176111e61188071131111de01580f288eb010c9bf40c78c46031c652445b8a261afc3e3885f220d114e4b18542889f010c01f840a867f3a5c31d8e94847b097c19f81d110dd05c62c6823c822b04540b885e4887b0934224442d8176102a0a4c59d029110ae015806c88230ff449b43e1892a4c921eecaf900ca21d21e6c0df01ce39d21e5c0e70bc50f0e1e18193032239aa1e1c9d5200d0eb68e584ec87532d345064399885a509a1c0c78317bd0bfe17f82ad05a90dc632f820f0afe22e43424369811e4ad21a0c56d11961764381433d9b4e2062189c0130c590c166d3888e816b0e1405a42c18e96424a15ac74f20d10ace34e88148563190429a85ee80ab0154284429d8c0e1eba005c26900150546015815085372e3c41a408b83a2022a04dc35d01350a66264829881ff15fc07f428b87860eb213bc94304b109ce01c85da845b0da4332421f8df21772103c02308ed07ce18983a8822f083c08b41778c221c12063c59b1059003605d89648007000c00680c480fb000c00680b300f90316059818a801b000c05a82690a66228c1a481f3015e05dc1b88365198e320c06295b3164e331c641910304d202bc0bb80c50e32046c57581ed198e320c360826919861cdc0fa8cc5066e1b74006821f23ea3524096806111be581a062c0af079257548b181d7018e03140358b270e3a0e9c66296550272316a0f9c349016a2bac5b6822d198e0d9c641816b03e6491c8628829000602d457581e104d2330c30a80b3237256cc5c3863d0c7e03cc015903283e702d45b6800304d208b4663891f15d6330c45181f32b661d0c2868517197e32ec3648007198a0cdc139878118b648b465e82070d7a1c62139c00304d202d45b6822d198e07ccad980b30a1a32fc3649491124a13fa116c0b516da000c1348533114608b428c85130a3656cc65f8cbb079257548b180c7018a01ac38d88c308a6040a116c273000609a405a80b319861cdc36c8aeb16da078429988a3198a08b4ad9947f2baa075c0628061118609dc2718cbd198a2bac19b87e303bd09de36c8cbb09d6249c35086eb2ca909ce0018269016a2bac662822d0c7256ca116c3490611062e134822d04fd02d600182690316282405a95cf03d614cc93587cb105e09ccad9877f08f2576421c95d684e7000c13480b50316282493587c90ef6573c13995d709b20184aea4273800609a405a818b141249ac3e488672b9e19d418c95db03d609cc26484e30a460684936863b1a1109ce31c8002845b002c13b418b800609a445185330316576405a95cf0632576c11682730f921f2c3bd878706ae2c848398b6e84e7000c13488a30a66062caec80b52b9e0c64aed9566845b000c13480b50992307cad9944509b657320f9d1b90005062e0fa80af02ee0dc40d8417791da45fa03ec26904fe01f413b40b5958a0a74580400380064ba41168c470406331c00186d90fc643dc52f80b7198207c440883370dba1dfc5b680b518b61a4c182813d01ce590a05bc22d12824ba2001c22d25d209cc11692e903e6311c87b8311016e05dc53e83590cea0e641a0934d0f96204c53a882f08f229c400183091021000e22590f70a6a146494e8a0d14aa4f6409c871b0006291a0bbc20325d102de974829b016e080c61a40b785360c4497483590cea0d04368934d102630a4616860d25d202dc26d8810816f54fc59e8aad27b102d636c92e90fc202dc1a48003016a2ba205bd2e9016e1b046418365000602d630680b4816f43dc66083dd14be07c460c87350db24ba491b800d135632ec05b8cb90006187491e871b07be461205ac921055e0ac400a818b016a058a001c6d925d208b4623801505660cdc145834915d205dc44580028517297c66081f10db243dc3688cbb051626ac1ee9502851708b4974801505150ace1c090f725d208b4623801527f60acc188867506824d344098a750d421bbc3668002856708b4974801505360c4433a8359269a1b446168c290517550c001427392824fea0c5c22d25d21c743a792af05fa062c9fd8cc083174ba487b88110e9e1d2438d822d09b6062c66385ed16da05dc1b2921d04e5062e40890f709b6062c53e86030cea53a41a0934d14e2) (ReplayFast.packedGroup 6 0x1c1a101c03f04d20054014810d07a224dc27e8856829b00fc3068269002a006402e838d0d6d01fe01f85bf1682092c2de81a3007e09a400a8513040601fc0418459029a0a42101c513118a0e9c014819d20f6043421a80d507a1070670b8f491f063d5c024843f0ed1051612485bd0c1a0e341b88145063e06363a883d6828b0bec61281c9075900768e3801d09d9022e0e0860d011609fc01c82790b7a051424893e1258a09a400a857f155a10042f3818d1f82188c1a284430775022e107826f04d241e401c81c10c1a16f40a28491258a15fc62380bb040620c4045417b94ba3882045cb8f155a09a400a817b00521a145f58373046e014c04590f282f705ec1b9422b8c1a102a107c60d258a102a0e0d2c5011215fc30b4145828a1b6c8b341458d0e183427782b528060e342de8269002a15fc284834f0cba114c0e485fc81df03bc34341338af6280a06bc2351cf9001e059818b097a197c19980d70d0215fc00381bd05e20bac0ed86f90dea0d241b3836d057a006c29281330f5a1a3c7968255061904cea0b87ad0289035e00381bd05e20bac19981db0cbe1be437d86f5069204cc06b8269282e137487e836706da0af400d8525028b09a406c85fb04aa091418688f30ecd04ce32f8144800f0ccc37d865f000e035c099814583821a22099c6fb01ae051432f94830d02118409983670cbe0af401085b1081107060ed836726ea128a003c3330df2197c37a800703820d9c39482bd0036043c115836d103507060ed86f9282e197c10780c911c613a40fd83630a35001e37c865f0df61bd4107846b05ce001c1b384df03821234471845d08761ad2235c26909ba531c003433383b641d41b3907e83b71be425e846b22c6168c37c846b22c609a425e86f50cbe083cb0684d711d213b4277927d0a164fcc0ed870716be0e2419944d78d0213ba235c6fb08d512f61b392da88d7035c0a2840a88bb197c15e85a108b9035e32f8367057a004c26b86f90a7e035c32f8367057211ac0de82f10b0e1be437a820f0f2e14bc25e85bb0b8a176446683ef0a29176612a893513c1171632f8367057211ac0de82f10df21bd429784bd0b8a0ae483f907504aa24d443e836d061a3f922e2c65f06ce0ae423581bd05e21be437a852f097a17ea06bc65f06ce0ae423581bd05e2161c37c86f5041e1e5c2dd925b09be035c1b685c488d7197c1b382bd0042168423545c5813a080225ec5bb0b0e1be437a84bc8b77197c1b385870df21bd410788d3037a0ae434f82f1041e234c29782bd0c8e171c347824e89fb0ff41f783d088d7161c0a2820f11d21784203414586ce0512115c7610455051692d865f057a0db413782b9028a006ca41820f09fa161c1fd809d0fe606f4474846b0402138227ec65f057a09bc1b684010df2168401084fd0cbe0af401085a10b7617142f09159026d171632f82b9037a0bc414781368b77197c15c85a1057a008437c86f50b76000a22ec02107ee155422e45bb812a12342f0852e8b63197c107840b0bc2161c47445a984d20054469446b850211ac31445a389da1a840de45758fa64ffa2b5c7d3257503763e980dc8a871f4c3b245238fa620e20dec6f90dea06f226cc68f05790bde1d382f6898f18341f144a9ab3212a207ac0e104a5032e07980f5019600d2259c7e7033507e60fc914288cb124496944399c9a382c06f8f231e4a501c79944378b0209621f0c1e302d90f5e6238ba48777014c23242238d0e08865a78e98836b0d4432640ef8e92148a04ec0ef013a0f8430a874b0a7e150c24c81b503921a2421c885509ae13ac203800f098e10dc9e341218002014412840ef8242119c04e90550026482c3a580ef0c2a424c9d3846281df119c03a80ee839b5224128415382a625b2090c615039a0484a3b8ad30e961bf438288f5063e1e4a0e6d20b00ea126c60b412182421d2c04e91b9002a07342ce94770dfa1b1489385430392072c40d88db000504863a586fd158251dc90586cb013a46e400a81cd0d8e4e9c8938a070772048423a907f09b21294010801b09c608842d483d70a863f040e5826507f623ea110c2250005048600a812100420bdc4eb8221064504861118002813b0edc90580750c1e161ca3b85810c0a4e9c1dd83b72372000c04e84b300d90276a4e856b024202740928e988ad752745358677024114f63f885f48683369c1a043719b4e0dc2148cda7052114ee6d3877480cf369c03345319b4e1c3219ccda7067114be6d388328a4b369c3cd42e99b4e0ba2246cda7091908b66d3822c8a47369c45f421f9b4e087a02dcda700b5147e6d388f88a3b369c332451b9b4e26d226ecda709b9145e6d3880e8a27369c470450b9b4e22f2284cda71171141e6d388b489c3369c45844639b4e118a26ccda7115112f66d388a488b3369c45044399b4e227a21acda711390fa66d388948703369c448434f9b4e2192121cda70c9d07766d38730837b369c377419d9b4e0772058cbed0869025e25e8d4b037a351428c8d40804f2f8c0138097144a02c40ce8bc48163090c34d8097144a07c44f0802717ce02c4048834f10e614f21a7cbe50d3620a442f86c117c60dac33a834f06a643d21a7c50b0a5e2f7a121c09713c228940138be517c62f9c34d85070a4a1ccc4308877104e20a442f819d178a0ddc36083552556))))) (q (q (q (ReplayFast.packedGroup 6 0x13b470a84ad25e10126306808d001e002401786e904623e3c70e848700924c1c7b9402f92820024007808d1c3218347c386e90c66007600e8f59005b00c41d886710fa215343ac948f25950076004808d1c3200c43068f870c660f5c7b7875101ce103c001840d168d004613480150926043400884ee801318340078f4d001e02344a0801d005e13bc2768467092612b43198f4b1c1e3d3c7a388a70ca6211c42788050ee2111c00480fb005a4e4c727402f805e16fc2de800f0c1a10048908269002a00741f18941011a3d2c70784891e9e3d1437080e709522a2a017c60d001e0074374808d046218cc01788510f4a383c7808f4501ce02a415482831dcd02a6007801d1e9e3a1c2df8b4105a23c8a017d0810bea3ecc3708fb0803b0074343849d001e16fc5c78f111d0e003c16181451e4500763a483d680231d3c0ce400f803a01040088269002a0fec42b892f01f6031c25685bf17aa123c233888d0c1a003c7c386331eca3de47c485cf0ca6111c2bb880d0be50076008860d00390046008800f229a023426485bf0c1a16f413480150b5602a44468bd507f60f8c247839f07f608c43198e191ede250407380e516be3a4c7b2802f1eb1039670c8f6f01ce0f5c3a8824f05fa09a449c93d705da1afc39d837504d218cc7b28f791de63e2410286e3106e42c42c9858f0aea2a6a054c60d0b7e16f45568c4712820f5c3a8840704f644849ae800301ca123c05440e589de140c1dc817d0481004e2df8269002a0ce43a492dc8023003c3068f86801f18340098117001e039c7b9400f829a1b842df801117aa123c1fd860d155a13fc0078269002a19b41f185ab1a42039405d81c481cb132490791c709c6331c5c28b051a1a064c3e04011829a003c245860d04d2005433683e3022e004c1e686e10022123c68140a988ae1392008c14d0c1a004c08b83cd0dc2101c054800f0c6600442fa8847100a11ec27881888023045c0838012801f045c009914d001e123c58f8010801f18341348015029a19b41f18117002645342df85bd0c6616ac007846702120fec1cf80e701ca0f5c7678ed51d8a1d443a786e1114e13cc66e8d61108e35941888a8f12bd042608b8013229a0046073850e801f16fc3068b1f20aa003c008810903a9053608b80130b7e080c58f9055001e0044107814d034907560ea864a841f02341e542038026045c24c9428822f453404685bf0c1a09a400a811707c6080c5ea83fb091e387470f8e150ca61b84134863307ae229c3a788470fba2014107931f1c21083e7008dff0dfe24e2101c08d0c1a387404681171be2004c8a6820f040637f2107c0e31c6d080e319808d1be206448a6903709161b842bb88a7080a213c3b8882125be148470884f11c0e02a49ae41dd8a521db496f41a5821203ba08bc4990349040e71b86e11c69035608b836e803b02a4203401387ae18341348015034a12641f180130b7e16f409781a507721264009914d0c1a101c00e80a987e2035200ec74f0e3e1c6c38e860d04d200541f185bf0b7a07740548103022e0dbc9e5801c8153006400d827b048202a20eec60d0e361c742df85bd221e2d1c00c80a904f506960d281d58e9e13ba0d2c013163e16fc82a800f00222e94084c60d0c464f1c20385e1148613aa009c5bf0c1a16f41348015091e2c7c82a8013029a0f8c08481a5188e06720d2c5bf0c1a16f413480150e9e101c272809707e6115c2b6419d845a14742318931097207520a6c5bf091e415400985bd04d200542dc888125ba197425c8749037a0d02097c269002a0fec1eb839f0e9e045c05d836e822f169454b850d153904268e384ee820f037c72b40d58c1a0ad406a848f09dd0356306810701aa09ea083c60d20d21d242eb40d58c1a41a43a882b5155a0e348a6808d0b7e16f413481071f82186c06a816922f6109c1088b41287e4484335821315a637cc08481b306920c1a084c33b04020672083c60d0b7e16f4556838d080e02a689085e711f619aa046c60d071a022c125824d0b7e09a400a9079011a00e40a8894109de13b40bd8493089a234c4188ad321461e4a046c60d04d20e342df808d09da08ac9b08a5d27a1023630682b51081020e01d92410a7604ba03fc5cd263900a603f89a1005216fc5a0824b0c1a08c4041843916be0ad43c48f2c810716fc5a0807f011a020c569408d904601d2041c219000501fe08380290b7e2d04125860d0b7a09ec118827f080e023489085e700fe10e402181a50d6221ec054407fa45601fc04140a984d2005490b80570fde41a40544107805216fc5a0824b0c1a16f413d825b066e2c4c1a488230ff209a4588835f00fe180c87e8df9020e1bdc33c891d050e146448a830915bd041e9e081c71626208c3fc8269002a08644d68931038a152203fc07f10464f041af81c903961fac2958aa311b61c8a041c269002a48ac5af805d0c4601fc97389cd04c6097c1fe847e80ff41d4472907a805302ec295807f245602ec2df8b41049618342de823101062e9c87e802907f60702014c269007e00540148107045e042414881cb2782255a084c269051209bc08b81dc820f00fc134801500520424083821905ee1c743f9906904de138408bcb130401020e010939280ff00fc2df8b41049601fc0e481cb029a080c04180850522435c83a907b022e) (ReplayFast.packedGroup 6 0xf41fd88e9064e05ec2528455089a24bc132417b87f60c9c394803d092e25f40bd810b0b3e09ca076c0cd018605640c4803d0046123c1db83fb12fa0c9c038806d01d703b405280ea819b056401e83fb064e0332061c159006600f401192c5242e48842c383fb0232030c971817b0e5206920bdc937014a05ea0d2c0230ed624dc2088161a3e62faa0acc03304fd03361d2806c806700cc1fc83ff007a0c9c0c5806c814f0c9c027806d074a58b40b08aa30b3d00ce30686150b0a00f400080331e72064c9078639033a013c02880230bf60a6c02640338312119c1ff83f90936123c019818b02b100ce7428ffb1cd23fd40668ff70066029a0acc18909362ac424792c50002180430683f907fe161401e8023032649fc08493d1009a013c02889c315a63f4c7e88fcd02b23f2431f8414833b18e49e84193806a4ad20c8c03d01c241e40db41198a2a109432e865f0231062601e92bf03124de45da864903220fec13f41919d0a101c05d854e831301d40388189007a4f8a0c4c02311da4a82045c08b0b9106167428f2105863c3a082cb67020905362c0814c83031604021802b07d505f62bf8b0c82a308c4a5782390acd053e046868b013a13ba0a6c59b012d052623c8369295d05162be8096826729ec68e82a7198903ae46180eb0a6d01fe343807e825f0c9c9e8412d982a0ae2095c59d0247160404b41178aba155404b4111a3be0f9a086c3e9012d042628089d309fd041e174851a81f715f412c40ef82d2053a072c5812c16461c2e040c79222108a020c04100020c9c21540a9857601d200cc019000a42a43a889968033001485487510e9e1c74312826901524554063801907721e2200cc0e50032272a072c071002a1adc29680d5861a172a063d0a9000a02a48aa874f0e3a1894134801527b6010455f40a9800a01c402380c721521c743a7859d01524134091825f0fbd031e00290a90e3a1d3c03880470b3a03f4054c98321f9029e08081dc814300cc0c881dc812f170400285c6811b0fd4002916680ff19ec74c407d8a861e3a033c14900360af202dc0d71bf9012609281291551004e306801280730bf44118336805f276caf14029a04e1b8c814401d83ea06bc01180a1036604b41034013800a1922008c00b22e1003e5ee806514e500268a4857f0e92019c0c040058c1a003c205818d001e00243068269002a268424f8043098e311c13f827b000a090412f812b06e50016007860d04f609a400a80091342127c26385bf000a2e9c0218497031a16f4008820109ee14ac9bf82430ada152c3f7906880231834007827f04f60d949798406801f063413480bb0012003c347952e801f09a405d80a7001200fc00280290c1a0054127838d063e4dfc4eb4009802600741dc83d70ea218341c68aad128216fc2de800504d2005400490fd0626003c226844b022215b40db88c500220fec05d85e90402099c0c2805a8013004c00e83b90c1a0e34623800504d2005400483fb005e1e740638313125d00be002801d00123dfc3068f831eda0f5c3a48013128216fc2de8269000224e470b86e101ce3e1424a812e8013001474880130b7e16f4306826918e23964004827b080e3dfc9ae91210322550c5064009800a3a4472c803318e218347c183d70e922ab40098941188e16fc2de8269002a103435e87e91ec60fbc1f880090ada4f2c551887f2bc500761eb8749002616fc002959c802716fc00e8bd500260f5c3a4860d12821e2400280bb08020fb4016c0971efd007600983d70ea225043c48005003a4efc1258fc100f900761eb87510e9225043c485ab04d200744fc8a8915160684530401d87ae1d443a4894104d216ac3c482b114be29dc4fb8a7b14fa0c643394013928209a41eb875105621d243c485bd000a004c1ea801d005a00049df8a5f14e629c453b89f714f629f43488319110d00b62de801307aa25043c480050c1a08c40e0860d07ae1d441c689410f1200140448f2d00fa4704569401d87ae1d444a087890b7e0014306826904622f540e090790112092c01c815112ad004e1eb87510c1a0e344a08789188e16fc2de800504d20054a888013003a2f54016856d014e02e435b8a3707e6100200ec38d2a221e2400e802d8cd21b4a00ec269002a15b413d826300f900465d390fd071a0ee4007844d080e448413d400f84d20054a88893707e2544426181d710ad002663880d51efd0016007822b009200b40028009011a16f413480150c6600dc62380ef08ce01fc00285bf005a00bc62380ef08ce02340048037009215e411886330a2e2e3c3a8846f003a0ecc4e887db0faa1e9442585f50dce02a4073801080ff01fc14a40a9811a381c1378e0c809300b400285bf0c1a00bc7998e9705860b3478e8f4103b62e3a017c145000900760468e19001215e43198941003900b645780058c1a02340078009005e1ba40028f8f1c3a121c01883b30fb61e9411886331ee60f5c073875100230aa41408002800b18cc306800f001200bc00889410dd20014018802d0faa212c84085f5114e3c2c3738f4304de102a016c3b30266119c23884e71eb900164a086330c1a02340078009005e311c37485bf0b7a0012008c9410c661834046800f001200bc62386e90b7e16f4024802d000b387c25088a7108e213c40287d907660ed40028dfd0022)) (q (ReplayFast.packedGroup 6 0xe440e481cb0e3a0acc065896d0b4e0be4180405180e2172402882710bee45644398721112d026600b80f90c1a062495a80710b9201444c683c0802f00b407c860d03124ad48698015002e01c402883c10cba1964a88806da1fa3db2028c23f17c900b604c8051019a0644128827506be2bcc30986150c1a03e4201806d07da4e8c041959d0f1200b2036cb5f03263db438b822680a30264066819104a201449a3827504e22bcc30986150c1a03e41fc83bd007a029c5af819300da50249f488bb0e3a1c6c28281b701f50646066860d182a0264015806906be1a3c04182bd00f5033630986010c1a0264011838f03920334034824b182a270c25b40cd87221c6c38e838f038e108457986150c1a026407c80cd07f203840c8850505ea4ad407dc1c5203d033621080990c2618542fd805124823024167409981f618341c14069800a158202fc6190e8648f202dc03b24290026306800500124384191400984f209fc0da811725f22ab400480bb00760332004c009000a2fb48a481b504d2017c53680710cfe0c8c3a891e920d210bc02d809905a650ac301405f801200145f6914900be2d041be88fe80bf09fc0da800500be120c19180690c95017e13c827f036a045c97c8005017206bc3a8839500e20c840e481cb00be23da004c00517da0022086c27f021a09e2004c60b04d200540048682821b045c0868b410d963f0497c41b5835e189400287511076270461041af800a0c8a0d2c6f50219020e3478082834708345f2419d853e0852020c3fb0081062e14689b3051d06262108071235505ee2cd814482cb09a4a23416383da14e486381b482135094794407b8f26042403d4161811a26342cc85970379028e124835a80430084051415989ba00ca029c35100a505561858984829f12640a7414783d612c2012c0250625031613480c48137061c04d41158046058a084c2c505a23a0203dce991e3e0b0c3c94049802a4ad41f68049076e184c200404987da2d9c59f807b077202e42014027a1c20e5c007cbe5021200d408a800f06da01245f380270cea138c136411587164a22084c2fd06da0dac07c8114801f01c42e4800f1c3501de295803b077d003e03b8ab917ca04240a381e9001d051e01a8a24821300d44f082fd17c21abc33a836d17cd003e01a8be317ca1cf417e836d06d601245f3945509c619d497f800e80ef132401a82fd06d60db403b8aa9160a448ca9f920f15fd01de01a836b06da01949078602809301c41b5836d021201dc01a8147042e01241ee414780ea088a084c0750d0e1b943998129044101de03a8687006a172471d8e0300ee2bd206ac247006a4ff4001403f81e64fa41e3403b808600ec2ea844e807700ec01f810901aa2bcc5888397028e08fc079815902aa059413f415993c2471421741558bd600ec0a3823f01aa0e5c5888af30212283a06ac03b007e03cc0848147047e03545124147808600ec084803f081615f440041219a3e29f414f8c34822b21cc40f41098076096412780050b3a2cec22740f790163d12076c07524b6303a075c35f06da2472065d0fd09da3cb2062c6250c46534a057d49d000502ae4c6808c8133383411a8ee480d31c7ca09403583f601a4059803480d3032c06280af01324ec4034831d10d234645bf86790fda047c1ae835f1a1e062c74283c501564dfa065c0992762032c8708d1a8197032c05793b1170a4ec4636835f2762325406293b105fa1b7c690941f023e04f434982ad29fe133a057c36b015d03360d1937f0685031604c80c501970c740c740c58166062c1af93b110d2212204cd3b10132031419280b303160dac48e831d028d0316062835f06d62d92057c0af031502669d8809901960d7c06240cb95be32543bf8c92813314d49d881fb00d20c7404c80c38166032a04cc53528e21b7a034c0b3028d014e0b58d4c806b21a40654033982a4522000c00102b1007683090868003062400e849f258a030c011800100e203dc0ce80eb006a0b1a000c03300a600742c392c50186000401e80230c921bcc0278f39019a49fc60b829a803b026400e8159017648ca00ec189013201c4034801d0066008c3f5833d04fd026604c80ed0cfe030c31c803481db026402980c3000200cc01e8061004603b48708649176a19fc49f9267048e14fc83c80e101021c7435b8cc313de049c60e40ed81860004019867f019b192495a409980a60bf406180010066062403080cd01da192404c40ed9e7243842718705091e1324805864924ce09fc05d809107f604540848967198611143e587871602149c09381bf172e43fc6a940cd806647ea04cd2b51e71014e061800100a6073403940538312014c962849b0046026403880eb057d026606680c300a6062404c848f0066458c38d93e90a064d7413e40cd8066101a04cc18900a6126c96280c3006a3a1480082d11f95014e0c48053093e030c00084f5019a014404c823b17c90336029803300e2490413f80330046311419e409981860482029c03d019a014c04c806c819b030c00080cd01322262066cf3b031206cc01980c300020b3c2c3849501da3a14331845107861aac0668e848133030c16785870312125401982690c72064c04c80ed21fa3fe2076c023097e0584298409981860262066c1551605030e0c4802302b2030c06680ed076e) (q (ReplayFast.packedGroup 6 0x4efc4de89ec805f012c0208083122611dc00a80ab04e20204056849f180e03b401740ada29a010c0568ba710e502b609b810915e64dfa040d14d00860064040848113760e8c43e40ab88ee45342c0804304f618345f1921705b60332041cc130352301c08440418096020c020824e810711dc041824f009745347b6804b1226053421e95d5000a00548a68581022e14c487e808101f24ba2025cbed008616048a680ab1226053425f843d2baa02b400b85a9009502b600a80ab0ab60c8c1af836d06d603e49b980ad02be28a432d8f6d28e205fa056c48113ae068c7b640ab802e16641c685c2814b3d144638150814700ec1d340a195d6559c5544097922a3462046cb81141a0a9c5b6408b8b3a0512037cad3012a01ba042c25f0da901be1e08ad880cf05340708276804715fc04b898d00ce166c03780230abe25b406981d7039605a428a8b41002e436c18f928d124a043413c80b9022a03ba033c067011602142bf809700de166c2cc8017000e4ad413f8c4501720d1a045c0892ba90216037857f012e263436d8b41002e001c3a580f923de418c18f81c9251a027463d406f82b215fc00283230716069405540698076090a003c06f00d200140a7840b080202140458117000e0fdc04684dd0659023e661843114bd001e0378005000e00540458c15100e15fc0a9874b0065023603780050065022e2d584c9000e01bc0028069100e053c046857f2a3a16642ce84ef093a022c04780a11a2e33c453b829f003e30ba050c66d014229bc7e080030ef2283405185ff10d620bc242841714e9028e3498691148e49f453940a18cda0284679801f00061de45c080a30d261a44634927d1a11028e2ff886b105e121420b8d10814307c43368b37053e10cc415864510ce1a4c34886b305fa028400f922f18c10286615927d1809023e67a8d1d14f6007cae8408b88ca01bc0028807000e045c0a78069099215fc33685ab081a102c20083df010a0fdca71808b1a3a29ec02f8d188117103495a85b5011e022c0f887152479023e2da80151a2e29dc0478b73119d023e047878481170284322808b03ce10b450b40a1802a199c047c0b91159022e39f86ad0c8a21ac0dd847c80df053c037808b0afe023408b85c91002005c4c685970b32224c205920925f101be037808b0afe2004058821f00fb005c13c406f811615fc24c85c91002019e0b08008800f001c134802b02f9001e003826900ce005c2bf81610046102c05680a500de47cc03e8ec1029501f601191f9014501be1348032800f001c074406789322b8a02bc101014100c6018806f06da0924191403180de16042be86d900fa015c125806704de382c7918f330062271c82140678b0215f420540578b92015c2be855724120e34033918c80fb01bc1b6833680df15f438240578afa0d9c382404f82d60ddc18d80650e6a078c348813f09a6462c5b48b3903be01f43bb85ad0b5e19bc05e80c10f7215ac1ce85d3239d01360b5830f03ca0d5c09e82ad05c60e1c384870b099a014a024c68f2939005e3068016805b489c113401f843a3f0200bc02d26ee00b400f84950932012400b808f00de015c14c831f20ea12647b6921700d2160c00a92b507f20ee408c922b04a5012600f802d011e00542c180570c2a00f41238017009e0a6a022c2091e2900b6047804d002f01bc00b84ef005a126c00f402d805a023c0378045256a00542be804907f2007a016c02d011e01bc02292b500ae005c27784ed016e007c138848f07f2456413b8166805b007c047806f008a005c27780b707fe06cc30a802c808b01bc00b84ef053a007c24c875f008a09c433f4045802e023c12b829d003e015c03784ef07720fe42478601063a13b405b8015039e011436b819b04a502de028808f20f2005403784ed09de0a7400f83b901c24d8430088ac811f095c00580f301aa015a037c06f00ae002c06a95d480df01bc02b8583003e185490792170466175c2a0853f0d0e2e3c18f81c70e3e0ee44838241016d01be907804c80af0c8c907860d003e039431380fb018e183400f8057011e095c03780e5053a1d7c30a94af009a03d47b74103845221f207dc07101ca183402b808f10da2f8c0638a25054e2f3c14e8257003e1854220875f01eb1e2c43040e58c1a031c02882a2819b014441e408f8c1a172202bc29d018e175430683f9256a2784047805708f1031e13480710eb9029e33a8be480ff1b6403f409986ce21c2036c1031c65015e47380c680a3183400b4049982a05ec28a40178c2a01242ea8016809301240fb801707fe0d84944878b06d61c7c01d81b1040e05d44e793048093005c2ea83f904ae00d407c804900e217240a489e1001e21cc7fc90211cde065480f4049802e17541fc86130c0200d400a80f9009201a40bd80e5256a01b4298811d00a1012600b85d50c26180401a80f900924ad402b8b5f01e9015e01a801500da14c408e871300a3015ca5f4049802e17541fc8035084e06ac0978276805b012430181c50881005e30a802d0132005c07c860d2746029c028838e814f026400b93a30c1a03e402883910e3e072c0e48099002e4e8c00a86010c26183486980f90852029c23c829313862f8c5f288730f2a2ad41858f2c814f29b4826922b09a241d204cc02d013218349d185630abe154c07c8051071e) (ReplayFast.packedGroup 6 0xf607590e0805f00a4012802114ee319c68c8c8f007a00ba014c021130e0c741cb8028807348a401440258042527c4c392290049008600f8535256a00844c3922900722c045818ad515be18241568b0524b62c441b68aa9002e0d445da812d1f7d00e60109229130e007c29a92b5007201046358c69148e136c18b9427105620a43bd90c5008631b492d84a716a5010ea13882910be20ac433831709b60d4c33a87910c761aba020c01f0a6a4ad40108987245200e409e83030a220ab453d803f1706496c1b58af325121b7c38f868d06a6273c7df80a30ef100fe08f835101b900e6649851118ad007e00f8021244e186c01e8039004900f692d918f0cf100e69078a7718ce323c68c802f83fe2dfa016cc6d03fe3252012caff160651dc328401f8042456412d8fc10422489c30d8535003e2b540ec8adf055a00bc58192ad00721ec455487bb06a22e7a00fc0211f820844913861b004a007c523855114f5007e010861b244e3f0410880250a6a4564131801f0c5e0054219802f002e092401c802d075e0db43a6815d038e072428380b9048200f403a82950e0900f647f87ff052a1e24a204039802e246a017cb1115e6089a012ca7918d2324409e8303055a0b7c3da877d1a3a1d5ca544021a93e00bc090925b162251dc0128017063a00a401c8d1d14f231a401e81ff0cda13e401040398072291c3c08a7a80730a7c2198c330a223012017d49f0db200bc014918f21c20e5c012834906be0bf418e811f004200ac06e813d180a0a7c634402fa93e00e418e802f06d632bc33a803d007e301414f8a46807f136c33a873903da289c3e6403d94f231a428880e702a900be29a86d9005e527a01cd49f0a6a1b64579802f804a1dfcae986028057291c53d8a55027229f2014cd17146629da012ca0d17020a7c59e40219922295414f8c10803b2bac58082a713ed000605980f3004200047a2803d003a005c9bc83f91d1a119c72a8f6f1ebe015c7b59221042500767b98f6f00420004052802b280a395406c8e8d110a1dcc428876f0eb600ac7b8857100390086aea88c72baa01c403580b300560eac0148021002e00d412386b5149216540014021805602cc0148071075617ec9a380210b4e009413d81d309650096059802480530eac06780d91caa3dc47a98a530b163c14209800b2809008605983ab01ee00845af9103042601dc25980258016102a010cf751ee23ca47a986a70975003e1b982f31d090016317919c80033d14052800f0002126c01740018042009490b80170002119c24b8f39000a00a401c8fa91f423e9c7d28f9f0d4a15dc329857310b621743ad884b0c7617c201cd217002e000423384971e7200a400287050c9200e4815837b205900e60148f711eda163435486a51ed6501432988b70b65001690b80250072000424b80170e0a022400295d51eda053449e8eed1ea63dac2578a7d033a347a000c025242e010c4d090550ade155c01f80011c5a070c7cd8ffd02e20b7482382c8807f010c7b6803f008248543c487ad01f24f4c0cb813118820a2a01fd2171342010c7b68017007d010604e8788807f1c140d680791a0613542348d1b03f2150201cc03f10e63db2014c0790051009601c802f0042005c012812b0c91009600b803f092e20945f18025288100fe07c83228073008400b827f00724f4c90b906f059100e6010802f0492005c9be92172baa125c021827f04f20fec0c181ab00aa00e43d38763059100e605d82010006086c182402fa42e016c1644021a42e0f4a007cf45014a00bc0078f6d0042453424d804326f202a43248259280a2f8a010c04326fa008424d807526a606a41c08a2301e600e404080548073005c13d40219eda003e01084c9001e485c09583c0801f244c9be812b002e192401c800f064500e6264803901f202ba01cc4c921fa0a6483a838906be0ebc1b58226804b13240814021804a244c01f8039008601042648be52baa0924324802101f20112020c039007e0094264804117ca57540a68649008a0e2407c806724520ebc04b404593fe2b62020c0430072010410581a9034e2f340788e131caa037c53d4041899201d49e98788804b00e40128be5086e4b0a012c0410b4e017424b849f007e00e4264820b0086060c1ed83d9160610740228d21224e0094255404580da055c4a34041892e13240218be5004203e431c8ba702650086264820b0e2e43f401084bf09821c74392872900b209042db403f8072005c045825917c900e602281811ee2060401c85eb0c76192468e4039a6fa13243368be504163dcc79481810212042c421847500720fe4138803f00a201ba017c0a51e8a00bc02084c9242e012c01780831f4a485c7d486a512263e7c23689131f3e194c00b8fa7005e3e947d193890c76151a041c04512263dac329846d01563dcc04186a5242e1aa42c6802f280a16cc4228f6f10a64e22055d217099200bc00b804a810700bc7b8404b878209445f240419e8a0104022d2171ee901067a280a50082244c00b866d005e010c02580451eda126c03a8135030e0e0478a86551ee23bb47b58f730d9e3dbc2c683a108e61b841cd8f5f010613c405583931e0902ae040935c81074ed432b4081883e0d9407740419e8a0104025c7fb1ed901063368108805f012c8a680410892020c0178f2d08ee)))) (q (q (ReplayFast.packedGroup 6 0x29dc9148a5522b24ad4a38400d802a330c00f8be3052e48a4648800d22b2006c68f8029072e2bcc68b92b528e22e02014cd1d0e6a2f8c53c899d00fa0dac5c0813903c631a42ac8cff1602013c3bf87ed1a12345c04f8d1080372c441b6807c801b0054661801f17c60a5c9148c910b9211e468e8a7904b6098446b801b001a347c92d9477170216d468b8b01288a0c840b182ef09f6296a006c0151986007c5f18297245232441a980151986007c5f182972452324412d8d1d14f200343de87bf0ef620bc01480e300662e04a388d1701f22c0426481f2801b473c8cb8b81001a3442014c0151986007c5f182972452324468e882f0f0e00ac0198029170100ce8c78d17284e2c02015c0151986007c5f182972452324453c802917020dac03880bb033d00a60b59287241e345a00dc39716222bcc68b8d1f17020d540b591cf28e21efc07180be802b0e1415180b50036005410c802b04be00a4146828f069207448e8402b816a0e1415180150432006c15381330056347c0198c251a122a34269801c80670e140998311003607bc153802b1a3e00e41a596390f8a1ee405a82a3002a0864240861b055641fc02590ab06562e04688825b02f22164147402b870a006c01c80b50546005410c82a702660c44aed925b011a00740b5811f0de256f468480df184a2c8483f84c920e9005600d82a703de0e140998311054608c405a828118d200ac01c834b055a04e4b1c8d1f0f921f1492d80450f661ee404692ad2b5a2e7c00a821504b603f47de402b80360a9c05a8029007a0d6468f401b870a04cc18895db016a00ec015803d14fa0d6400d84b5010a023453a845b2acd006e1c28133016a00ec015803d14fa19d41ac825f2bb6428c00d8017098a0cc413c808d01220cd40f2816d046e29d200dc385026600ec85180b505460c44015803d14fa291c349801b1d0600cc9fc8365011a079409486bb140e1324252403380660124b18403da5260d9c36581c703a208f48eb837f0e0100ae1c2813300760c44015925b007900ee1c282a3016a0864012809507ca093c12f8a7300c229541a581270039006e01d811b070a0a8c05a8ad30036013415386b90e4e291c120810b00a20e140998693054e576c05a83752ace1f243e287ab0a46010430c8a55244e29ba026d5db070a04cc01d811b016a2b4c00d82a7148e0134155810b1a861ea412f861f051a02341089567256e1cb2026ca47070a2b4c05a804d00a3283492d84b500550136aed8385026602d40f295670f921eac0208a55010a026453a8a3114f901061ab82fe80370e145698133023602d453c8c6903de010400d80292c7200e43e482ad0f560b52020ca79007602d400a810b1a862e043d491d480370d241a5823d1921005615582a728d631a4aed8385026602d400a90a306ae559c01487c900720ae415b87b302d656b42af85650aae006c08780411a120f6436b404b85560d340b592950f721f141c2926b003900a61c2804b00520232025c0b506ca475425a826b01a2028c91c4029abb60e1409980b504be03f415182a703de0c44ab387c90f8e1ecc42f8029012a31a40258d1f10c61b2c1b3871f0132044c380404b8d260c4433a86bb04ba13246888085055604740a18d088053576c1c281330622559c3e487ab030e0a9c05a80170b12347c265867501220f846888085055600a416c4025802e0bf453c804d00060a8c52f82190e8a0094099801d14aa16242628a7d287a023422286750096047c756404d803e28942e48479052e08949148a55009a0d4c1a88a7d24b62832026c01f144a0a5c9148a5514f229ec39e85c913ee0bf4026805128ee463c53e8a0d0cea1b040f0811f08be4bfc538947914e5014653d89f7003e2894038801714ee136c0288a0d0c06047c1b6874d1d0a05dc457856880a3496c1b58a7d2016010a026c16b02de28340068a74804b29e417e8385016a1d141a582a30432186c5378133003a051c3e487cb0f8a1eac41787b9073229dc025802502d6283492d8a7d0cea0b5a025c1eb0556309453984d30d22056c165932a804b005c19490ab252a096c53a8a7d051e0094b0682c0808b496c00f80170026000c2c482fd007b00f404640419f824564108825b250a1cb201ec01d005f00bc01c803f027a27f462d403999060a9c648402f948e297c0268a54805b496c00f8013000604cc01e82fd002e1624123824d0c620094016825b005e00e472a403da4b6007c0098003007a094460a86150b1218c402084dd01fe0612020c6150b12136403d403d803e004c92d808d0006086456980291d0500e600186150b12496c04686d9007a29e46618c910072078c049963902d60f7c3e287b9065e0ca48cb86b90556344429e84ff0e564884204403d8c2a496c0468029067d00e653c8cc319e632440f180db2c7205ac3e587c50f861ee43888418805f4ad404e840a805b009492d82532466007c00180130c2a1624318826f1d0a0234014c11f0039009600f80030c2a09ec14680d10043007c71080ae803f063400f927f0042009401c835f21c100960148025003e00bc870836b007a07840208c931922315c52a895512a2321ca3b873d0d2600b430c8379027a54540318c8928f2322a020d0e106d600f40f0839705fa51dc015803f18ca04f46358c6918da1cf42ac947918c5) (ReplayFast.packedGroup 5 0x45c08380871c1217e41d480d7023e4c2c4554015802e0034009800700e61f5c31982790712006403486491062008c310832117da048c08380148037003400980070fae2f9ca2a80a71d31006600691a303ae0744003800d0026005c13c838906be003c28f8831071a03145f695a7064100564b089170e56174401b8670801f00340038751001e005c84e400f801a001c3a88b132782072c8ad82712139001e0068013064600348d18003001a0064009800f214a001c0388047139245341868a250b9609bc167400f801a000c312801300360054625800f0031006e0068013061a01cc001801b0b56006400384c9003a007c5e78cc515d6019433a8e2a803f0a845f281a11571007652f8a7b034227da00dd1a300190056006801317ce331c1508a7c801f1894625912d000e00c2006c01f002a006c0078c5b02661a4c006873d0ffa297c1518003003a07a409e80212a2a281c0138cc7004a04e42188c83244e32e2013c01b001e0074569800324b600f4017808c804b1cf44b9896f14be331c3f181391906097c91380fd197218640318cbd0372138c65f811d013612d45b64021998204ec0b9401f802e003400d81330e7a00540078c5b14be0a8c0018045198e1f8c09c8c8304be131413d808d135e02441f08cbf010a428c94e400f8036005400182a30432003c0128c8306ee007c00e925b198e04cc006861b19721864047897312de297c0318cbd184a41fc83a84e3140e016c092807e801f006c00182a30432186c00a8a5f011a0084641801d004e18c448f833701ba04fc65e8c2500ee003c016949c804f30542d5801b011a00540108a5f03c60034099873d0546000c10c801d004e0f9465e824f00c20cdc44440278036005464182a30006186c10c8a5f05fa00fc09f8cbd184a1b0c46082bc8043006c00182a30432120400a825f051a0a3c0c5809501a254dc15780170b12028c4c887e3123e0084b068e98803f006c099801f0036005466082a30006186c65c808f0432003492d8cc7004a320c021801c804b097c626861e803f006c15180030c36005465c808f0432120400f825f051a062c06880a3123e3a3200fc01b011a0054660800d02661cf452f82a30006186c65c80c1011e0864641863106ee05ac8998a07003a1b7448f90e500be164465e83df197e309422581048037003400f801b144a2f9401389e117c21cf414f8baf24522f14012925b17ce010c55c402597c22f14596816b06a20f3c17294550d9219f43c6401b803e006c190801b001a0a94012401b801a0a9414b922914aa0e5c5888af314ee29f4506801b04b62fa4627401b95e628345888a7d072e)) (q (ReplayFast.packedGroup 3 0x44137847701e60184003800104d20cdc7f9814102ca2c84661400f800209a4009400580020324134919d000a097c9fe800f0027064caea400f83fa51fc20d890b11a9003600080c9232209a45b68b81165a2aa43d0874502220c3c1c38b530f921ecc0068b65000a0f244bd400d955204f415693dd170500260038035072e07ec0618000800f003c0068013000e01cc3a887d700122c4c1cb8b1106be468c00a89c9062a032c142910c802b0f3c861842e801300348d1800d001200540078007001a004c1af8389002e075c5aa8086802f0054006801304de001c1c4836d06be003c01180730fae01a400d832117da) (q (ReplayFast.packedGroup 2 0x664000c0070012000c00680010de603cc2a2826f000900360648fc1051a003c137947e800b45640074001800e0d240048003001a09a429980052322000456f8b0115d62ae43a2811115a62b5405082ad0f921f143d987b9173e0b840294001800e002400180c90792001c004800306920034007862f22b2) (ReplayFast.packedGroup 0 0x7000208c40c74001800e0004001800b04fe02cc0034003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32391 : (runProg 6 (evenMask 217) (s32391,get4 s32391 0) p32391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h24 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R Z7717 u104 104),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R (R Z4749 u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5312 u124 124),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6741 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z4878,Z1129,Z1129⟩,⟨Z2150,Z5651,Z2150,Z2150⟩,⟨Z3008,(R (R Z7040 u18 18) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1396 26),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2343 u110 110),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z7192 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5154 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6031,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R (R Z7284 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3747,(R Z7824 u104 104),(R u65 Z28 65)⟩,⟨Z952,Z4772,Z952,Z952⟩,⟨Z2022,Z5461,Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6774,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z4006,Z275,Z275⟩,⟨(R u24 Z1199 24),Z4902,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2183 u110 110),Z5694,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3063 127),Z7106,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4328,Z472,Z472⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5051 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2373 u38 38),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),(R (R Z7227 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,(R (R Z4580 u36 36) u100 100),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6155 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7378 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z988 24),Z4812,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2087,Z5495,Z2087,Z2087⟩,⟨Z2880,Z6893,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z309 15),(R Z4050 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1289 26),(R Z4954 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2237,(R (R Z5713 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u63 Z3128 63),Z7136,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4452,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1495,Z5095,Z1495,Z1495⟩,⟨(R (R Z2502 u104 104) u110 110),Z5843,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4678,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,Z5244,Z1783,Z1783⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6231 u18 18) u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3596,(R Z7584 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨(R u86 Z1052 86),Z4852,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,(R (R Z5609 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R Z6975 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,(R Z4110 u76 76),Z366,Z366⟩,⟨Z1363,(R Z4994 u76 76),Z1363,Z1363⟩,⟨Z2265,(R Z5748 u124 124),Z2265,Z2265⟩,⟨Z3194,(R (R Z7175 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z590,Z4500,Z590,Z590⟩,⟨Z1529,Z5126,Z1529,Z1529⟩,⟨(R u113 Z2532 113),Z5865,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R Z7266 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4722 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1886,(R (R Z5273 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,(R Z7663 u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7729 u110 110),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4756,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5437,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2793 102),(R (R Z6751 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R Z4887 u124 124),Z1167,Z1167⟩,⟨Z2154,(R (R Z5665 u36 36) u100 100),Z2154,Z2154⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7044 u18 18) u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4180,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,(R Z5031 u76 76),Z1401,Z1401⟩,⟨Z2349,(R (R Z5776 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R (R Z7200 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z680,(R Z4548 u124 124),Z680,Z680⟩,⟨Z1644,Z5167,Z1644,Z1644⟩,⟨(R Z2593 u82 82),Z6067,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7829 u104 104) u110 110),(R u65 Z34 65)⟩,⟨Z965,Z4780,Z965,Z965⟩,⟨(R Z2028 u104 104),(R (R Z5466 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z6824,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z4018,Z284,Z284⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2187 u110 110),(R Z5700 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3087,(R Z7114 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u26 Z478 26),Z4354,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1468,(R Z5055 u76 76),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,(R (R Z4588 u36 36) u100 100),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5209,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R (R Z6195 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3564,(R Z7382 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,Z4831,Z1005,Z1005⟩,⟨Z2108,(R Z5501 u124 124),Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6901 u18 18) u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4074 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1295 26),(R Z4962 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2242,Z5726,Z2242,Z2242⟩,⟨(R u127 Z3153 127),Z7147,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4464 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5099,Z1500,Z1500⟩,⟨(R u49 Z2510 49),(R Z5848 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R (R Z7252 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4692,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5254,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6551,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3616,Z7635,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R u86 Z1059 86),Z4856,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2137,(R (R Z5614 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u113 Z2958 113),(R Z6985 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,(R Z4120 u76 76),Z375,Z375⟩,⟨Z1370,(R (R Z5000 u76 76) u124 124),Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5752 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3198,(R (R Z7179 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z620 15),(R Z4508 u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1536,(R Z5136 u124 124),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z5870,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R Z7271 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R Z4732 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z5288,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2750,Z6683,Z2750,Z2750⟩,⟨Z3661,(R Z7670 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7754,(R u65 Z20 65)⟩,⟨Z917,Z4761,Z917,Z917⟩,⟨Z1980,(R (R Z5444 u36 36) u100 100),Z1980,Z1980⟩,⟨(R u86 Z2797 86),(R (R Z6756 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z247,Z3959,Z247,Z247⟩,⟨(R Z1179 u88 88),(R Z4892 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2165,(R (R Z5669 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u63 Z3024 63),(R (R Z7048 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1407 26),(R Z5041 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2355,(R (R Z5780 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R Z4566 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1654 u88 88),Z5175,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6087 u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,Z7332,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7839 u110 110),(R u1 Z39 1)⟩,⟨Z970,Z4800,Z970,Z970⟩,⟨Z2040,(R (R Z5470 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2855,(R Z6864 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z288 102),Z4034,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1274,(R (R Z4919 u76 76) u124 124),Z1274,Z1274⟩,⟨Z2192,Z5704,Z2192,Z2192⟩,⟨Z3094,Z7120,Z3094,Z3094⟩⟩,⟨⟨(R Z507 u76 76),(R Z4364 u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1478,Z5067,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5827,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4640,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5218,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2665,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2665,Z2665⟩,⟨Z3574,(R Z7449 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4836 u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2115,(R Z5506 u124 124),Z2115,Z2115⟩,⟨Z2912,(R (R Z6908 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1304 26),(R Z4979 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2249,Z5735,Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R Z7153 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z578,(R (R Z4473 u36 36) u100 100),Z578,Z578⟩,⟨(R u26 Z1506 26),Z5116,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2524 49),Z5853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4704 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,Z5261,Z1810,Z1810⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7639 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3868,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1111 86),(R (R Z4861 u36 36) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2141,Z5635,Z2141,Z2141⟩,⟨(R u26 Z2972 26),(R (R Z7018 u104 104) u110 110),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4144,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R Z5009 u76 76),Z1382,Z1382⟩,⟨Z2295,(R (R Z5764 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3203,(R (R Z7183 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z643,(R (R Z4514 u36 36) u100 100),Z643,Z643⟩,⟨(R u86 Z1546 86),Z5144,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2542 49),Z5955,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R Z4738 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1901 102),Z5299,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2775 u22 22),(R (R Z6714 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3668,Z7680,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R Z7765 u110 110),(R u65 Z24 65)⟩,⟨Z948,(R Z4766 u124 124),Z948,Z948⟩,⟨Z2001,(R (R Z5454 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3982,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z1189 24),Z4898,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2176,Z5689,Z2176,Z2176⟩,⟨(R u127 Z3056 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R (R Z4214 u36 36) u100 100),Z455,Z455⟩,⟨Z1413,(R Z5046 u76 76),Z1413,Z1413⟩,⟨Z2364,(R (R (R Z5784 u36 36) u100 100) u124 124),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7222 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,(R (R Z4574 u36 36) u100 100),Z693,Z693⟩,⟨Z1659,Z5183,Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7340,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,Z4807,Z978,Z978⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5486 u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,(R Z6874 u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4042 u124 124),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1283 u90 90),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2218,(R (R Z5709 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3124,Z7127,Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4426,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,Z5090,Z1482,Z1482⟩,⟨Z2477,Z5834,Z2477,Z2477⟩,⟨(R u63 Z3267 63),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4660,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1756 102),Z5236,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2672 u36 36),(R (R Z6216 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3589,(R Z7485 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4845,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2122,Z5595,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R (R Z6912 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,(R Z4100 u76 76),Z353,Z353⟩,⟨(R u26 Z1311 26),(R Z4988 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2258,(R Z5741 u124 124),Z2258,Z2258⟩,⟨Z3177,(R Z7159 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z586,Z4484,Z586,Z586⟩,⟨(R u26 Z1513 26),Z5121,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2528 113),Z5857,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R Z4714 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z5269 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6611,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z7647,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z4865 u36 36) u100 100),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2145,Z5647,Z2145,Z2145⟩,⟨(R u26 Z2983 26),(R Z7027 u110 110),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4158,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1392,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1392,Z1392⟩,⟨Z2338,(R (R Z5768 u36 36) u100 100),Z2338,Z2338⟩,⟨Z3216,(R (R Z7187 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z648 79),Z4530,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5150 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6011,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z788 79),(R Z4744 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1956 102),(R Z5308 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6726,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3686,(R Z7713 u104 104),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7724,(R u1 Z4 1)⟩,⟨Z811,(R Z4750 u76 76),Z811,Z811⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5431,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2790,Z6745,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1130 24),Z4882,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2151,(R (R Z5653 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z3012 u124 124),(R (R Z7041 u18 18) u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4172,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1397 26),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2344 u110 110),(R (R Z5773 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3227 u110 110),(R (R Z7193 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4545 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6043,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z7285 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R Z7826 u104 104),(R u65 Z30 65)⟩,⟨Z960,Z4773,Z960,Z960⟩,⟨(R Z2024 u104 104),(R Z5462 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),Z6788,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4008,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u24 Z1200 24),(R Z4903 u124 124),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2184 u110 110),Z5695,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3073,Z7107,Z3073,Z3073⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4330 u36 36) u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5052 u76 76) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,(R (R (R Z4582 u36 36) u100 100) u124 124),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5190 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6159,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R (R Z7379 u104 104) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z989 24),Z4826,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2104,Z5496,Z2104,Z2104⟩,⟨Z2886,(R Z6894 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R Z4955 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2238,(R (R Z5714 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u63 Z3140 63),Z7140,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4454,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z5096,Z1496,Z1496⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5845 u124 124),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3272 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4680,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),(R Z5245 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u124 124),Z6461,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3613,Z7587,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,⟨(R u86 Z1053 86),Z4853,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,(R (R Z5610 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z6977,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4112 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1364,(R Z4997 u76 76),Z1364,Z1364⟩,⟨Z2269,Z5749,Z2269,Z2269⟩,⟨Z3195,(R (R Z7176 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z591,Z4502,Z591,Z591⟩,⟨Z1530,Z5127,Z1530,Z1530⟩,⟨(R u113 Z2533 113),Z5867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R (R Z7267 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z4724 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R (R Z5274 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6667,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,Z7666,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,Z7730,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4757,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5439,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u86 Z2794 86),(R (R Z6752 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3903,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z4888,Z1168,Z1168⟩,⟨Z2155,(R (R Z5666 u36 36) u100 100),Z2155,Z2155⟩,⟨(R Z3016 u90 90),(R (R Z7045 u18 18) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4182 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z5032 u76 76),Z1404,Z1404⟩,⟨Z2351,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z681,Z4550,Z681,Z681⟩,⟨Z1645,Z5171,Z1645,Z1645⟩,⟨(R u49 Z2597 49),Z6071,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R (R Z7290 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7831 u104 104),Z35⟩,⟨Z966,Z4781,Z966,Z966⟩,⟨Z2029,(R (R Z5467 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6828,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4024,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1235,(R Z4916 u76 76),Z1235,Z1235⟩,⟨(R Z2188 u110 110),Z5701,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3091,Z7115,Z3091,Z3091⟩⟩,⟨⟨Z492,Z4356,Z492,Z492⟩,⟨Z1469,(R (R Z5056 u76 76) u124 124),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5824,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,Z4624,Z718,Z718⟩,⟨Z1712,Z5210,Z1712,Z1712⟩,⟨Z2647,(R (R Z6197 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3566,(R Z7427 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,Z4832,Z1006,Z1006⟩,⟨Z2110,Z5503,Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6904 u18 18) u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4076 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1298 26),(R Z4963 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2245,Z5727,Z2245,Z2245⟩,⟨(R u127 Z3154 127),(R Z7148 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4466,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),(R Z5100 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2511 49),Z5849,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7253 u18 18) u82 82) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z5255,Z1791,Z1791⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6555 u110 110),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3618,(R Z7636 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨Z1063,(R Z4857 u124 124),Z1063,Z1063⟩,⟨Z2138,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2138,Z2138⟩,⟨Z2961,Z6989,Z2961,Z2961⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1371,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1371,Z1371⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5761 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3199,(R (R Z7180 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),Z4510,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1540 86),Z5137,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2538 113),(R Z5871 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z764 15),(R Z4733 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z5295,Z1897,Z1897⟩,⟨Z2753,(R Z6691 u110 110),Z2753,Z2753⟩,⟨Z3663,(R Z7671 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z7758,(R u65 Z21 65)⟩,⟨Z939,Z4763,Z939,Z939⟩,⟨Z1981,Z5450,Z1981,Z1981⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z249,(R Z3974 u76 76),Z249,Z249⟩,⟨(R Z1180 u88 88),Z4893,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2166,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2166,Z2166⟩,⟨(R u63 Z3025 63),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4194,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1408 26),(R Z5042 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2358,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,(R (R Z4568 u36 36) u100 100),Z690,Z690⟩,⟨Z1655,Z5177,Z1655,Z1655⟩,⟨(R u49 Z2609 49),Z6091,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z7335,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7849 u110 110),(R u1 Z40 1)⟩,⟨(R u24 Z975 24),Z4802,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2050,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2050,Z2050⟩,⟨Z2859,(R (R Z6865 u104 104) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4036,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1277,(R Z4920 u76 76),Z1277,Z1277⟩,⟨Z2193,(R Z5705 u124 124),Z2193,Z2193⟩,⟨Z3095,(R Z7121 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4366,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,Z5069,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5828,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R Z7236 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z722 u110 110),(R Z4644 u124 124),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1736 u36 36),Z5219,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,(R (R Z6211 u18 18) u82 82),Z2669,Z2669⟩,⟨Z3575,Z7452,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4837,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2116,Z5507,Z2116,Z2116⟩,⟨(R u49 Z2920 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4092 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1307 26),(R Z4980 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2252,(R Z5736 u124 124),Z2252,Z2252⟩,⟨(R u127 Z3165 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R (R Z4474 u36 36) u100 100),Z579,Z579⟩,⟨(R u26 Z1507 26),(R (R Z5117 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z5854,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,Z5264,Z1811,Z1811⟩,⟨(R u49 Z2713 49),(R Z6587 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3633,Z7640,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3873,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1112 86),(R (R Z4862 u36 36) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2142,Z5639,Z2142,Z2142⟩,⟨Z2977,(R Z7019 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4146,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R (R Z5010 u76 76) u124 124),Z1388,Z1388⟩,⟨Z2300,(R (R Z5765 u36 36) u100 100),Z2300,Z2300⟩,⟨Z3208,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4515 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),Z5145,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2543 49),Z5959,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R (R Z7276 u18 18) u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z768 15),(R Z4739 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1905 102),Z5302,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6719,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3670,Z7685,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7793 u110 110),(R u65 Z25 65)⟩,⟨Z949,Z4767,Z949,Z949⟩,⟨Z2002,Z5457,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R Z6761 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3992,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z1190 24),(R Z4899 u124 124),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2177,Z5690,Z2177,Z2177⟩,⟨(R u127 Z3057 127),Z7057,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1414,(R Z5047 u76 76),Z1414,Z1414⟩,⟨Z2367,(R (R Z5785 u36 36) u100 100),Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,(R (R Z4576 u36 36) u100 100),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6139,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R Z7346 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4809,Z979,Z979⟩,⟨(R Z2054 u38 38),Z5490,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u24 Z2872 24),Z6882,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4044 u124 124),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1285 u90 90),(R Z4933 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2223,(R (R Z5710 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u63 Z3125 63),Z7131,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨Z1490,Z5091,Z1490,Z1490⟩,⟨Z2478,Z5836,Z2478,Z2478⟩,⟨(R u63 Z3268 63),(R (R Z7243 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4668 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1757 102),(R (R Z5237 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2673 u36 36),(R (R (R Z6219 u18 18) u82 82) u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,(R Z4847 u124 124),Z1023,Z1023⟩,⟨Z2125,(R (R Z5598 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4104 u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z4989 u76 76) u124 124),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2261,(R Z5745 u124 124),Z2261,Z2261⟩,⟨Z3182,Z7162,Z3182,Z3182⟩⟩,⟨⟨Z587,Z4488,Z587,Z587⟩,⟨Z1516,Z5122,Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z5859,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7263 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z4716 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R (R Z5270 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6615 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,Z7652,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4866 u36 36) u100 100) u124 124),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2146,(R Z5648 u124 124),Z2146,Z2146⟩,⟨(R u26 Z2984 26),(R Z7031 u110 110),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨Z1393,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨Z2339,(R (R Z5769 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3221,(R (R Z7189 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5151 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6015 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R Z7281 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z792 79),(R Z4745 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1957 102),Z5309,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2781,(R Z6727 u110 110),Z2781,Z2781⟩,⟨Z3689,(R (R Z7714 u104 104) u110 110),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,Z7726,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4753,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5433 u36 36) u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2791 102),(R (R Z6748 u18 18) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1135 24),Z4885,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2152,(R Z5661 u124 124),Z2152,Z2152⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7042 u18 18) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4176,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1398 26),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2345 u110 110),(R (R Z5774 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3228 u110 110),(R (R (R Z7195 u18 18) u82 82) u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z669,(R Z4546 u124 124),Z669,Z669⟩,⟨Z1606,(R (R Z5156 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6059,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,(R (R Z7286 u18 18) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7827 u104 104) u110 110),(R u65 Z31 65)⟩,⟨Z961,(R (R Z4774 u36 36) u100 100),Z961,Z961⟩,⟨(R Z2025 u104 104),Z5463,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),Z6818,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4010 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1201 24),(R Z4906 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2185 u110 110),(R Z5696 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3085,(R Z7111 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4332 u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1447,(R Z5053 u76 76),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5819,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,(R (R (R Z4584 u36 36) u100 100) u124 124),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5191,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6167,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3551,(R Z7380 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨Z990,Z4827,Z990,Z990⟩,⟨Z2105,Z5498,Z2105,Z2105⟩,⟨Z2896,Z6896,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),(R Z4064 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1292 26),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2240,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z7145 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4456,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z5097,Z1497,Z1497⟩,⟨(R Z2505 u104 104),Z5846,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3273 63),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4688 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),(R (R Z5248 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u100 100),Z6535,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3614,(R Z7629 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨(R u86 Z1057 86),Z4854,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,(R (R Z5611 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z6978 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4116 u76 76) u124 124),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1366,(R Z4998 u76 76),Z1366,Z1366⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5750 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3196,(R (R Z7177 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4504,Z618,Z618⟩,⟨(R u86 Z1534 86),(R (R Z5128 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),(R Z5868 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),Z4726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6675 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7668 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,Z7731,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4758 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5441 u124 124),Z1977,Z1977⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6753 u18 18) u82 82),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3931,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z4890,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,(R (R Z5667 u36 36) u100 100),Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R (R Z7046 u18 18) u82 82) u104 104),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1405 26),(R Z5033 u76 76),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2352,(R (R Z5778 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z686,(R (R Z4558 u36 36) u100 100),Z686,Z686⟩,⟨Z1648,Z5173,Z1648,Z1648⟩,⟨(R u49 Z2598 49),Z6079,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R (R Z7291 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7832 u104 104),(R u1 Z36 1)⟩,⟨Z967,(R Z4782 u124 124),Z967,Z967⟩,⟨Z2038,(R (R Z5468 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u127 Z2850 127),(R Z6832 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4026,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1236 26),(R Z4917 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨Z3092,Z7116,Z3092,Z3092⟩⟩,⟨⟨Z503,Z4360,Z503,Z503⟩,⟨Z1470,(R (R Z5063 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5825,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7233 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4634,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5211,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2656,(R (R Z6199 u18 18) u82 82),Z2656,Z2656⟩,⟨Z3569,Z7429,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z4834,Z1016,Z1016⟩,⟨Z2112,(R Z5504 u124 124),Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6905 u18 18) u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4080 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2246,Z5729,Z2246,Z2246⟩,⟨(R u127 Z3162 127),Z7151,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5101,Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z5850 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4698,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5256 u124 124),Z1808,Z1808⟩,⟨Z2700,Z6559,Z2700,Z2700⟩,⟨Z3619,Z7637,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3864,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,Z4858,Z1075,Z1075⟩,⟨Z2139,(R (R Z5616 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2965,Z6991,Z2965,Z2965⟩⟩,⟨⟨Z390,Z4140,Z390,Z390⟩,⟨Z1375,(R Z5005 u76 76),Z1375,Z1375⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5762 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3200,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),Z4512,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),(R (R Z5138 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2540 113),(R Z5872 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z765 15),(R Z4734 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),(R Z5296 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,(R Z6695 u110 110),Z2755,Z2755⟩,⟨Z3665,(R Z7672 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R Z7759 u110 110),(R u65 Z22 65)⟩,⟨Z940,Z4764,Z940,Z940⟩,⟨Z1984,(R Z5452 u124 124),Z1984,Z1984⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6758 u18 18) u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z258,(R Z3976 u76 76),Z258,Z258⟩,⟨(R u24 Z1187 24),Z4894,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2170,(R (R Z5671 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u63 Z3036 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4208,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1409 26),(R Z5043 u76 76),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2360,(R (R Z5782 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,(R (R Z4570 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1656 u88 88),Z5178,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7336 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z976 24),(R (R Z4803 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5472 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2860,(R Z6867 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z290 86),Z4038,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1280,(R Z4922 u76 76),Z1280,Z1280⟩,⟨Z2214,Z5706,Z2214,Z2214⟩,⟨Z3096,Z7122,Z3096,Z3096⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4368,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,(R Z5071 u124 124),Z1480,Z1480⟩,⟨Z2454,(R Z5830 u124 124),Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R Z7237 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4648,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1737 u38 38),(R Z5220 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z6214 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R Z7469 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1020 u82 82),(R (R Z4839 u36 36) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2119,(R Z5508 u124 124),Z2119,Z2119⟩,⟨(R u49 Z2921 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4096 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2254,Z5738,Z2254,Z2254⟩,⟨(R u127 Z3166 127),(R Z7156 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,(R (R Z4475 u36 36) u100 100),Z581,Z581⟩,⟨Z1510,Z5119,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z5855 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u124 124),(R (R Z7259 u18 18) u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4710,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z5265,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2717 49),Z6595,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3635,Z7641,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3874,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1122 86),(R (R Z4863 u36 36) u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2143,Z5640,Z2143,Z2143⟩,⟨(R u26 Z2978 26),(R Z7020 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4150 u36 36) u100 100),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1389,(R Z5011 u76 76),Z1389,Z1389⟩,⟨Z2302,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2302,Z2302⟩,⟨Z3210,(R (R Z7185 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4516 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5146 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z786 79),(R Z4740 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5305 u124 124),Z1911,Z1911⟩,⟨(R (R Z2777 u22 22) u38 38),Z6720,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3680,(R Z7705 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R Z7822 u104 104),(R u65 Z26 65)⟩,⟨Z950,Z4769,Z950,Z950⟩,⟨Z2015,Z5458,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R (R Z6762 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3998,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1191 24),Z4900,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2178,(R Z5691 u124 124),Z2178,Z2178⟩,⟨(R u127 Z3061 127),Z7071,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4242,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1425,(R (R Z5049 u76 76) u124 124),Z1425,Z1425⟩,⟨(R Z2369 u38 38),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R (R Z4577 u36 36) u100 100),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6147,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7352,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z4810,Z980,Z980⟩,⟨(R (R Z2056 u36 36) u38 38),Z5491,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),(R (R Z6884 u18 18) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z305 15),Z4046,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R Z4934 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2224,(R (R Z5711 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3126 63),Z7132,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4430 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R (R Z5092 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2479,(R Z5837 u124 124),Z2479,Z2479⟩,⟨(R u63 Z3269 63),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4672,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),Z5241,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,(R (R Z6223 u18 18) u82 82),Z2680,Z2680⟩,⟨Z3593,Z7569,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),Z4848,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,Z5605,Z2128,Z2128⟩,⟨(R u113 Z2946 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4106 u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1341,(R Z4991 u76 76),Z1341,Z1341⟩,⟨(R Z2263 u36 36),Z5746,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3183,Z7166,Z3183,Z3183⟩⟩,⟨⟨Z588,Z4492,Z588,Z588⟩,⟨(R u26 Z1519 26),Z5123,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2530 113),Z5863,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R (R Z7264 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4718,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R Z5271 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6655,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,Z7661,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4867 u36 36) u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2147,Z5649,Z2147,Z2147⟩,⟨Z2986,(R (R Z7037 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1394,Z1394⟩,⟨Z2340,(R (R Z5770 u36 36) u100 100),Z2340,Z2340⟩,⟨(R Z3224 u110 110),(R (R Z7190 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5152 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z6019,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,(R (R Z7282 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z793 79),(R Z4747 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1960 102),(R Z5310 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2782 102),(R (R Z6731 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3690,(R Z7715 u104 104),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3699,(R Z7727 u110 110),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4755,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5436,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u86 Z2792 86),(R (R Z6749 u18 18) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,Z4886,Z1155,Z1155⟩,⟨Z2153,(R (R Z5664 u36 36) u100 100),Z2153,Z2153⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7043 u18 18) u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R Z5030 u76 76),Z1400,Z1400⟩,⟨Z2347,(R (R Z5775 u36 36) u100 100),Z2347,Z2347⟩,⟨(R Z3229 u110 110),(R (R Z7197 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z671,(R Z4547 u124 124),Z671,Z671⟩,⟨Z1629,Z5166,Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6063,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7828 u104 104) u110 110),(R u65 Z32 65)⟩,⟨Z964,Z4777,Z964,Z964⟩,⟨(R Z2027 u104 104),(R (R Z5465 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6822 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4012 u36 36) u100 100),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z1202 24),(R Z4910 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2186,Z5698,Z2186,Z2186⟩,⟨Z3086,Z7113,Z3086,Z3086⟩⟩,⟨⟨(R u26 Z476 26),Z4344,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1452,(R (R Z5054 u76 76) u124 124),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5821 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R (R Z4586 u36 36) u100 100),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5192 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3563,(R Z7381 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R (R Z4828 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2107,Z5499,Z2107,Z2107⟩,⟨(R Z2907 u88 88),(R Z6897 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4072 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),(R Z4958 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,(R (R Z5716 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z7146,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4458,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z5098,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z5847,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4690,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5252,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6547,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3615,Z7633,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3860,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1058 86),Z4855,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,(R (R Z5613 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z6981,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4118 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1369,(R Z4999 u76 76),Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u100 100),Z5751,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3197,(R (R Z7178 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z619 15),(R Z4506 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1535 86),Z5135,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2535 113),(R Z5869 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R (R Z7270 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R Z4730 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R (R Z5276 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6679,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R (R Z7669 u104 104) u110 110),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,Z7743,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4760,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z5442,Z1978,Z1978⟩,⟨(R u102 Z2796 102),(R (R Z6754 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z244,(R (R Z3934 u36 36) u100 100),Z244,Z244⟩,⟨(R Z1177 u88 88),Z4891,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2164,(R (R Z5668 u36 36) u100 100),Z2164,Z2164⟩,⟨Z3018,(R (R Z7047 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1406 26),(R Z5039 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2354,(R (R Z5779 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R (R Z7216 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,(R (R Z4564 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1653 u88 88),Z5174,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2607 49),Z6083,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3463,(R (R Z7292 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7836,(R u1 Z37 1)⟩,⟨Z969,Z4783,Z969,Z969⟩,⟨Z2039,(R (R Z5469 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z6834,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4030,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1273,(R Z4918 u76 76),Z1273,Z1273⟩,⟨Z2191,(R Z5703 u124 124),Z2191,Z2191⟩,⟨Z3093,Z7117,Z3093,Z3093⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4362 u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,Z5066,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5826 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4636,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5212 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,(R (R Z6203 u18 18) u82 82),Z2662,Z2662⟩,⟨Z3572,Z7443,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4835,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,Z5505,Z2113,Z2113⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6907 u18 18) u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1301 26),(R Z4965 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2248,(R Z5730 u124 124),Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R Z7152 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4470,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,Z5115,Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z5851,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4702 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z5258 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6563,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,Z7638,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3866,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1110 86),(R (R Z4860 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2140,Z5628,Z2140,Z2140⟩,⟨Z2966,(R Z7017 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z400 u88 88),Z4142,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,(R Z5008 u76 76),Z1376,Z1376⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5763 u36 36) u100 100),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3201,(R (R Z7182 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4513 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z5141,Z1542,Z1542⟩,⟨Z2541,Z5943,Z2541,Z2541⟩,⟨Z3373,(R (R (R (R Z7274 u18 18) u82 82) u104 104) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z766 15),(R Z4736 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1900 102),Z5297,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2774 u38 38),Z6703,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3666,Z7679,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,Z7762,(R u65 Z23 65)⟩,⟨Z941,Z4765,Z941,Z941⟩,⟨Z1990,Z5453,Z1990,Z1990⟩,⟨Z2806,(R (R Z6759 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3978,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1188 24),Z4897,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2171,Z5683,Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1410 26),(R Z5044 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2361,(R (R Z5783 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u63 Z3242 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z692,(R (R Z4572 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1657 u88 88),Z5180,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7338,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z977 24),Z4806,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5484,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2866 24),(R Z6868 u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z291 102),Z4040,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1282 u90 90),(R Z4926 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,(R Z5707 u124 124),Z2217,Z2217⟩,⟨Z3097,(R Z7124 u110 110),Z3097,Z3097⟩⟩,⟨⟨(R Z510 u90 90),Z4424,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1481,Z5089,Z1481,Z1481⟩,⟨Z2465,(R Z5833 u124 124),Z2465,Z2465⟩,⟨(R u63 Z3266 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4652,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1755 102),Z5221,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2671 u36 36),(R (R Z6215 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3579,(R Z7471 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),Z4842,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,(R (R Z5588 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,(R Z4098 u76 76),Z349,Z349⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z4987 u76 76),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2255,Z5740,Z2255,Z2255⟩,⟨Z3175,Z7158,Z3175,Z3175⟩⟩,⟨⟨Z585,(R (R Z4476 u36 36) u100 100),Z585,Z585⟩,⟨(R u26 Z1512 26),Z5120,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2527 113),Z5856,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R (R Z7260 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4712,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z5266 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,Z7642,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4864 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2144,Z5643,Z2144,Z2144⟩,⟨(R u26 Z2981 26),(R Z7021 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4152 u36 36) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1390,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1390,Z1390⟩,⟨Z2319,(R (R Z5767 u36 36) u100 100),Z2319,Z2319⟩,⟨Z3214,(R (R Z7186 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4522,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5149 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z5999,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R (R Z7278 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z5307,Z1923,Z1923⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6724 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3684,(R Z7712 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R (R Z7823 u104 104) u110 110),(R u65 Z27 65)⟩,⟨Z951,Z4771,Z951,Z951⟩,⟨Z2016,Z5460,Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z6763 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4002,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1192 24),(R Z4901 u124 124),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2182,Z5693,Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4326,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5050 u76 76),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2370 u38 38),(R (R Z5787 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3250 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,(R (R Z4578 u36 36) u100 100),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5187,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6151,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7377 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z987 24),(R Z4811 u124 124),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨(R u24 Z2878 24),Z6889,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4048,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R Z4953 u76 76),Z1287,Z1287⟩,⟨Z2236,(R (R Z5712 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z7133 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4444,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z5094,Z1494,Z1494⟩,⟨(R (R Z2501 u104 104) u110 110),Z5842,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3270 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z5243,Z1765,Z1765⟩,⟨Z2686,(R (R Z6227 u18 18) u82 82),Z2686,Z2686⟩,⟨Z3595,(R Z7581 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨(R u86 Z1051 86),(R (R Z4849 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,(R Z5606 u124 124),Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6971,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4108 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1362,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1362,Z1362⟩,⟨(R Z2264 u36 36),Z5747,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3189,(R Z7169 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z589,Z4496,Z589,Z589⟩,⟨(R u86 Z1528 86),Z5124,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2531 113),(R Z5864 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4720,Z758,Z758⟩,⟨Z1871,(R (R Z5272 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6659 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,Z7662,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4877,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2148,(R Z5650 u124 124),Z2148,Z2148⟩,⟨Z2997,(R (R Z7038 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),Z4166,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1395 26),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2342 u110 110),(R (R Z5771 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3225,(R (R Z7191 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),Z4542,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5153 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6023,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3445,(R (R (R Z7283 u18 18) u82 82) u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z794 79),(R Z4748 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1969 102),Z5311,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u86 Z2783 86),Z6740,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3691,(R Z7716 u104 104),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32391 ok32391)
