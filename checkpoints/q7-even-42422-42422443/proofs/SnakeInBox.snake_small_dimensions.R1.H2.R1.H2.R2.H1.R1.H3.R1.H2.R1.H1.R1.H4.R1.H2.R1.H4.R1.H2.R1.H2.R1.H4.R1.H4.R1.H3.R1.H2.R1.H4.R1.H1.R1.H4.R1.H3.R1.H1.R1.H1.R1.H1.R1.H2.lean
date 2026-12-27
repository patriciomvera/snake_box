import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 7748515297854340235284) (lf 57349)) (node (lf 8117414157133615939732) (lf 702640713149677584) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 13825900622) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 1062972119015325738) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3195211) (lf 9002839868166017318962) (lf 5033271307)) (node (lf 1908921) (lf 109963243618328) (lf 1908921) (lf 1908921)) (node (lf 184724396556304) (lf 1638464) (lf 184724396556304) (lf 184724396556304)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3441021) (lf 8707854103567829532742) (lf 5570207763)) (node (lf 8929043885775664726162) (lf 819740898383806492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825607806998102042) (lf 138554572243056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712114409) (lf 1062952873400696840) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345598984) (lf 1474723) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 6442975276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 893029) (lf 1004413776973873164) (lf 893029) (lf 893029)) (node (lf 2105567) (lf 8560117989505461846028) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597575) (lf 3375405) (lf 6936741474914936373286) (lf 1597575)) (node (lf 1269911) (lf 927840488949137424) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 109963377115190) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 1004413779926663224) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3424599) (lf 7305757431078695960632) (lf 1155085)) (node (lf 1053937981793255562) (lf 109961363849240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728661) (lf 1117010363385823296) (lf 1728661) (lf 1728661)) (node (lf 136905641320629) (lf 1099008064269221996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182728842672787832836) (lf 89619862126608) (lf 9003056064037875679324) (lf 10182728842672787832836)) (node (lf 1098979476296319124) (lf 13423050780) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567305453124927516) (lf 1117024657037197408) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 1044950569250865160) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 1597504) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 117654187327532) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 1004406080929234964) (lf 7449927751) (lf 7449927751)) (node (lf 8658067521) (lf 8560181039900245147660) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 8707745999584586399782) (lf 4630683653)) (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 117659958689846) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 891820491177246788) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771571798148) (lf 3195235) (lf 8707773031077955321912) (lf 85771571798148)) (node (lf 11142328850567594852390) (lf 117657945423896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672326) (lf 963883583377424462) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 828743699054886920) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 89620667170844) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 9150666010240467468316) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321697) (lf 122606686879752) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672658288700) (lf 8117234002149041668108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477269) (lf 1335392) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916332548252) (lf 13423198254) (lf 103916332548252) (lf 103916332548252)) (node (lf 1621357445551800420) (lf 860285396503117862) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260675) (lf 6936723450620822208532) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 8117414162626811232298) (lf 11208351879)) (node (lf 160535408902148) (lf 702645111196188696) (lf 160535408902148) (lf 160535408902148)) (node (lf 61028197556295) (lf 1135009369000771642) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 945864786217418822) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 3178869) (lf 8560235109484052758588) (lf 13892706439)) (node (lf 1466419) (lf 819740897712635932) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 131955220676686) (lf 1761433) (lf 1761433)) (node (lf 70926621122665) (lf 945849385739436040) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282175639) (lf 100060054863916) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 100059853537324) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 134148203733000) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 7231889365801174908940) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230805) (lf 1080983768276009050) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 102266661503034) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175145161) (lf 1044957720237375526) (lf 16175145161) (lf 16175145161)) (node (lf 3440913) (lf 7231952420594004721684) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 8117477200926966628372) (lf 155655)) (node (lf 270363) (lf 79169132527632) (lf 270363) (lf 270363)) (node (lf 13490495621) (lf 16107602032) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 1004411580500721714) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3342667) (lf 8117450195821876772914) (lf 5033385995)) (node (lf 58827026571307) (lf 1135006072345427992) (lf 58827026571307) (lf 58827026571307)) (node (lf 50033618214931) (lf 136352864600128) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 3383707) (lf 8560280153176907939914) (lf 5570453523)) (node (lf 101716973740181) (lf 837755296893321244) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 981897974907617358) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 1044942872669356040) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416393365) (lf 107214598045750) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 113263120072748) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906709733) (lf 1004423672578670604) (lf 15906709733) (lf 15906709733)) (node (lf 2056415) (lf 7453331359479384997900) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3522861) (lf 9002776811174164250662) (lf 1335443)) (node (lf 1237135) (lf 100065222246416) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 981884780365217846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371817700) (lf 1044940129259290680) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 8707709980683172020280) (lf 9887580933094851559428)) (node (lf 3020251149) (lf 981868287690801176) (lf 3020251149) (lf 3020251149)) (node (lf 1810629) (lf 136347495694400) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 765688905285599240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243008891927830532) (lf 878301993096364056) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 31339772796967) (lf 1080973872201596956) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 122606687084582) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 1062970465587003400) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 136352529055808) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 138546787385388) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 909832138022010900) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 8560199054298754662412) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 8707854085975643488294) (lf 13221666949)) (node (lf 6510092321) (lf 131951059927056) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 136351656640566) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3178857) (lf 8707854095871248138296) (lf 3154239499)) (node (lf 11745452175) (lf 136349643374616) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038389123694614) (lf 1080981571735781462) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 945837291111350280) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925125) (lf 963877533110681628) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 95661806960684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 107764957872136) (lf 942181) (lf 942181)) (node (lf 139105067245757) (lf 6272640659568023879692) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 16644333688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 117659421818926) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 132506789404873) (lf 860290894061338662) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326211) (lf 9002758786880050085908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8117450191423830261802) (lf 13356032135)) (node (lf 56628003266567) (lf 819738698689380376) (lf 56628003266567) (lf 56628003266567)) (node (lf 113813078204559) (lf 109963645812794) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952553) (lf 1044943978019749958) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973581) (lf 3342709) (lf 9003002003250161090620) (lf 1140973581)) (node (lf 1378164162030911539) (lf 981870486713892892) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1646745) (lf 14362083414) (lf 1646745) (lf 1646745)) (node (lf 13872528070710259515448) (lf 1098971775351734280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 13423108140) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 100062001020972) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 860268902083624972) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 8707628891700623392780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521223348365) (lf 138549404860512) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1474624) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 8560117993903508357140) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 8560235087493820203028) (lf 1106053)) (node (lf 188431) (lf 79171280011280) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 1080977172347093070) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 1044957721042681906) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3244369) (lf 9002920932959310135346) (lf 11476770955)) (node (lf 10994520702001000833034) (lf 7600878297068635340824) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12470512453668770955282) (lf 14630469696) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 1044956072647655516) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3506559) (lf 9003074068540780544074) (lf 12013723795)) (node (lf 134702322573461) (lf 9150422815860589019164) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 8855419057754612645974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 1062958370958917640) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 1116999922186387510) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393243) (lf 13825065004) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676933) (lf 1062972117002059788) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 8707709956493916209164) (lf 2023615) (lf 2023615)))) (node (node (node (lf 872488965) (lf 3457327) (lf 8707691956389057855526) (lf 872488965)) (node (lf 1826959) (lf 9664200720) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 1135007169977516086) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 1004410481660166204) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605188) (lf 3318163) (lf 7748515317645549535288) (lf 9887652997286160605188)) (node (lf 7315365933) (lf 13423018008) (lf 7315365933) (lf 7315365933)) (node (lf 1613973) (lf 1135043453861691456) (lf 1613973) (lf 1613973)) (node (lf 16712114357) (lf 891789696731021320) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339626131) (lf 981891931351760920) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 119857237147676) (lf 65424633159703) (lf 65424633159703)) (node (lf 794719) (lf 122608834625599) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 1099008059235991560) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698373275) (lf 1638595) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 8043600166933097791534) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 1004423673115541524) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 9002956940865608237068) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 9002812842170206535722) (lf 1543577607)) (node (lf 88521156264080) (lf 702645107706527768) (lf 88521156264080) (lf 88521156264080)) (node (lf 1053955576127045770) (lf 1116992771199860790) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211053) (lf 1004423676336767044) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301985295) (lf 3342697) (lf 7453367414664683094076) (lf 5301985295)) (node (lf 16040452239) (lf 981868288093667352) (lf 16040452239) (lf 16040452239)) (node (lf 16577650887) (lf 131954818023520) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 1098959680723648520) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 107212853477404) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 12080119852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 111063492804616) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 7305658327697637818380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85835946946058649289785356) (lf 16913031292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 8043744282121173909550) (lf 516155) (lf 516155)) (node (lf 15638257865) (lf 1004411579695415334) (lf 15638257865) (lf 15638257865)) (node (lf 3211529) (lf 7748398204264028389396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 9002902914162754109482) (lf 9739988966106397196292)) (node (lf 1324114369164140550) (lf 10200907800) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1071978770998050958) (lf 117660227125306) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 1098987173548294214) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 8707755023276515573828) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 900815593455075356) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 14630518874) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 846777889042399240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 1597484) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 12482723884) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 860280996711710732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 8560090967907697573900) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 684626311150501904) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 136351522422848) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 891817740988891178) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 7305757411287486660628) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8707908119275567382548) (lf 1597573)) (node (lf 1319063) (lf 819754097892048912) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 1135026964945403994) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590572) (lf 1004410481391730744) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 3293523) (lf 8707908135768241799218) (lf 11476885643)) (node (lf 129205167055019) (lf 9297978751853001097240) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 16912449600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 1062977068226936936) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 107212047745040) (lf 8707908153360427843666) (lf 14161436819)) (node (lf 134702859460757) (lf 963856087936139292) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332555816989) (lf 9150666042126304673878) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1044946171204288520) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 102265520914490) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 16107044908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449944167) (lf 1004393986301149204) (lf 7449944167) (lf 7449944167)) (node (lf 2105473) (lf 8707745985290935238668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 8707709970787567370278) (lf 1409392645)) (node (lf 2214830097) (lf 13422952464) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1080973873946427446) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1004423675799896124) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3490145) (lf 9002893914660080746552) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1080973871933161496) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 1638496) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 1062926485121237000) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 107212853051420) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 105013292728328) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 7231790286609372577804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025429) (lf 13826023502) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665309) (lf 11677466670) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 1098983322371915796) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 8707691958588081111082) (lf 4764852231)) (node (lf 19596148740) (lf 702645109048705048) (lf 19596148740) (lf 19596148740)) (node (lf 5302214727) (lf 12482773050) (lf 5302214727) (lf 5302214727)) (node (lf 8657969257) (lf 1098986074036666436) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892722831) (lf 3342701) (lf 8707746011679214305340) (lf 13892722831)) (node (lf 1974447) (lf 1134990677303361560) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 1135039060915486832) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1098969576328445960) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 1134996726765027356) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136281) (lf 12080381996) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 122610311200776) (lf 1925349) (lf 1925349)) (node (lf 141304224522429) (lf 9002758782482003574796) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 1135020366734786638) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 12215287862) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 1004418176765280294) (lf 16712016101) (lf 16712016101)) (node (lf 3244301) (lf 7231925398996240449556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188963496839159812) (lf 3260743) (lf 8707908131370195288106) (lf 1188963496839159812)) (node (lf 15503646887) (lf 783709902341521432) (lf 15503646887) (lf 15503646887)) (node (lf 6510206993) (lf 138550948364346) (lf 6510206993) (lf 6510206993)) (node (lf 8255332403) (lf 1044946177043005514) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 3219847) (lf 8707908145663846449220) (lf 1204243)) (node (lf 102816619585683) (lf 109963243651100) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 16107044960) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130745) (lf 1062950674377408520) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759285257) (lf 136347495456812) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232299) (lf 13422297132) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)) (node (lf 115457138689183988937637950) (lf 7305739392490930634764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730837) (lf 684626314640162832) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 119860190675034) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1004423674591936554) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 8560136008302017871892) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 8117450179329202356244) (lf 90117)) (node (lf 8117414157133615939724) (lf 98965710536720) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 14362771542) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 1098983323848310826) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3244363) (lf 7231970451485188653106) (lf 2885804043)) (node (lf 15570763942) (lf 12080840728) (lf 15570763942) (lf 15570763942)) (node (lf 184725470298128) (lf 113263120072768) (lf 184725470298128) (lf 184725470298128)) (node (lf 16443662515) (lf 990907372917112895) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422740499) (lf 3506557) (lf 8707908146763358076998) (lf 3422740499)) (node (lf 8929061900174174208146) (lf 7896026204447548293148) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139083) (lf 138555109113976) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 1098981670956531720) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893333) (lf 1597620) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 136347495432236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 945860934504169484) (lf 7852564549) (lf 7852564549)) (node (lf 2105535) (lf 8707691942095406694412) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204363) (lf 3391789) (lf 7231889380094826070054) (lf 1204363)) (node (lf 1269903) (lf 963869285968166928) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 12214337590) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 945860937456959544) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957888523) (lf 3490135) (lf 7748479288848530505784) (lf 24740957888523)) (node (lf 1053944578863022218) (lf 10201071640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787605) (lf 119853210615872) (lf 14832787605) (lf 14832787605)) (node (lf 16980549875) (lf 1099008066416705644) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891927830546) (lf 1080953530431176720) (lf 9003074078436385194076) (lf 1243008891927830546)) (node (lf 1098981675319574676) (lf 927851484870721564) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1567320846287716380) (lf 1135043453861691488) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315707) (lf 1062964968028782600) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 113260637044800) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 119853210615852) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927719) (lf 882810540257738772) (lf 7449927719) (lf 7449927719)) (node (lf 8658034801) (lf 8707754992490189996044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 565253) (lf 3473719) (lf 8707755006783841157158) (lf 565253)) (node (lf 6509830169) (lf 117657408552976) (lf 6509830169) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 119858981978166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3228003) (lf 8117513249515194957880) (lf 1171471)) (node (lf 11142328850567594852366) (lf 119856968712216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 981897981886939214) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147447) (lf 846758097832804360) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 98967723819052) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 105014769303560) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 8559955859918876213260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129505521685) (lf 786499) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198964) (lf 927851486078681134) (lf 138551150198964) (lf 138551150198964)) (node (lf 1621361843598311524) (lf 1004400584578973734) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3285391) (lf 8117315071340380995604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 8560136020396645777450) (lf 13355835527)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 13423296570) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347177) (lf 1004418178912763974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892968591) (lf 3195253) (lf 8707809062073997606972) (lf 13892968591)) (node (lf 32439284424723) (lf 85766202294300) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711868617) (lf 136353267253326) (lf 16711868617) (lf 16711868617)) (node (lf 70926621122617) (lf 990885382684229640) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14429659287) (lf 102259078152236) (lf 14429659287) (lf 14429659287)) (node (lf 101717107974297) (lf 109963377033260) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 134153237331976) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 7305676342096147333132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186381) (lf 1117012567442522202) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 109963646500922) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016073) (lf 1062954526560845862) (lf 16712016073) (lf 16712016073)) (node (lf 3490065) (lf 7305739396888977145876) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 8707773011286746021908) (lf 548871)) (node (lf 270351) (lf 109960826814480) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 16644472952) (lf 15369543813) (lf 15369543813)) (node (lf 62129722712109) (lf 945860937054306354) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5033517067) (lf 3490127) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 32438613270539) (lf 819738699360550936) (lf 32438613270539) (lf 32438613270539)) (node (lf 12470512453668972421186) (lf 138551887888448) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3408255) (lf 8707854105766852788298) (lf 10134659219)) (node (lf 134702591025331) (lf 900822190524940316) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 8855419053356566134862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1062957271447273480) (lf 2056315) (lf 2056315))) (node (node (lf 12416458905) (lf 109964250497078) (lf 12416458905) (lf 12416458905)) (node (lf 138001394393267) (lf 13422559276) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443580645) (lf 1044940126306500620) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 7748479264659274694668) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3359023) (lf 9002812839971183280166) (lf 1597587)) (node (lf 1564823) (lf 837748699823554576) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 100062001102902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554573168868) (lf 1044957721445335096) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 9002857885863061717048) (lf 9887652990688889487364)) (node (lf 7315234859) (lf 83569326686232) (lf 7315234859) (lf 7315234859)) (node (lf 2007261) (lf 138546787385408) (lf 2007261) (lf 2007261)) (node (lf 16980582645) (lf 828739301008310280) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321931657363) (lf 107212584779800) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508531) (lf 1117002669220626460) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980353181) (lf 105014501302310) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 1098999263142838280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 138549404860480) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 1117024657037197356) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 8117513225325939146764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 107762072780933) (lf 3359035) (lf 8707908129171172032550) (lf 107762072780933)) (node (lf 10805813401) (lf 136349106503696) (lf 10805813401) (lf 10805813401)) (node (lf 129206509461643) (lf 9150512902146787754038) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 945863686705791044) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3211625) (lf 9003002001051137835064) (lf 5301723147)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (node (lf 14430134471) (lf 119860189986906) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 990873288056143880) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 981874339434151964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 109962840096812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 122608700391432) (lf 876647) (lf 876647)) (node (lf 139105067180253) (lf 6789149493632830849036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 16643981379) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150149788) (lf 119858445107246) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175145191) (lf 1004406082137194534) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 6789167512429386874900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751956615) (lf 3227973) (lf 8707746001783609655338) (lf 891803995751956615)) (node (lf 1324087980348203014) (lf 837753097467297816) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 131405532717199) (lf 1080973874214862906) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731837160) (lf 1044957722384859206) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973577) (lf 3252619) (lf 8707908141265799938108) (lf 1140973577)) (node (lf 1378164161762451474) (lf 85768349777948) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 2039961) (lf 131955757547606) (lf 2039961) (lf 2039961)) (node (lf 13872496543863466164280) (lf 945853783786012680) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 13423370284) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 1116992771199516716) (lf 12416622745) (lf 12416622745)) (node (lf 1925315) (lf 1004384090159480844) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 9002776796880513089548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638229) (lf 1135039058432458864) (lf 103914654638229) (lf 103914654638229)) (node (lf 565315) (lf 119858847760448) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 860288695306485802) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 8707691946493453205524) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 8707809040083765051412) (lf 1138821)) (node (lf 516119) (lf 1116971880478507024) (lf 516119) (lf 516119)) (node (lf 56630687883271) (lf 1135020367875637326) (lf 56630687883271) (lf 56630687883271)) (node (lf 110016824881924623630630956) (lf 1062972119552196658) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3162451) (lf 8117513246216660074546) (lf 13624254603)) (node (lf 10994736874783114616842) (lf 8043600154838469885976) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698602707) (lf 786496) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867123) (lf 1044957723861254236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3539327) (lf 8560280157574954451026) (lf 14161207443)) (node (lf 103916265447573) (lf 9297996768450533867548) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956382669815962) (lf 1080981565830070358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 1098987168514752520) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 1135007172595253302) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 14362001452) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 1098983321835044876) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 9002857861673805905932) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 7231970444888118886438) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 963849490866372624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012103) (lf 13423263798) (lf 15638012103) (lf 15638012103)) (node (lf 7449960527) (lf 1004411581171810364) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720907) (lf 3375457) (lf 8117450199120411656248) (lf 86321394720907)) (node (lf 7315234829) (lf 927851484602286104) (lf 7315234829) (lf 7315234829)) (node (lf 2007189) (lf 13826064462) (lf 2007189) (lf 2007189)) (node (lf 16980549861) (lf 945832893064773640) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 1116999920173121560) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 10469769244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 127558314950719) (lf 778331) (lf 778331)) (node (lf 70926889558109) (lf 6272559594774731063308) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8043618171440365453450) (lf 119860190797914) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 819750796135940142) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 1044940126843371540) (lf 16040911015) (lf 16040911015)) (node (lf 17249018097) (lf 8560280119092047478796) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 6936804527508742930474) (lf 2617319431)) (node (lf 1368227) (lf 6420169582758764707864) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1135007169977778230) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211049) (lf 1044942878508122180) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956875) (lf 3178861) (lf 7748515319844572790844) (lf 9731956875)) (node (lf 131403384971407) (lf 9150566928849641881624) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 136352864600160) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 846767993437601800) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 1080953531236483100) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 13423247404) (lf 1515577) (lf 1515577)) (node (lf 942147) (lf 115461539381256) (lf 942147) (lf 942147)) (node (lf 141304224719037) (lf 8117315066942334484492) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 981897979403911246) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 837769598329110582) (lf 516151) (lf 516151)) (node (lf 132506789388489) (lf 909832139229970470) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227913) (lf 8117333085738890510356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188959098322862084) (lf 3162439) (lf 8117513241818613563434) (lf 1188959098322862084)) (node (lf 12282355879) (lf 83569326522392) (lf 12282355879) (lf 12282355879)) (node (lf 1071978770998018190) (lf 119859250413626) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896979) (lf 1099000917913403462) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956877) (lf 3506553) (lf 8560199085085080240196) (lf 9731956877)) (node (lf 133602945179827) (lf 95667980976156) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 131956025983066) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 882806686598234120) (lf 16712130805) (lf 16712130805))) (node (node (lf 13745439023113) (lf 113260637044780) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116994424628740248) (lf 927843783054671916) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 765688908842614796) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 9002812825677532119052) (lf 1056879) (lf 1056879))) (node (node (lf 121508719763613) (lf 810731505474273296) (lf 121508719763613) (lf 121508719763613)) (node (lf 1614019) (lf 138550545711168) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1004411579963850794) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 7453331363877431509012) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9003056024455457079316) (lf 1138823)) (node (lf 1319055) (lf 98965710700560) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 131953475846240) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314358828) (lf 891817741928415288) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624369291) (lf 3342675) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 129205167022219) (lf 837753097870065688) (lf 129205167022219) (lf 129205167022219)) (node (lf 1810643) (lf 1117005965339246656) (lf 1810643) (lf 1810643)) (node (lf 1675405039932162148) (lf 1062977070374420584) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7748434236364146507923) (lf 89619861864464) (lf 9003056058540317540434) (lf 7748434236364146507923)) (node (lf 846777897163571348) (lf 85768349941788) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725718605853) (lf 1080983764853325914) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 1062960569982205960) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644171) (lf 1135009371618508858) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 16643981356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986815079) (lf 1004396185324437524) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 9002893890470824935436) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3309875) (lf 9002857875967457067046) (lf 106501)) (node (lf 4362346525) (lf 963880281084444688) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 1117002670965456950) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1044957721713770556) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174300680324) (lf 3514795) (lf 8117459206319666413624) (lf 79174300680324)) (node (lf 61026049810471) (lf 1117002668952191000) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269451923604) (lf 16107765872) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298276040563618513076) (lf 1098955282677071880) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537345173) (lf 878297595318222876) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669491) (lf 7896134290838605381660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 81370235961352) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 7305577262904345001996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237069845) (lf 14362632278) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021045) (lf 95663954591790) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266164902) (lf 1099000914557960212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 9003056020057410568204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 9002839863767970807850) (lf 4764917767)) (node (lf 19596607532) (lf 900805697581842456) (lf 19596607532) (lf 19596607532)) (node (lf 7449731147) (lf 927843783054721082) (lf 7449731147) (lf 7449731147)) (node (lf 13577380161132323242088) (lf 1099000917779185732) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3285391) (lf 9002893916859104002108) (lf 11745222795)) (node (lf 16174669969) (lf 9150666008041444212760) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 117661569302606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 828755793682972680) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 95662008287276) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 131953475846188) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 127556167467016) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 6567806579146423091212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 981902379597906006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 100067638509622) (lf 1564847) (lf 1564847)) (node (lf 15638241481) (lf 990896932522786854) (lf 15638241481) (lf 15638241481)) (node (lf 3293453) (lf 8117369114535909539860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1138699) (lf 3293511) (lf 9003056036550084984874) (lf 1138699)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583948817) (lf 9298086856935755857978) (lf 7583948817) (lf 7583948817)) (node (lf 7718199347) (lf 1044957722653294666) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 3375485) (lf 9003056050843736145988) (lf 1543675923)) (node (lf 133603213631667) (lf 12080873500) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694811) (lf 16643981408) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283625) (lf 882808885621522440) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188937) (lf 138549404860460) (lf 31338296188937) (lf 31338296188937)) (node (lf 32439015923739) (lf 524332) (lf 32439015923739) (lf 32439015923739)) (node (lf 860261) (lf 1004410478438940684) (lf 860261) (lf 860261)) (node (lf 2105595) (lf 7453313345080875483148) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 702640711002193936) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 13423247456) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1044940128319766570) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 8707709960891962720276) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 9002893894868871446548) (lf 155653)) (node (lf 8117414155484147122316) (lf 819734300642869264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259480481796) (lf 14631207002) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1099000916034355242) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033287691) (lf 3260747) (lf 8117414167024857743410) (lf 5033287691)) (node (lf 1400875) (lf 963869286505037848) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 13422559296) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1004423677276291154) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 3539325) (lf 8117513259410799607882) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 819740900531290140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 909834881834975240) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416393367) (lf 138550546030716) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 138546787123244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 958565) (lf 1004418175020449804) (lf 958565) (lf 958565)) (node (lf 2056439) (lf 9002839847275296391180) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3440941) (lf 8560054953404329705510) (lf 1335435)) (node (lf 1564827) (lf 98965710962704) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 927841584031465526) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131957302051044) (lf 1004418177973239864) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 24740957921293) (lf 3539287) (lf 8117414170323392626744) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 927825091357048856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 1117012562409111616) (lf 16443400389) (lf 16443400389)) (node (lf 139104664576181) (lf 666609712007053320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243006692703223812) (lf 878287699444989976) (lf 9003074085033454960744) (lf 1243006692703223812)) (node (lf 1098981675520925844) (lf 981894680399265820) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16980353243) (lf 122604942254092) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 1098993765584617480) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 119857706909760) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1135026961187029036) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798631) (lf 1004410478975811604) (lf 7986798631) (lf 7986798631)) (node (lf 8658034785) (lf 7748542315054057996300) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 9002902911963730853926) (lf 10000375941)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 12214599734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 909834881834975295) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3309923) (lf 8707809059874974351416) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 10201333784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 1135020369217814606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 891794094777597960) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 927831143905607708) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418967) (lf 819750793317302316) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 105015306240008) (lf 843877) (lf 843877)) (node (lf 114852675792886373586534460) (lf 8707529812508821061644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477261) (lf 1597536) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135011022429913244) (lf 109962840506414) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1621361844068098150) (lf 860288695038050342) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293443) (lf 8560036929110215540756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8707709972986590625834) (lf 11208417415)) (node (lf 30239724199943) (lf 9297861658262689251352) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644899552838074382) (lf 927851486883987514) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177961) (lf 990900782491205702) (lf 16175177961) (lf 16175177961))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 8560280145480326545468) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 109961632120860) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430052505) (lf 138552290541646) (lf 14430052505) (lf 14430052505)) (node (lf 66528306077753) (lf 1044928579017981960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 10939269164) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297269) (lf 12214255660) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892547) (lf 134148203995144) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 8117333081340843999244) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230797) (lf 1135026963804553306) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 12483723322) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9150666052579048063176) (lf 1062972118746890278) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 7453313349478921994260) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 9002920916466635718676) (lf 155659)) (node (lf 221199) (lf 9664036880) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 16912908412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722662957) (lf 1004423675128807474) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9597722763) (lf 3178833) (lf 7748524321546269409330) (lf 9597722763)) (node (lf 58827831877675) (lf 900819991233216536) (lf 58827831877675) (lf 58827831877675)) (node (lf 12470404365078690807826) (lf 13825065024) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3441023) (lf 9003002010946742485066) (lf 10403094675)) (node (lf 103915996995733) (lf 102265050841116) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191345281055680184474) (lf 9150566958536455831630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 909835981346619400) (lf 8389615731) (lf 8389615731))) (node (node (lf 828750302635278484) (lf 13087719478) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399583387) (lf 131954818023468) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241477) (lf 1044957718492545036) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 8117414146134136815628) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 6936804525309719674918) (lf 7158066364012550996100)) (node (lf 1826967) (lf 900822189719633936) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1080963973643763766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 1098983324787834936) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 3277149) (lf 7305793459875714990136) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 1080947480969347096) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810581) (lf 1117024657037197376) (lf 1810581) (lf 1810581)) (node (lf 139104933028021) (lf 846753699786227720) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516071190675) (lf 10939990040) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 113260167282716) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297944732) (lf 122608700391487) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 1062977062656868360) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 138546787147840) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1135043453861691436) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1004418175557320724) (lf 15638257863) (lf 15638257863)) (node (lf 8657838145) (lf 8560235083095773691916) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3391803) (lf 9003074048749571244070) (lf 1105927)) (node (lf 10805813393) (lf 138548129792016) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 963870382258569270) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 1004418178778546244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3228009) (lf 8707908139066776682552) (lf 3154239495)) (node (lf 11745419407) (lf 9150512885654113337368) (lf 11745419407) (lf 11745419407)) (node (lf 16577650899) (lf 1080983770759037018) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 1044916484389896200) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 100067638165548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 108864469516296) (lf 942183) (lf 942183)) (node (lf 139105067180221) (lf 6936723446222775697420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569877) (lf 16644595832) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 11677728814) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 882810541465698342) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457287) (lf 6936741465019331723284) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 9002893906963499352106) (lf 13745036271623)) (node (lf 1324114369164197927) (lf 83567179038744) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1071978770998051014) (lf 1135017069743407162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1062958376529264710) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 3375481) (lf 9003056046445689634876) (lf 18143082815497)) (node (lf 1378164162030886930) (lf 1116978477548273692) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16711753881) (lf 136353804124246) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259417144) (lf 990889780730806280) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 1335340) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 102258876825644) (lf 16711622837) (lf 16711622837)) (node (lf 1925283) (lf 860278797688422412) (lf 1925283) (lf 1925283)) (node (lf 9445872510601273245884) (lf 6936777489418304241676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506840682645) (lf 1135043456478969976) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 12080382016) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 860290894329774122) (lf 7449960523) (lf 7449960523)) (node (lf 3375385) (lf 9002839851673342902292) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 8560280123490093989908) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 900815592649768976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 1080981570393604182) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429734148749317144620) (lf 1098983324385181746) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476787339) (lf 3227987) (lf 8707854092572713254962) (lf 11476787339)) (node (lf 10994736881380184383498) (lf 819738701508034584) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16309248211) (lf 16107044928) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867109) (lf 1062972122370768988) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 8707854110164899299410) (lf 12013756563)) (node (lf 134702859493557) (lf 109961632284700) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810525) (lf 1117010363385905238) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 945866977925742600) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959660571) (lf 102265520652346) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 14630469676) (lf 138001260109979) (lf 138001260109979)) (node (lf 1099008067021611204) (lf 1099000914021089292) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079)))) (node (node (node (lf 73733) (lf 3522863) (lf 7305757421183091310630) (lf 73733)) (node (lf 1318945) (lf 79171280175120) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 927851486615552054) (lf 15638012101) (lf 15638012101)) (node (lf 7449960495) (lf 1004413780195098684) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 3408225) (lf 8560172056890246201400) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 981894680130830360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443482309) (lf 14362935382) (lf 16443482309) (lf 16443482309)) (node (lf 139104664461493) (lf 990868890009567240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925139) (lf 1134996726496591896) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 105012755791880) (lf 778327) (lf 778327)) (node (lf 70926889492573) (lf 6789068428839538032652) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1286173) (lf 138551888470140) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 900822191732899886) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 1044957719029415956) (lf 16577781959) (lf 16577781959)) (node (lf 141304157634800) (lf 8707854071681992327180) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 7231952432688632627242) (lf 4764803079)) (node (lf 1400995) (lf 6715317487938654404632) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 1044957722250641476) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956871) (lf 3195245) (lf 8117450201319434911804) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 9298140881439586730008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 138551887888480) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 882796790993436680) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 1080971123422527516) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558553) (lf 1474604) (lf 35737953558553) (lf 35737953558553)) (node (lf 13060808272824844976194) (lf 120952453586952) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 141304224653533) (lf 8560036924712169029644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 113260637192270) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 100067638247478) (lf 516143) (lf 516143)) (node (lf 16175145189) (lf 1004413778718703654) (lf 16175145189) (lf 16175145189)) (node (lf 3293449) (lf 8707628896098669903892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188963496369373188) (lf 3211591) (lf 8560235099588448108586) (lf 1188963496369373188)) (node (lf 15503581351) (lf 1116976278525018136) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092016033906830) (lf 12483035194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 945866985240674378) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 3539321) (lf 8117513256112264724548) (lf 10805715085)) (node (lf 102816485367955) (lf 837768497206870044) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626206978131) (lf 136354072559706) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554745) (lf 990893079265738760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759301641) (lf 119857706909740) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 1116994970222805036) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 860285394758287372) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 6936804511016068513804) (lf 1007735) (lf 1007735))) (node (node (lf 103914386137229) (lf 684626312492679184) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 1638580) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 945860936517435434) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 7748479269057321205780) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 9003074038853966594068) (lf 1204359)) (node (lf 1564833) (lf 109963243552784) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 138550545711200) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091627) (lf 1004411580903374904) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3359063) (lf 9003074055346641010738) (lf 13624500363)) (node (lf 837765199679471754) (lf 102264782405656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728709) (lf 1135020364117164096) (lf 1728709) (lf 1728709)) (node (lf 1675407238955417700) (lf 1099005865245966440) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1220629) (lf 10939924496) (lf 9003074072938827055186) (lf 1220629)) (node (lf 1098981675520925874) (lf 1116978477548437532) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057693) (lf 1117012562409160794) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 1098989367538040840) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107127819) (lf 1335360) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150619963546) (lf 16912449580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 1004400583371014164) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 7748524300655548481548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 7453367402570055188518) (lf 4630618117)) (node (lf 6509830173) (lf 981894679593959440) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 1135017069474971702) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 1062954528037240892) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798154) (lf 3539297) (lf 8707755016679445807160) (lf 85771571798154)) (node (lf 61026049777679) (lf 1135017067461705752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 16644636792) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 765693303332175880) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 878301993364799516) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 1116978477548699676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 122605478772744) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 7453151215494289850380) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 14362894422) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 1116988373153087534) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 860280998456541222) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 9003074034455920082956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 7231970447087142141994) (lf 4765048839)) (node (lf 160535408902148) (lf 85772107743256) (lf 160535408902148) (lf 160535408902148)) (node (lf 7449731143) (lf 102261024358458) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107241) (lf 909835989198389318) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 3482023) (lf 8707755018878469062716) (lf 13892706443)) (node (lf 1974417) (lf 9298275989428408090648) (lf 1974417) (lf 1974417)) (node (lf 1761481) (lf 119860592590926) (lf 1761481) (lf 1761481)) (node (lf 2039929) (lf 846770192460890120) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 12080144428) (lf 10268893331) (lf 10268893331)) (node (lf 1405158271937331224) (lf 138550545711148) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876163) (lf 127558314950664) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 6789167508031340363788) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 119857706958938) (lf 86322065875085) (lf 86322065875085)) (node (lf 70922862534689) (lf 1080963978207559734) (lf 70922862534689) (lf 70922862534689)) (node (lf 136905372803273) (lf 1004423674323501094) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326221) (lf 9002812830075578630164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 9003074050948594499626) (lf 1006739467)) (node (lf 1515687) (lf 819754098428919832) (lf 1515687) (lf 1515687)) (node (lf 7584096273) (lf 9150566947541339553850) (lf 7584096273) (lf 7584096273)) (node (lf 16577896691) (lf 1062960575552520266) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 3391869) (lf 9003074065242245660740) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 98966516269084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 16912449632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 990895278289027080) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 95662008434734) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67623924949035) (lf 113254932676652) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 1004411577950584844) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 7748461250260765179916) (lf 2105591) (lf 2105591))) (node (node (lf 6936696433977169445004) (lf 900805697044971536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178127595151426) (lf 131954818580592) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943819) (lf 1044957720505810986) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 9002857866071852417044) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 9002902902068126203924) (lf 90119)) (node (lf 8117414157133615890572) (lf 837748699420786704) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369576645) (lf 1474656) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 882810542271004722) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885902347) (lf 3293515) (lf 9002857882564526833714) (lf 2885902347)) (node (lf 32438747504683) (lf 1116991673835913240) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 131954818023488) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 1044950575089516626) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 3359103) (lf 8560235117180634153034) (lf 5570256915)) (node (lf 103916265447603) (lf 9150404801462079504412) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 963883576398102606) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 990899676335603720) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780629) (lf 100066497396790) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648939) (lf 1638444) (lf 103916399648939) (lf 103916399648939)) (node (lf 827461) (lf 990868890009985036) (lf 827461) (lf 827461)) (node (lf 2056431) (lf 7231970430594467725324) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3457325) (lf 8707628905994274553894) (lf 1597579)) (node (lf 1826971) (lf 1080962876280012816) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 963870381587300406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554573168874) (lf 1004423675531460664) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 8560136028093227171896) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 963853888912883736) (lf 4094009387) (lf 4094009387)) (node (lf 16443400341) (lf 131948912312384) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 747674506507681800) (lf 16443662517) (lf 16443662517))) (node (node (lf 1243008891726479364) (lf 83567380365336) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1499191) (lf 109961632546844) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 122605479125012) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 1044956066809085960) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 10939531328) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 136347495694380) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663)) (node (lf 8658034753) (lf 8117477196528920117260) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 8117513239619590307878) (lf 13221601413)) (node (lf 6509830161) (lf 9664462864) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 131953610063926) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3342691) (lf 8560280143281303289912) (lf 5301739535)) (node (lf 11745452199) (lf 131951596797976) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 117661166731350) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798647) (lf 909808493555515400) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147990677) (lf 927848736091652124) (lf 12147990677) (lf 12147990677)) (node (lf 135801968320663) (lf 837765192095219756) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 105015708942344) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 9002677717688710758412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521677) (lf 16107462768) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551150198940) (lf 113261375242286) (lf 138551150198940) (lf 138551150198940)) (node (lf 1621361844068098148) (lf 1004403883113906214) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3318163) (lf 8707610881700160389140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 9002857878166480322602) (lf 13355901063)) (node (lf 56628540203047) (lf 98966247407640) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 981894682412531770) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 1004423676470984774) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 3309941) (lf 8707854098070271393852) (lf 1187857)) (node (lf 1378133375436873746) (lf 10469343260) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 2040009) (lf 119861129461846) (lf 2040009) (lf 2040009)) (node (lf 13872528070710259515496) (lf 1062942977795899400) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 4496818220) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 963870381587218476) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 134155384815624) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 8560054939110678544396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 131952334995552) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 13423247424) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 1098983323579875366) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 8117396136133673811988) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260709) (lf 8117513229723985657876) (lf 9518817189505810874372)) (node (lf 516123) (lf 981863889644126224) (lf 516123) (lf 516123)) (node (lf 1630279) (lf 113261778042958) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1044940128856637490) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3211601) (lf 9002902918560800620594) (lf 10403029131)) (node (lf 58827831894059) (lf 100065759117336) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512451469747699730) (lf 14362001472) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 1099000918718709842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 3473791) (lf 8707908148962381332554) (lf 12013707411)) (node (lf 134702859460787) (lf 837755299040804892) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956933029675162) (lf 981902372954128470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 990900775847247880) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 963877534855512118) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 138551887888428) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 1062954524816015372) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 8560136003903971360780) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3440943) (lf 7231952430489609371686) (lf 1089541)) (node (lf 1564815) (lf 9297996761853464100880) (lf 1564815) (lf 1564815)) (node (lf 13490512069) (lf 1116992771199598646) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 882810542942093372) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997285959254020) (lf 3293533) (lf 7453367412465659838520) (lf 9887652997285959254020)) (node (lf 4094009357) (lf 1134990677303099416) (lf 4094009357) (lf 4094009357)) (node (lf 2007237) (lf 1135039055815114816) (lf 2007237) (lf 2007237)) (node (lf 136905641205941) (lf 882782497342062600) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876947) (lf 13087473688) (lf 10268876947) (lf 10268876947)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 107764958093380) (lf 1826911) (lf 1826911)) (node (lf 68727732084829) (lf 1099005860212703240) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 1638563) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 109963243798574) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257831) (lf 990873288056496148) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 8707809035685718540300) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 6936777505910978658346) (lf 1006706695)) (node (lf 10805780625) (lf 8043708236831480463376) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 8855401025763917086774) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 990899682979577924) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3309929) (lf 9003074058645175894072) (lf 5301723143)) (node (lf 16040452263) (lf 963853889584152600) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 1135026966287581274) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 1062930883167813640) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 89620667432988) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 102266661453868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843843) (lf 122608834625544) (lf 843843) (lf 843843)) (node (lf 139105067049149) (lf 7231871351402665394188) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 16912769148) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 136351119769646) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 1004410480183771174) (lf 16712016103) (lf 16712016103)) (node (lf 3178761) (lf 7231889370199221420052) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3293509) (lf 8707755008982864412714) (lf 13745036271621)) (node (lf 1324114368627269638) (lf 109961363685400) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 999912930287337614) (lf 113262180548666) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 1062972120894373958) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957193) (lf 3424633) (lf 9003074060844199149628) (lf 1140957193)) (node (lf 102816619602099) (lf 6715398554930970476572) (lf 102816619602099) (lf 102816619602099)) (node (lf 136353804779672) (lf 138552827412566) (lf 136353804779672) (lf 136353804779672)) (node (lf 13872528070710125199416) (lf 1098976173398310920) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7896026202252887867526) (lf 548908) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614280857) (lf 109963645501484) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990819) (lf 1004393985764278284) (lf 1990819) (lf 1990819)) (node (lf 1056891) (lf 7748434228663000907788) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638221) (lf 5756068777307456864272) (lf 103914654638221) (lf 103914654638221)) (node (lf 614467) (lf 131953475846208) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 882810541734133802) (lf 7449960491) (lf 7449960491)) (node (lf 3408153) (lf 7231970434992514236436) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 8707854076080038838292) (lf 1335429)) (node (lf 1319067) (lf 95667175669776) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 119858847809626) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314407980) (lf 882810542673657912) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624270987) (lf 3277139) (lf 9003001997752602951730) (lf 13624270987)) (node (lf 102816082649227) (lf 8855256894083166552088) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569875) (lf 16643981376) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 9003002015344788996178) (lf 14161240211)) (node (lf 134702591025301) (lf 10469507100) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 1135024762163822678) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 990902974870536200) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 12483584058) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 786476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 860278798225293332) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 8560172032700990390284) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 8117414160427787976742) (lf 4630585349)) (node (lf 2214830105) (lf 1134986279256588304) (lf 2214830105) (lf 2214830105)) (node (lf 127556839325892) (lf 109963377377334) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449927727) (lf 1004418178241675324) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3440993) (lf 8707746009480191049784) (lf 702640716170477700)) (node (lf 1433647) (lf 109961364111384) (lf 1433647) (lf 1433647)) (node (lf 14832672917) (lf 14631370842) (lf 14832672917) (lf 14832672917)) (node (lf 16980549813) (lf 1044912086343319560) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657349) (lf 89620667007004) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 136349911810076) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 81368088477704) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 6936642381429482881036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944730714125) (lf 13825761358) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900736126696767516) (lf 8043618181331607306286) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16577781927) (lf 1062972117538930708) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 9003001976861882023948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8117396148228301717546) (lf 2617368583)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 109963645550650) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 1062957277017636932) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745239183) (lf 3244397) (lf 8560172059089269456956) (lf 11745239183)) (node (lf 1433745) (lf 1116976278525444120) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 1117024662405972080) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 1062940778772611080) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175943) (lf 1116999920441557020) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023607) (lf 117659824472108) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 120959097602056) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 8707610877302113878028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 109963378065462) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 945860936248999974) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326217) (lf 9002776801278559600660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188963496839159814) (lf 3227975) (lf 8707854088174666743850) (lf 1188963496839159814)) (node (lf 12282290311) (lf 1134990677302935576) (lf 12282290311) (lf 12282290311)) (node (lf 7584096335) (lf 136351925076026) (lf 7584096335) (lf 7584096335)) (node (lf 8255332435) (lf 1004423676739420234) (lf 8255332435) (lf 8255332435))) (node (node (lf 87970662170764) (lf 3187075) (lf 9003002007648207601732) (lf 87970662170764)) (node (lf 133603213615283) (lf 98966516006940) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278171) (lf 138553095848026) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 1044936275599491080) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143619751945) (lf 10939531308) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 1135009369000722476) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 860290892316508172) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 83572547584016) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 113263120908366) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 990896932791222314) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 8117414150532183326740) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 6789167522324991524902) (lf 1335431)) (node (lf 1826977) (lf 12080775184) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 8043618185729653817398) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091621) (lf 909832140437930040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7231970454783723536440) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 837753100017549336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2007251) (lf 117654187327552) (lf 2007251) (lf 2007251)) (node (lf 139104933028083) (lf 1099005867393450088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496389) (lf 927831143100301328) (lf 8707908158857985982556) (lf 15944596496389)) (node (lf 9002857885867424759956) (lf 1134992876326354972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846489067610) (lf 9150666044325327929434) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 990907372917112840) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 548928) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1135020364117164076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 860288693830090772) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 8117459182130410602508) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 172037) (lf 3359031) (lf 8560172046994641551398) (lf 172037)) (node (lf 2214797329) (lf 109960827240464) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 113261912113206) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 1099000917242314812) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771370446980) (lf 3162467) (lf 8117477220718175928376) (lf 85771370446980)) (node (lf 11142112669538808283150) (lf 113259898847256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003847) (lf 16913072252) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 801722100888010760) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 878304192388087836) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669463) (lf 1134992876326617116) (lf 135802102669463) (lf 135802102669463)) (node (lf 8657838173) (lf 105014500835336) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419804) (lf 7748299120674179547148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 14631329882) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971869) (lf 1135002771931004974) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044900) (lf 1004396186532397094) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227907) (lf 6789149498030877360148) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79187223900077411688054791) (lf 3473729) (lf 7453331375972059414570) (lf 79187223900077411688054791)) (node (lf 19596607492) (lf 8043483061248158040088) (lf 19596607492) (lf 19596607492)) (node (lf 5302181903) (lf 1116994970222854202) (lf 5302181903) (lf 5302181903)) (node (lf 16175194349) (lf 1004413780866187334) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 3539313) (lf 8117513251714218213436) (lf 11745222791)) (node (lf 16107552912) (lf 98966515843100) (lf 16107552912) (lf 16107552912)) (node (lf 2040023) (lf 13825212494) (lf 2040023) (lf 2040023)) (node (lf 66528440393833) (lf 882798990016725000) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893319) (lf 100066497314860) (lf 10268893319) (lf 10268893319)) (node (lf 1405189058262908952) (lf 837769590141796396) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876131) (lf 129755190755336) (lf 1876131) (lf 1876131)) (node (lf 139104664395965) (lf 6936741460621285212172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 119859854442586) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1116992775226589238) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712081641) (lf 1044940128051331110) (lf 16712081641) (lf 16712081641)) (node (lf 3375377) (lf 6936804515414115024916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885787659) (lf 3162443) (lf 6936804531906789441586) (lf 2885787659)) (node (lf 1908903) (lf 98966247571480) (lf 1908903) (lf 1908903)) (node (lf 184725470445646) (lf 1135009369001033786) (lf 184725470445646) (lf 184725470445646)) (node (lf 16846332147) (lf 1062972121162809418) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3416479) (lf 8560235114981610897478) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 1135006072613863452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 136355548954736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 1044938474622779400) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345598996) (lf 11678277678) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94902964506261946789871642) (lf 117653516058668) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 909832137485139980) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 8117396131735627300876) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 85771570872336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 178125514752004) (lf 138551888347260) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 1062954526829281322) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 7453367392674450538516) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p34967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c8fe51ab8f5a46aa8f9c5f323e547161fb91c4a38f0fdc8e351cf8d1a473a8d9c3f7236545c61f59170a2ff16048bf51a787a2469a8dbc3f7236d467e1f9919ea2bf0fcc8af51b18a7246c28a0c52922810b561ed82d488eb14f423a429d84aa0a72150c25505410a7e12a829e881b0fcc206450b8a72142a22ac3f708a9113e1fb844e889b0fdc226513d84ae44f2237c53d08dd11b629e846c88e714f4239434b87b20d2a1a7c3d9069d0d461ec8350873f0f5c1cf439987ae0e621cbc3d7072d09ee129827a8547095415142fd84ae0bf2180c257060112661fc849888570fd421544db8a76136a1a4c3d906910d361ec834c860b095c18242ff84ae0bfa181c25706050a9612a82a4885b0fd4216442987ea10a2212c3f50849109e1fa842688a30fdc228445387ee114a289c5390a25143e29c850e8a1b14e428645118a72144289ac3f7226948761fa921c97e309545f8420784ae081a8bac3d922e948e62c586baa46f05fc91ac8b70fe323c43f8480190020852919c12723d21012918c5630d7548be42288a39176228a420c8f1108148b60308232a457101443788e6a45307247ab52278592025415052258fd2239a911c5b70b5e1c22910c61d0c3e15c290fc1af22a9487603485b90859486e12b871f0e320c1206fc0df01b600b290cc5310f5a150a90bc71d0a521d9a90ac23b074a06540ea47fd90ca1ff2904c2492411484e127818ca4231c7c1cc520f8c7a18ec2b8520d87b205841a4520b916e23be47888ee9d9b3bfc75b81c91d993a96905920d039a073c752520d9d96072475a520b9d863ab40e58efc9f870b1c14f4b118efa1e143b14aed9f862c7458883a315d9482629887ad0a8646b489f51ff87ee18142b84fc3a3fe2e0c1d28b749ea73f0c7a981c9206d0e6e1eb839aa40f085c110818ca40b480412582210401480e182802d052e06b41ce45b38b6e16cc3cb5201849606328ffc3a9075e317a8fec71f0735468e3d891a2a3f701d43eac8cf0f9722c43ea45a5818a0b12197c5a50cea0cbc2aa82710f96231a1cec3d7073947e61eb871f073947de0d2820297e3181404e82a297bf15e42e1429180fe0a425eac6490c8a15c2543c07f052929fe51c8b21014a2e1a201c579080529f653e8a7f17aa0d6c5ef4a7f86aa0d645f84a7d950e29f41ab8a7ea3eb33cc680851719f1100601e8400a3e7022c14a486f916221ba8f8c101007e45b48f7d16502491fa645887e8a3db19a43308796a3d7163c3ae86baa3d321c43f5c8570fd5479e2ac855b0e550f963cf83cf04920ec41f251e58f420f8a8f1c3eb080315fc20051e181de291a8efc5810bd601fc8bf8293103a20228eed1b90f5e1e5a8edc3f50a7a14ec21651d985aa025c0718450906f23dc41b51d7972e183c67e51d5849e474e06c80f6a3a316142c090fca39f046424c433387a60cca8e6c7d110d146ae1e791aaa39700dc20051c987ea018c071842ca38f024c22751c5834e068c22751c38a76059c01681a10465470623e8477148146fe42c882b921220aa8dec21d045e03da8ddc8b50ff323fc3fc51b98e361c642b840c18bfa193205ec0bd002603028dbc09308a146d638e85290ed111c629e80e308e146ce0498452a3631c8424a850ea35f16242fc8624a35b218445cc8bb117146ae12483e6a3530114085802ca34f1c5c0cf8382a34b0f5c39391a38c761e5a8d0c53907ae1ca43cb519f809210328cec6ab0ecd081e3468119060108161028217040d466e2bd825ea33309748cbc073232b202c3e8c8f90fa1464e38f8796a3231ec43b1518f81ce02ea8c6c8d71019462e44e89090fd9462639b8618a30f00c48c2c0ef0155460e3b0862687fb0fac1fe51818e6e1a728bfc03b04c30acc130440587d610128bec86b11af23ac46b517b8e721a723e3c86f0f8e45e6408825c8f871f0c472869ca2ef219c20251758db205b41a6487f90fe23dc433517390fe23dc40451718b06010420246638cc619743cb516f8202049a8b6c58504c145ae11e82150a861ffc48488b2a2d30fc433781010921459e0939165901e1f9e46d87e6a2c702ac23d8614a2c31bc437d8796a2bf011c206515d82a21b040c086ed22b71fcc45d88f2a2b30f4c0a786c3066a1bb441f890911d9455638e850e8e0b024405b461b8dee1c143cb461787ee45522a3c61b0a8e185a8abc5e90c314556302809d08a1453e2a585c09103024416382a0821b052c011810b01ea02da085c10d021608ca40ac59f229e170c3b6c881102911c632584708ed71dac3bd876ca2a7019c016513984ae0c4489c481b8a7a11c23e5c7cb1035454640c887b916221ea439c8f710fd1ee63dc8872a29f00048a6c59f04dd452e439888191ee232240ec8f7103921d643a8880912f1f0c44b51498b3a105a465c5c30f7b1ef446548398f8620e243ac7bd10e9205e47c8816910f1f1c44351478312052a40fc8f7102918ae475881e82d7093405a81fe82cf059c0b5802c8c4f18ac2ac8626a28b05a40b2802ca287057c0ae802ca2831c740d3850ea27f0f3c1f2513d8612043c180513b814a03c289cc10f0d060c0289bc2190442080a89ac1a3034e114a899c21b0446080a898c33706e544be129856305f609ea896ccb908fa28e2895c06100ca08ca1ffc3eb07fd44a601a803f00763a92893c24907c5) (ReplayFast.packedGroup 6 0x21648a088a11056212c24282c10586015c106821106fe0cbc98284730efe4b948da5305881e106c2648ceca5430a8432192a0a5d34ba4981ccfb25fe4c0623b8ce2a5ff460467f52fd8c96038c23952bd82b64af297dc3a3050e498297cc5e505054bbe0f5810aa5d34ba497752f7870a4bc489f52f584924bce14383a30e2e067c91f838525e3213442d52efa3024b6c975c24d23a54ba68c092eb25d24a4c976c09110bd4bae16b92daa5d318248c092e7814233fc63b8bcf192e20845cd485f8bf60a82410c63107460a1c15a8821104e20ac42f82c30416490a8c0c2dd23014b8e8df82c2a5270ef494952e1849248fa8c0ca4b19f60b643d8824708f24b84304861d0cbe2f3c6718c97173603148c08c77050e4b7c1d180a1247e2164415884b05861ddc1c2819f19ea4b8c972c3bf18154b8e294853d2282485c2538204a3031c7c1de9180a5c333ec23c87b1197a49b46715181834a47e496b918105414b7e14383a3056a2084413882b10be0b0c3b9913ea5b74b6c52552dd834a47f296dccfb08fa33fa96cc85907cd4b5e1119227073904be097813f00594b2e96581ab05f94b562c786baa5a7014c13852cb840e4b2c17f52d18c060a8a967c7110e854b3667d851d166d4b2e345850ea593068409981fea58f043c17e51cb8a86472c3a052c5908e241a961c49909754b061fc83f70a194afe0d28200a57b1b2419952bb803a052a3f7c7ef03a14ae60d58232a56f144495ac22310351ff63fe81d6a5671fc43e6517b80a6167c8bd52b184461442957c0ab255b1f7443852ab8f7a21a2954d13301ed4a2e1eb928aa54f472c2a152a5875e4a62951c7f110ba0f9a950c60510354a7e3fc81d6a53b0b74313529b883e11ca94cd13f03ae1fec4305269a4d21012343c6870db5470e05a91c2a52f06840d1802ca52b0d041805293834a47e2948c1a102660802947c77d0f0a1da2946c6d10f2d4a2e391839b25131a1c3cb52878c720b0a942c5c325071ef440552818e4e0e7293fc7b71012097293ec195074a075a92bc3b324ad07561d681d4a4f706543898384a4f317ec14f52778f4244fc93ac74311ca216a09bc137025600b2939c287070949c6461926f9142131a46ac7bd11a949b62f0916aa4d7097c934c81310e1499e114818c91a70f8c8ef81808d8f1ca4289457d8d92056c26341d58e2606541e8851d0f3e08f429888b3116a212c3fc88e5070a0e0c0ea81d70e861d042be807f0bd619c407f861511a6207441b880705260bac3638637118149960b0834ca4c7011405c49058ff220023fec7fd120949860cf925f8e2e0e1292ec6a30ec5496e0b0834e8c8319043355241a48244fa92cc1510301495e3d0913ea4ab069c28852538b7210aa928c22301ed493e159924da2fe492e8c68618a493092c09d81fea48f06c43948510a48b08ec921c7ab227d49063f18860a47f1eb489f51bba376075a91ec19703ad48ee0ca81d6a407024c05f51e58e3a144246fc86311bd1fbe3fc87eea3bf1fcc43044fd8e2213f28ecc5430e86472e47288b4a34723943a1519d885a10da8ccc0952303027440d517b8f8a200a8bbc215118945b631f8472a2d718fc33551598f3e452628e8542a277046434683028afb1d042be8742a24f095c9014fc38b0645da086c0450219244e298916a92230fdc8ec490f806a4662486c35922b1242e2be9180921316148bd48ff8afa462247ec2392275100e01b840291f31c6c8d148f784a63f0a2d2c3d50b4923c61e791e491d70acc8ef48dd87d6472a45dc3ed229122c601f916c91571ebc8ce488184aa22021f3c3cf07cd0b0e1ea82c2882b0fb420a441987da106219ac3d306690b161ea82c4857f0f5415f444387de110a1c0c3d107010b061ea82c090cb0f3c89343e3879e0f8a1f0c3cf07c10f7e1e783de891f0fc4247441787da105a245c3f1091512361f8848c89ff14cc27f47ff90ca1ffa431c86510c5214e4328852908f2194423483590ca20d2414c86510511fd643287f4842b22ec10a47fb91761fea445c8bb1115215e45d88aa8fc722ec3f147f391761fca007c857001d204e42b88128fbb215c3ee47d790ae1f5a41ec85710791f1645887c4915f22c445747db91621f6a44cc8b11131017e46e805e90632374418482791ba209a450c8f11141239647f88fc915323fc454484d91fe2132411c8ff1045230648488c08f9324243e448a79212229a44ec9091139212e484884a907f242441f48db91b62392456c8db1159215646d88549093236c424489191d62242441c8eb11051f6647587d8911f23e4447480791ee201a3dbc8f70f6d224e47b88928ef3243c3bc490792261de2463c90b0ef123164888778918724343bc48c1920e1de22aac8c30aa922fe4608554900f22fc2aa4805918e1552401c8c50aa9085640282148fff201c10a47cd900608523e4c7ff0429017e3e6805e801f1f2400747c58f8a003a3e0c7c1001d1efe3df800e8f771eec00747b78f6e003a1bfc3d106fd0e0e1e88382870b0f441c245018a66140227ec53309f9130629a84c0898b14d426244c98a6a1322261c5350985131e29a84c688cb14dc232444187de1102222c3ef088910fe1f7843e89230fc424845438a62150a913c255244d487e29c921ea433092490c521187ae48428aac53922a947fe12a91fea3fb)) (q (ReplayFast.packedGroup 6 0x4e24371890d824e1a74396890c92fb03246ef857b02ae0cac01f825d102221bc25484051b990a360da8dd285170eb45b641578192377c99d83d70f061e441ed9379108a37246de81571b2e0c4c18c8dc51bce1c243728c5f050e2ef20abd389007e21146de93791b9203246ef857b267634ac1e683db1a7e097c4048837135a0c541838de71b821b8c17682eb06f60df41458287051a25f41b5836d100e1edc53c8bbd0b32166c027815702ee1b848bb49ad85060326115821d0656047406488451b7a0a0469f818d1b8a05e454d484597064ddc9a340c986564e2401f80c9024e1f9c4079330819303242c28de70b0e37341958845268a24360da83d7039a0f1c6e448458b02378c2c28de70eb61d746ed81cd1b910326195803f04ba20444868de71bae1fa499d803f2712049c09282371a560f5c1e683d907b61ac435b8cb1135a31846188bbf261206540a78845042a033406487c49baf24346f3832b007e097440887e92712049c9c58dd71b9207342558dda9baf4cec1878dc10cf6127c6eb538b921a379c195803f04ba204443787e91012224c9c4812709560cac9c4803f1bb6146c20284911b9a12946eb490d865600fc12e880f11b620443f4938907b21b8c34e890d16c11b8e33886e31b814e2608080ff1bae4e146e0490d807e16f434d890d02494e1e338803f04ba202441b80ff05d6203c46d91f10d3a1a6c486c79b12194e161eb83d9268704643468304a49b17e43104dd38e5a0f1a571c58d086a457a371c3d707b219b433783050232375a195cd97270a378c99d93430632379c2c286e3065635b4159924c8dc74cec18c8de707ae1cb439b83c703f2376a195cd97270a378c6e9933b26860c346e083191bce19c42c283131b8a0e84695878b07ae1e0c1e683d907b602840fa8b83078e36f43968763055614545a4896716da2d84571837d06f60cac0ec87f70dc61a644748813096209740218dcc8dc7161437188c104b618dc9895385a6764d0c1868dc10632379c338858507ae4e249c293771b7a0aa46b681f5078e1cb49c0d38104bd4e169c4934326760c646f3858504ba203c46d830d1b8219c41eb869d0e5a051c1e35343a67637249bc93431b820c446f385852712097440788db270e4e129c4c0351a7d4e1e39d84ad1bb54e161eb83d9021e0c14336933b0622379c9c1c5850d394e063e1880ea49b374c92653439b924de49a14dd38bd6374c6de537f84b24dee9b680aaa6f30ac41539378a68737249a18d3f07ae35b45b680351b920ddc6de937b01ce4dfc9bb8de2a6ff16048bf8dd3102220343ed88d701620eb430c537d995a0d64616537b81de28229a1c3d716da2e0c9a14a9b87ae0f6c54d8a79050e29b25c1c3d707b64daa5b5cb8306aa2daa9bccde31b7a4dde1eb83db24f14dd609292250d354dce0fa83c0a6e31a0c17f536f80fe02ba6e9c3d707b6179c2f482a5013a374a9b6c7d910194cf63818372a6774cf41408ddf0af64cec6e69269808649a48cd536390de101299dd3631bbe4cf41ec84b11b2e4cec01f919b10221fa4092817109ce0dca9b4c1ff07814d8e6ef83d71a7e00d48cd88110fd24d8c2c8919f22be365c6b6933b024e07249b481b51b92376c3b083c4a6d7024414e5369a67600fc0e58126a6cf04948b2919aa6cb1b741b953639bc6377c3ca87830cd619545fe533da67a4d6c6e68171093a12bc2588dd71bce365c080858526c300fc9afc12526bb459412f535b8b0e4d66021935784be2044437935580860ffa9a9c5ad08554cf66e283d914fa4cf43808282a6a312bc6e6534f97ae2a041aa8be6a67b37146f3934f1b2e4cf4021934b8962373299ecdc51bce0f6453e933d1b8219c42c286dd26954d3e1ec8a7d267a370433885850dba00fc9a5d34b04bd4cf61eb83d905fe0bf4963868301f2365c6f3803f0b0a097c408880f0fd2236c092933d02e21b741b98a7d1b894d3612e934b8d364d2646d880ea68f378c1598d6ca68b12d46ed534386ee36f29a0c6710d354cfe3ae83c2a67b0f5c1ec82ff0cda1a0c34d8de6a6770f5c1ec80f901fe0bf46e05339a45e131a99bc3d10e26230299ac83f10b14cce02187c78f8e0ff2944c68b25114cc601f8258a65f1a8c3598bd4a65b1b040a884c6a65700d42c2932980ea4c9e8ca825ea64b01d48e683fea2a708cc0899152a6471b040a887a5048605fc3f687f3113a23cc26386ed081e4c862de8436a63f06c4394850ea3971e7c8e5531d81a60354016531b832a1c4c1c153198dae0d4219ac6c902b60cd298bc51d03ad4c560a886c109894c4e4098804a6230b843488322a61f145c67a530d908e22f2178d145005a0bc41a651a9812209548d44b2988ee2ca2985c23d032e14648ddd1bb0a854c261ac814f0d860cd28ebd1d719f14c1e28b851d15d14c160b684daa607145c53252ff84860602979c6c10dd1044e08b81130465497e0cb925ea5d32b2c28e8a5ca5cf080c8fb81a305454b960a7815118814a6e0d283b903f94a561eb81a5046549be070863f253548fe0d2839c95bb2b7428b8ad2a25f44bc94a51818f52183c38885170e8508468c0821125b546d613982d48c1749bc42e4211a5fe4ba48c093030a7a036416b92eb19f602cc4e58bcf192e2e6c65e863104924a8494992e718ee182c306828707464bcc91f8cf510ba) (q (ReplayFast.packedGroup 6 0xf5c1ec8b6116da4eb6133828f100d09ae06483db04d60d545a446138e7217ac30953ab908a23a29d4c55b0ad218a270fc3d707b6387a9d3c05300e94d16372869a9b2f49a49c28e4b07e235e4064859f07ae0f641ed8d9705fa4b1c17f80f90046368c3368569007e0a948cd8def1012224c40384910bd617cc2788e57135a391a6cbcd791b2e466c12d803f1b462e0c18693449b2f352440587bd10221f2c064859f07b6014c01a8d96a74b0f5c1ed85fb1c3d4e8e27984449baf167402a8dd6a743204c12d538985564e229cfc25b231b463430a538d80aa4e32711c6151c4623629cec59d273719542e05157815e146c8ab539987b60b7a9cbc0ef00e54e5603987d50b814e4e3dc8416a72335e41548deea71f1164221538d88b2105a8c3c7db230d4e2e2f585e91bf6355c73c53899ae2355c6bf53878b3a170246ac5eb0aea167432a85c111aa185243ac8750885164e01f80351a710326064827f0b254de60fa80be984330841ac8c88a6cf15a415253658e021792746c10107ae0f649c283050d063a329b1c6dd0d354d4603f80811bde355c72351cd806e10148e68072a697126c288534790f6200a714c35906b62d823e3c5610c51164e2c987c71c3715ec2c38e528f8f164c3e38e28977f158431047c78f8e4d642c9934710161ef40648bbf0b2639042ce8e1b0b8539c62ab85610c49386e73880c88f8f03242c98e1b0f8e4d642c98e590d6e03245df85931c8216749a3880b0f7a4d262e0864f0c4d4d1e99d825ea68b37bc1538e2ea67700d46a4531387ae0f6496cc10f06094a168ad817ea4d7193c2e051958bf246da73ec86f07f939a635887089c372efc73e8e1b1cd139f69ac8e7ca2c7015403a4e87807e05e49944e7d9ca635242ce83d9006a015412f881110161f2c3de80750b8605c436e8a7d06e6385a35dc5690d7539d60b893649ce31b9413e8e169bcf379c12f4e6d80aa05e403a4e6587ae0f6472c93711c0d1f1e3e38e299ca6356c021926b11b9387e04882a49bc701fc05547c79bc635246af8e1f1aa2355c02187c71a85387e21c8e1f2665388e409825c9c3f1e2c1eb879507b20f6c70f85610c0e09ec00d829c9c3f0f5c1ed82ab053e350a6f1cbbf1bc6386e9348e409c1721c46fbc81323351f1e15587c69be300dc9b14de7902221bc8f14de38b3a015401a919b1012204440587b90f961ef46ebc8bb00e611ec2e04d9780e61704073864f05bd355e1eb83db1887181404e82a494f3365c247490b806a466a2c9c0c9177e29e42b9858d0b2616441ed83d90aae09ec1eb855900360a942ad801d060a310c0268d57121639c47368df1095234ac01a82ab1cca114c39b890d1cb9355e74e8e991bf6383c24e84b105563a1c9c38db292170f5c1ed82a51bae380c6ff84a9006a355c6fb919b2692242a6ebc59d07da00d46eb8e151d4212742f582ab1d1a097433d93129baf16741f68d57233620243dc8807117617cc2f5845708a239f26abc6710cde12747054c439ac6357c6a68d5b1a8635142f583ed0b3a0aac33888071012096a61fd2830b8129e606483d907b629e42d7843504f600442064a799886355c2748c431aae310c0648bbf1a9a08bc3ca84731a56139c53c8c3f1aa1355e8cf915f081a00bc24e84a91ab634e469a8d531aae466c08081cb22cd36a62f984429b3f2b2469fcdd71891317e404825e988703245df8795045e11cc69f8de31b3e10d40648bbf07b2127425884a909d234ac2738c5f187e399473084f3158633d4621815126121b0499c4c3f81922efc117879508e6116461f4c5f9b5239e462f8e74987f0f646468cdf187e338c55f82430f4a0d5c984883f25b1378e6cf80c9177e0f5c3ca822f079a087411283d907b6467c8af840d0022004c2548d2b04f607fc2b0845308ea32046318bc1186632dc5908cb302b6067c11d863901a214dc41982c49bbf13cc5984d9f9b3e13a42708cb49baf0d541ac8c969b3f03245df822b07b21e4424e84b1095e136c6478c4115820d5413f827d1c52388c6cf8e1b1c5a167408080550cde375a6edc1010cde123a6ebc419091e21e644b88789ba715ec942919a9b9b465412e4dc9870647ca29bc53701a208526e2c0ff26cd37062c28e9c9b7b1ee445d4d97913220426b6c7c5102134fe53c8d2b8f16089424e84a90a1d317e080827d1536387a5dfc3d907b62ef62dc806904f52a6e01f817926cd29e61ec83db089a113c2b0801b04f526b62fc91b2819303246cb935b269524362c0825d231a455a422c81304bd1b8e4048811101a21cc3ed88d722c6110a195c08110221f6c0574157811617cc22240c9a71224346ed832b101220dc40788db007e20443f48127024a211406481571bcd0326064823b26761b8c34e869b07661e841ad8dc907c6371442e83071082370498482ea908b24346ed85870b0a373425a8de686572114458832b1bcd21161eb9379108a37246de82ab0552378c6b6897d8ec207ec1e3490d807e055c6f3858504be055c6f386e30b0a4e2401f8811101e1fa446d890c865700fc12f93310b02378c2bd8ddf26f237243ae86650c4d055e01f84af1b9a161c0ab881104bd055e2c3803f26c503260648ddf0af6055c195803f04ba2044437897d1bce10149a8497d92fa376c0648ddf0af6055c195803f04ba203c46d88110fd2) (ReplayFast.packedGroup 6 0x1a6c2998151037e06dc0e587110f361b0447f82ed05d60f441ac81810fda20fc425889d0f92230419a927b098e0ae42d1890980ba09ba47fc4a91dd9231e3bc85490b0a017c337840b009200bc00988c705660aa47678ebd0c4a23ae16c82a0918f09744048893092213c42298ec709e623aa3bcc05f0a9219bc2c2802f0026012408081091d7e1de412e880f11b6102c2c2869d0e5a18a4767873711d51de615782a91d86500475e405f8a92012401785e700be1de40808ec7118e2024439863711d712a476548c78b0a231a3bcc54900be19bc2048049005e00443bc8ec70b0a02044758809118d23ae2b085e707e2224c40387b7091e12f42098ec4918f45fc12e8ecf055217ec75e47798ef21522402c4a91e511de63bc858500be15842f3866f081200441f8889b100a123c25e842b118e1044659864308d9231e20480110ac212f4215805f005e3c34a0b84a91e1d1de601786bf8b0a211231bc081274509a615988b080bf09a4170802f009218142fc85e70cde0fc42c2805f1aca04040838809101e34ec69b8ecf1d7a207440388db056624244758a870d3a1a6c31b87130f361afc463884d070509a6024805f0212040475f405f8b0a004401784090cde17e43028d65101e236c34d869d0f36203446b85e707e2202440388930ac212442478533097a1c442158ed9056623fc02f80cd89523b8a02fc6c500fe23ac3db83d50c6e056406682690826017c3bc4ed99dce3c4403f84130f6d35968bf825d1ac30aa47734549805e012476881010a923cc4a0994068a93504478e80491da204046b08d65081600bc00b801307e60fc424285f908a613c4795881d112612449e0848d0aa215243368eef27de15c478193ff281a3ba403f8a8705261edc0668ed902b23cbc9f888110fd2049c0df81b7042a2144a0a4f2b80923b44080840b005e20243f2812703963cac9f58258a8230124768802f2822505e0408101039613cc09387e510e6224c22285510921505633b867b0705504e0e5941189523caaa07c6e305663c4e2c0825c9db316bc2d68ed900ba3c4a8bcc7db22f11b8e04085e90dc5503615982a91e623ba4a05c5fb28014fbe15793eea81315a41515407a2ce45fa762c42b1d8950163c6866aa8070abc12e53ff8bf64ffc98f82a2a8030e1c15153ff8ec24fe29fec1c922dd4fee38e850aa7f317ec31453f78cca4fd62fd8624a7e70b1c42f53eb85524fac2fd8ee8a7e315ec12e53ef8392459c12e53ed8bf211429f5c2af0c521d847814f1b8cde04040e5916f0fca1f9c449880f092222c427884f305523c6c77393e98c0a114a9eac33727a94f2e9e582ec8157020405553e78316061411953e58caa18529f1c59f00a609ba53cc66f021229e448553e1870e0c0a9efc0810bd2110a9eec59d00aa105a9c6c59d271921e6248887911754f6e2f582ad150d4f662cf92d2902f16742e147bb902e1eea9ebc7eb02494f561838300a3df47bc8bf53d38d6a1d929e8c09b013a0e729e7c6d926094f2601d80351d5d4e9608482ed279609729b1d3cb04bd4cfe40b880a851b4d6c146497d8f4e0f8c41dd3b70dd120e61eb897c851b09ac06483d707b2381c6bc8da3007e03fc41c83291c2e20ec5c18def26c64cfc72b82ab04ba20443f48127024a06d40b8828d1cb20c541e286ab06e50a3601f826b1c0e03fc6bc8b831bde0aac12e867105194cfe07f933f1cb219c49e4533f87ae4cfa9b1c3d70b0a160472c8e57267f0c5499f483b9c0e03246d188390652385c01f8e2f1076097c2c08e57274a37bc1539330907738bc7038da301fe00fc1ec8811101e1fa446d8127024a07340b88e4f09560c8c72c83730b0a19c49b14839807e03fc9e68e59093e12ac7258e4f0cf60bac41d88390fd2226440781272782097c0e684f30b0238bc72393c31cad4f362c2867104be0bac9e5c83710114f2601f8585051a097a9e3d2570f9221629e2c31526794a6611d9298851b0f5c408880f0fd2236c093828d0d3949a62c39268a7871d749de53c182124f02999c58726654f0633d8490a77f03241eb83db04ce099440287b70bce01ec15253bd8b1e4eee2fc8628a7730e9c5a853b790c623d241ec2ed107a20129dac7a70dd223d443183e6a7671e9c1f353b187662dda02bc08300ae003a732c7b70fc9387e332862484d70b8413585870b0a16046bc8e651cb2395c1878311274a38bc6d18def007e387c153933110221fa409381cd0956393a135d35904d54ebe00a802301753a3600d80ba9ca706d405e4e1f81f23a326cbc015004602fa309c053239909ae1358d97270a394c6978d791c96368c01f8613275e387c12f866f02020fc406483cd1012204440788930fd2236c247849122de049434d869d0d820544388851b032e08dc3cd86ed22ba23cc0298857042a1edc04284fe9c3f039c01f8e1f01914ebe07382e1007e03247328e590616385c70fc25f10221f2c6a4805302f201c2309c6131cae0f6c5c182df1bde193c15585eb273d184e1ed866505bd09ae6cb938507ae0f6489c9313258e19b42b48309061a4d647298d791c96396470b8e2f1c3e0fc46f782a704b62024408880f101a1f2c46d88d71a9200d41358e2f054e39641ed82df0c9e19943098e5684d70324029881f07ae0f64073807104d64ebc1aa835b16be0e9c34c53af8192)))) (q (q (ReplayFast.packedGroup 6 0x5e40bb81731c561ffc18588f50dd6302a02cc53b0a5e106420a805b00b2117466384e719923454689865723e31b9c47788c29993090c3ff9170998f14ec6638477199112368c98e55147612cc6da804109563a4c24f8e89020213cc246889710da0ffa8c9c4af147534de69b8072a2e3117429f89069e3b01742d384169d8f19bc763916e947728ec72a8f1d09523a4c24e8e890a7214f48e38e7b09e614e429e8cdd08b239ac2178cb69e3b28ec72a8d5d09523a4c6c68231043e089c2588db503fe072c07b80ef13fd1f0644b87c09e37220c9ef4a3b808628ea76cc2430f4a150c90586ec9d8b33f42958b329d3f0544121879f246e150a51dce9f0b064d5a27fc6dd09dd048676c8e7b024217a427f8e5514763a4c78d8e8909e63c747628e9f0cde12440068005088a21fc8f14f1d8bd2225444b888310da111400191e29d8b3afc27f8e551e363a24090804102023b1278dc12109fe395429d853907f2473c70884a11b6a010407f8ec59e3a478a51dcf1b147600340018f1d22e128ee8b8886710e6048476c8e7b0bd211142568db51d8a28ec7444ec589fe3954020917110e21fac29d853907f2473c7628e10a2e3048427f8e5523c6010478d4a3b947612246ae812109fe39542bf8ed91cf617a41f7853b0a7a00dc46e886710e6110c22c8e6b243a3784667c0530f6d13fe24e8e89095e3a7c76c8e7b0242182427f87890f0214e425484e91d261d8c2798737199d04860909171095e39528b8c121096636d402083ff0242127c74484b31b6a01040808f1c8243048474984ad02423a4c24d8db51d1204048b847c78aae1f1a8b8c1211d2612a472a80411d3e3c748b841218242363474d84ff232639542c884e922bd464e28a84ff0a720fec8c98141027647a66038afb0a3230128c9ce551d3e14ec29c8db5097601048b883f9239e21c470887eb1d8b03fc092412182423b1424f8e889d8b12ac2598e931db239ec27984ff0142089c92485391b6a072c2748b24949f03bc22c8a4e82433a6c7628e93095a36d40908539036a072429687611c753b168c98039007a3b146da51939d3e464c25891e909423a228f4ce9f1caa160c20288710fae219c4498ed91cf613fc33784f309224f0407c8e11028206242748d5d23d2458c73551e9845a14ec3c7853d243a10941a785630601464e6da81cb0b0a4d740944f2b8a7614e429e844f089a008c2b484989e3b4f5c4384ed98a7214f476c91c71b193c6e2568db49db3239c74d8f171bfa3b643ed881122fd3c5e29c853d013a181422a4ed98076239c74d82b31bc603bc6ae4a938d060c0a27fca930e5a13fc29c852d036a048625684a9093612ac6da8e551d123a7c020917102020482549ca930f261e043358ed9158a3c4623b8ac69db314f455f40cf8196033c3db4a93952612b427f4a93959636d427f875b1d3e13fc254849b1caa3a240208583020219bc76c44ff89fe2a4a787c387078513fe27f8a829e1b14ec29c8900884f14ec29c853d084a109c2b0801b08a93bb61c383c09dc70d441b94ec58962395227fc4ff0f121e047628ee31dd31adc3b34ee38e5a0c1c3ae83131c223a7c6da80ff0ce2161401f8ed9824a3b1e912869c9d8b1e243c08769062a1d8a27fce930f0213fc549878915061d9c1df8ac50a722b76561851914b92b561a6834f05e609e42b84a939d262a4c5628ad38a2e2b2a549c539158513fe749853915062a4c35b84ff15a62b4428e8ad495a7146428d8ad895272a0c7158e93043e089c5498a99828e0802549c22d0f1e14e41df830f069a2a645498aa906ae1ac45694a998a722a645558a9506ae1ac456b4a998a2e2abc54c83570d622b7275fc4b31b69372606892869a2314ec29c8cc199ce145c6774b23920212ea090d1e9024128ee6888a3b09d22c8a51dc53d0a7628ec66384791981344616e8d109afb034431c92e29aab14ec521853b0a7a35546b2c47919b5355629d8ce89a2314ec6748d110a7614f469dc47719b534de3ec87d29a2314ec6754d058a7614e429e8d0f1a2211dc6824b298f560f82591c53b1581240e9348d8c92030fe48e748fb9afa48746b748e78a7214f4463c5f908991d163cf8744900b1ca40d8839c8ef301a492945a3877647f22a4cb29164513fe52f930314c1102e3d89192837f4aac2e040cd842e494202fc05f0a9219bc01785850ef2231c9f785a305c206fc06682a911622024408880f103a224c3f488db092245bc34e869b036e072c3cd87110e86240c47d88571096372427f41bf8b0a19bc017801322fe501c15988090396224c24884f108a612a43718f16819b00bc3bc85490b0a231c9f7866f07e2033445891f11012204440788930fd2236c248848f22de1a7434d853302a206fc0db81cb0f361c4436087431202240c4508857098e13fc04087c500b208542548d54819b168c01787790a92161446393ef00be19bc20580470092004c69b88050fd245bc06682a3070e12a475248058b0a2044473869d0e5a18a46b294011e01168e01787790a921614463805f0cde102c00985a305660aa44028d378566161433781cb1e36049c31487e90e5a239c34e48ff86ea0a8a402c8ff019a0a8c1ba82ed106e238434e872d0c5220122d1c02f0b0a4fbc33788b123e22024408880f103e20dc44987e911b61244247916f0d3a) (ReplayFast.packedGroup 6 0xec2bd82608a8f016c78b85f11b363c5c01d86c51c02015c2568df90dce15ec3c987810cd6195439a854704c3236440982608e6b14e428d851d1a351b9e01d857b0a7214f43738811101a1f6c46b80af00f611542f393e48e670b7c13e82d48dcf00ec2bd82608d8b0acc1548e008be3239c02d45ed821e052a246c4591e39020e737921d1bc9016e02d84ad0105121e2fd82a2882317cc403415584921eb41f391ad2431020e02d80571b56020c2548da50af200f420288670f7211649ee8d3c8107020c02d40ed8ff222d42a1408380ae14f429d8da7243a366469e84a91b4a020c2558dba810715dc029848680b7028402b853b043e089c297853d010605546d88dab1a4e07fc6dd83ef010215dc2468da5007a1014433887110d2207c43987d70fba1ef432b805b088a17b42f886c51b4e48746cc8d3d00a603b43db8bdf00ea09c40a986df0dca1b84208817e8d8b36ec6d88da50aee00f4202886710e60204050821f044e07fc02d845908811a5e24284ba80b7195c2bb803d080a21b446d88670f720fbc693853b0a5e14e427984f91b5a0fe48e78d9d0ce24d0436f86e1100e17b421d88c511461a5c26084c500b6105a34bc53b0a7a341c28c8b3a8caf14ec29e859f0b3a366490e8da68c6f2cdc28c8cfa891b12746d684f3014208c410f85390c6e34f407b848c8c6f0284118821f0a7214f42178da71a7a03dc527415589620552246c0ef1479071e29d853d0b3e16746ea921d1cbd03b601e81c701da02a2208c7f5120d0556208808302aa00f402b8579080a21c4409803d2335055625080570a76392472d8e4d0aee19bc24686dd0dca38640c484ef0ca205541f78637110e200a328c53b0a7a167c2ce85a19b9e487472141559a5a015c36f86e1007619bc0aa8df7113505562f6852f0be2231445184f3091612440aa84c70a3f103c21b44bf9a6e02a2246ce5b0942393433780570aee34b4297848d0a961a6c46588e2891b13cc337857707de18dc442888711b6225c4018697091612442cc859b0b3a1cbc399815524e104861f7812102121f02243c0ef239910fe29d853d1bd248747394427821e0c0a208c08300ae3a5c21384b1014239442bb840510d21ef42088231043e14f46ac85c101ee47048f04427807a12c472844118a7614f42cf859d07d7377490e8e66819f17ec31140838142015c10f8227096636c46d581ff0102020c6db83eb0822109c2528da50af200f4202886710e21f7405781cf019e3682213cdb10142087c11381ff1b5a13cc29c8ae91746073c9838da10eba2e92208c0810826224c2bd803b082220443ed886f015e10140e78da51b4212941878dad0242367220ac49f1b59104e40484118af6100601d825c87d712cc6d88dab010636dc1f582af1b410fae2c7875d05524fe46cd412189e64f02067c75d112621cc1e4849f1b5a13cc31b93c10be636741c38d9a8107020402b85750bd2033c6d684a51b4a00f4202886710e221ac43987dd11ae11141598082819f17a41f7863710e6219c20084af1b49021e341810f06220c0a041c08122ad015e51d80571b1a020c15782a9056638ec6fe8e9b0eba163c9fc4083947612ac04380cf0106015c10f82270a7207fc57440cf896628ea043ca3b1d7e015c6c68a3b039612ac7494083a326395402b8d8d007a28ec24f84ab09663a247498db509e6072c73d8f1711ce37f474d8059855a4dbc95691e280af464c72a8a3b096636d402084ab1d260ffc433889310e6127c744810100ae016473d84f308b212442a8843e80b3464c72a8a3b096636d402084ab1d260ffc02b8869111e219c4498871024201640a8849f1d1204041f58d330a5e3c5c6fe8087019e153420984110922003c27b80830ffe090c11f8480819f021c8c98e550a7226b474d857f1e2e37f42f587930f0219ac51d849f1d1201642598db5008212ac74983ff00ae12fc43688ad10ce04840a8810107d61a44699852f0a7a10544038677084e121c2908d09046e06ec06787fe890f14bc29c853d0a7e230447686e7090e11dc66184e71a19121e68f84e71999109e29c853d08ba121a043d1931caa14e44d68e9b0afe3c5c6fe85eb0f261e043358a3b093e3a2402c84b31b6a01042558e9307fe015c25f8869111e21b44568867112604041f58d330a5e14f40438415100e19dc213853f22e2241c243c6511a15109e29785390a3e346c39a8651120d021e25f854d0b42104424884f5120e14fc32b847e80af21c4433812100b2054451d84ab1d26127c7448e6b010e13cc20a8e7b0d8a015c044c8a5098d021e735886d115a219c449887310e2048402c81512326395451d84b31b6a01042558e93093e3a2408083eb1a6614bc24885510cee19cc26388a51146015c73d843f088a033c22d8089118a1ffc29f82370a41015e29e853b243a3784090805902a2464c72a8a3b096636d4020849f1d1204041f58d330a5e3c5c6fe80571aba05dc02987ff010e003a20ac059147612ac749849f1d12464c72a83eb0a7213cc2438e7b1e2e26b46fe8e9b0bd615fc4034059a326395451d84b31b6a01042558e93093e3a2408083eb0d22048469987930f0214ec29785390a7a123473d8f17135a37f474d866b23c63414433887109ee13d43dc8893091e1534339867b1c220164735921d084e378427380571aba)) (q (ReplayFast.packedGroup 6 0x34431c84649a2b0f7c8df85a49a27093406a82329a1b03fc34d4d0b9b9a01c2684d2890605341e29e80d904653416120817e999b094c1fa85b92371332624f9304998f14642a149ef8476091412089ee9987190c2b84c3f847a1eb49524c1981220a8a609c77f0f0e1d8a5efc53925712e960cb823d03ad2e8e11d927c95af0d5c1aa8ad696771e949794ae9807e3b1a543c53b0a72293e28c8ce6947b14ec597490388ee2e22401c10126c11a6e01f916704bd1686979843f913a23b2208c58f23d61d742b4862288071e949854379858e0a72136c023002a02da130c0331cd9071e2de8261082a071c2508410838f16f4130805b038e09b401a857b0b360fc41bc843f0cde100c6e885a10d1b201c62f45a18bce28f434d8e5e88070de421f866f07e209842de841500b6071c022857b04da166c3c487810a7614e429e921d0b4226b46ea868d100e179c2f98dbf01220a8c401881110de100c21d84b70b2218a405f83bd0ecd200e485826c8d1b09b401a857b18bd16861bc843f0cde0fc42de826100b6071c2bd859b1bca1a3440388c90b411a362f385e9147a37521bcc26106f116862bd859b2736379221dc53b0a7a1682130c43b04da2a6c481827d04c110ee08080ff10061044346843a9207374413680350af6097c40587bd102221bc9af81710b3614ec20285c31b9e1b7447fc42f09dd23ee2bd8a9b00123a1a44ccc3f04bd221601f93ee900714ec29c80f90202126420847c58eba188a373c1f524c51a6e2f988811be5195e01f825e8ca320dc40382ed0bce23fa21dc53b0a7a10ea2cdc59d0b3e16f432b865104da166c25884148b3716742cf87c5087e195c32886e70b3616642a2854d0a5e00cc12f88091022203c44987e911b61a6c24e84108d370404247812509221a6c34e81510dc21c4493847c58cae12bc32846e78a7614f4698921d1a51195e2a293588c2321ac2a7c8d70c2110ee704921d1b85104629d853d1bb2487473143798b7a195a136c53b0a7a353c90e8d4084c314ec29e8e1d243a371a0e3c53b0a7a23ea083c05b00ae14ec29e82610b3e167447d805704c2167c32b859d087e166c2cc854d0a9e165c2a584150612043c29c8045135a071c1368a4f0af60c247868789044e14bc1ce92c7066e34a46ec8dd11b7e372c8ed808b054e01346a0825b006a2024408880f0f8a20743e588db020a041c8f9829300ea01cc1bc80c5047e1ffc48386e10d3509b602280570b3e16742cb857b0dce02446e891db009a350401a825f10221f2c8c7807284c3015c2bd84150612043c786865700b61e243c08539087636547478045135a3a044428de90822052c0fa81f71d2e1d9c27988030bf64bb415b8261227a0c9c136881f11924d22130c55b04c1200e71f8f0d1d1e0fc43c482271c0a0e742f982a7060619b440388031012226412e80050921104629c89ad1d023c3474783f10af605c46b3803500a601d43e7881f04de4f6415b8327227a4bb433684111c09221629c89ad1d023c3474783f1008a015c2bd8309021e1e241138263066e1b9c21f913d258e38141ce866d0be607d4403814b1ace1f3c0b8803522c510ee13e843a8dcf0cdc89e8569110110ee20a81890875154e40f87ce88771054184843b082a154c32b86e71109154e20a805b0aa5221608787890f02089c022814b03ee07d41ce876727520c0a373c415021e016c10f82270bf64bb414f82a1110a0e1c00986e688771054184810f1e1a195c02d87930f1208c43c0853905aa3c5c21d8d6f1bb23754022814b03ee07d46ee87671b9613cc39d8c1888770adc20a865700b6015c21d8553920612c46bd443b8612043c78687890f0201140a581f703ea1d9c21d85530cda19bc89e8327096209b4726881f00863f0a21dc57b08762a1c1f78ae91c7238dc27984b11c62010c7e1881f112609bc004849095d31cec25893591ca12a1e73b873b1c6910ee21d84b11c92238634e8043245510ee1f785390a7a1a7460c8c1311c210ec4034a4f83ea451a473c0910541238e2fd888090fb1f5c43e4897806a014c99446578966105602b84150af612bc9ac8da48aab16448af44159b76225c29c805b1ad610546db89ad1b560fbc02b857b0cae49a46d28591008e103447188bf0aaa1ef444188e71b36022c6d5842f271e369a473c57b0cae17ec935862491c714e402d8d6b082a36dc4d68dab0bce17cc6cd809105421894465c2db0175105602d8d6b0a7214f4473841500ae15ec47186571b76225c1f7855511ae195430888cb0e6e36942548db0947b14e429e809308a9238e2f485eb1b563c5c6cd4415882a182402d8d6b00ae1e4c3c085390a7a238c6d284b51b6228ec6d584f30cd619546858ccd08b210bc6d34a3b8a7214f48e348e7a38e36aa471c57b0cae010c202886911b31ef49cd48cb9cfa200a44bc53b0a7219bc3388dad12023672442c903096e35ea41ec4f31c4117c604880be8a8f042433d883c88270b74311426185b2188a041c66f0d35016e02d80570be2151c1308db70106104c7958e8a810714ec29e859f0b3a020a362d21d1cdd104e29c853d0af63c5c3628413110a179c22644139e2e1b1420948878046052a442c3f1103a201c543867b0cde0dd470980871d451cd6029890e8dcf080c0a5426180b617c42a380570bd63c5c362857b27ca) (q (ReplayFast.packedGroup 6 0x314656b8c5093234c0467f4933932224caa2dc5250ec54ede9db86eaa293017413849a9828e08123cdc79b2291210e3d389a8906320c44215459a76e4bcaa18c841066527ee120823713f548b63ca8793286248b413d545783de094250dcc0b14360d6c4f94a199436302c1ab8a18a8ab0584a1853d385de4f4c1cd54538d860d5c73d545188fa3252a27c41f00d55136179868ea4bb1e1c3bf925c956f080c25681fc94ab29641ab8a54925324ac1ab892893531e6c655499193520d544c84ab395662adaa25c7950f2604448d65429813250a28adc24322b551262b3856d0c99511e3d383e2a8730fd4a1c5445963631741d68caaa88714646485441a8822ce41d38b0ca88349ac1d28c78a87f1e1c3bf85251dd150f62d8842ca6974d2c289543b903e4f62a1cc3f70aca50de06c846ea86b1e943d38ca69cf71e9c73d537d81aa01aa54bca9706ae2ab293dd27b26f939f63d38e7ca86700d48cb8258a86301949f74c4f8d821b0c627542f849208f41218a58a85b346c178542b97fe2fec28b8bf8a85317fc1525427994e090c556542581aa05a403554178aae505aa11c493284306cc683541f955608dc58d541d86b62a02a0dc5792399506664a8c9308ee3232a0bc5590c9931f60cb819518f9505628d8cf098271acc609456b8afe47322b2c5650ad54fbe3ca87870f261dfc9f754138f2a1e4ca08c08f011a08caa06c01100260392a03c063085150062ff82a0a7ff10dc272842ca7fb026411953ef8b6609ea9f5c15b12254f960ee80bea7c30c0c1a853d785de168c9e9c221069945e68bc84eea797004400d80bea44b1adc91253c985ee3a226e1c5171809244e28c8197122503b628e80ed1b854f062ff829ea74b228c43052858d82054494286eca66b183c6064ab388ee2aca70ec3b905ee38724c4c527266924ae495835913114e8e35b8764825b0634096813d26394e7e35b9256a73b2b7c1d28b4e9bcb0e646f2839aa73706b41504c1198221f329c7d38f06a115ae2b5864ca71f08841cf536f808a052a9afc5f50c454d76129825706954d662ff88e6a6af1e543c981e102864c7411953498b5217929a2c5f50c494d0601a91971b41330e3238cc2a67f0bdc1cd5335892a34c2994c1b1078d4c9e3bf878d06da1a84384531b96f20d545b14b6b9c522daa3b8c1e5017d1bbe179834c8dd71bbc3b886eaa62f03941195307847a27ea982c0950541234e0a888d287031c4c1c0530387620d6c47852b3a56613ba971cb5106b6299a967c1010d354ae624e84da95d70ecc57552b389264f3a357c36d0d5d14a62949254a55b0e1c14f52ab979a11e45e352a985de45d2953c16d06a14a9624d85128e8b4a9c3a2527d82b6131243ec87d00e549ee1ad835518a949c61268d06a317462c0c0526b8a3a0ecc71b52578a561d9a929c3610649494617785a2a48b08841a84333829e0cca91dc23d075248ea91bc6c1098d1fbe11b87ef02fd48ae90e8436a44b0efc3b34071a64e01c2718c0551c624e1a8f9c32105ea0f1a8f7c10b02dd47ae36183590dd9478620391cf8d7216528dfd2b302fd46b608a8232a327036404780931a0e39cc23750cb8e7a1ce4865518f892613ba8bcc4a109b5456e3d2818122b61ba2484c8c9103e24228b9c90922e34cfc12f516782da0d3a8b1c03500763ae28abc3bd0ed124262d389089cdf0454737514784760ecc47848a99152216a8a0c03b22f2378a001c03b22f2000a3fec1970ffa4b3a897c67127950f261e4851083b745cc22241d983b208240ed4fc38f0e1dfc9e94c1190820cca513cc11144e11e460d4f2b956232041ad8cbc9d8f0e1c1e34ebf990e30e41aa8ab89d471e9c4694e9b877202fa749c30f27c1234e12088d29d1f183c65f4e8983620e7a740c59f27c61db63b685c09c9b1e9c1208e4c9cfb090473dc3e3276e1bb21e4c1b1034e0f22739c06709a610aa737c389060539b63e780729cd71b0c0a791769c4301147104e658e22230272fc08f03c602fa72ac30d22e93936984933507c539261ab8a688d5f1dfc3c686af0bb21c22721c38d054538fe0fd80bc9c7714ac05e4e37a43246b44324e318faa01ca715c055239938860fa814b004602da058c113093102b6139834e800702c400180ac9c3b06941cd4e13812202ea708cb9d16e20e9c5bd4de9907e37a2704ce65024d381608883009c030e7491f81ad017d154e02993e30aa601ca6fec24d03f937de0df84049be7049c00680ae9bd323b43744de581320a82685c0351a15151e1f885469bc316049cf4dd98cf64e926eac03b280d374601d91ee9b9f17f42294dcd8aee4d1268ac2451a29372e2ba939a9b8b00fc6e24dc780ca44ba6e1c23d262d24461ed89109a4f16a46934cc7847a331a5d2c51917491f162c787c488170f5c2054dbf80724ff26ddc03d080936d62ba939c8a6f0f5429b4d1b82d2346a664c6d9199136b61d792449b4300d49f84d9d80864f226ccc3ad2635365611d925690cb1eb44324d8d8a7245026bdc25704aa35be1e18d67879606941cf4d5d8af22372637cc7508f231ba6a7c0472405350612692a89a7b16a42d587969a6f16348af4d338a4e34ca199c6c3066534ce2498d31834e143a696c78d0f0e1a3c9074d29844208640ff44558bfa1152693c5f50b1215c268fc0630465346e13b834e88cb) (ReplayFast.packedGroup 6 0x1e8c2a188b310962dec638cbb9162e3164648828724bd133e3bf878701121d8c28a82d705ba14943c684cf10b2212c9048b9719e231d497d8bcc95af022456b4c67a85e507a628c2b31f1d31367c882a920c930d61d283af16e130be3d393b707cd30b61d48c5894ab0d6c52a4c1f802e009405f4ba38d6e1d8a56bc7870efe4e8a267cb0f099e1e9c89f4a9595ae31441ad8a94926714944994a5787be218442c87fb2602212c3d38a5725322e8c0cb8c6692671e5432186472366464c23780bf1ce60054a104929925224ca5dbc57b15692eae3d583e6951f11dc659492b86ae0d6c547492992520d6c4954b41832e065460f4b2b98fa2caa556cc3908ee30d2545c3bf0f0e1dfc9cf4a5b8efe1e341b68aec8abb094c14141f7990a321c23b8c82811307dc16e82d70bea1894a0b85890112093c8ea855d14b520d61df809f828e0c92044c5f505ba189435781f7013e0b5c3c68a8b27ae17d431285890c5a32042c8828304c610dc26e840f192e2ee45bd8c59191e0a1c36082c1106a2a8c0a88088951717d416e86250b12164416b81f7013e0a0c9f78069086e32020fbc09f05ba0b5c2fa836d05020d841b58a8b03ee1892545c3530bea18243c3877f0c4a1ad42c88a8b0ece0e841dd8313190210dc26e84bb081e12145518c971926090c5a08c2317722c5c6478b7b18b2053c99184c3050e072c5564b418f4a150c45b88a10982323a592c287155b227c553c82305692a2e28a8761190210dc26e943f095a103c19182e1151632b46178b1d1952328465287a916812a2e5928aa9155a29645458aab154e1e8c5a0d2bd261a331a592cb410f462c941218543184650c445b4b25993e30ac360815116492d06a1a8c2d284e329c199930d0a852c9699c83328abb0efc12687870efe155c2ae855f0d6a162419282830ece0c7409881e126ae0d04916409f85ba027c1df85f50c4a1ad43c3877f24ad07de3c3877f077e1ad43b382d705ba505c06c855b049a0d848e988e703ee4a4c5d54b059142130a32dc7ab0cb52bb6356870895ab1eac32d88df24852b3e1b0935d15a92ad61549140953f48449cd91fc94bf086411480f6813f0b7416b85f50c4a505c2c4809f049e47541b58a5b85065154529c18d282604f405f409f8bea0b7431285890b221abc16b94170f0e1e3404f84cf10ba218445088b9197a10dc207841b08ce33ec90c8515159233b431b815119ea130c242850a899f2c3c267835314a64f5c57692e124863482529ca6318a24b841d78b6b14e9133e1ef83e70f562d0204fcb0f05ae0b742fa8625282e03642c485910d6a157ca1c87870f1a1e9c2678a53086e0334207841b08ce107c9a58a5b07420eec3b0913f053e2174430809f114222e452f8361156a50b4186804a94bf1e9c9f78283062612ec24284c1165e33a46638ce694b71e9c35a87870efe1d9c28a84ad06460c9492982e106a60f9c42e88611142210445c854314b62a5495e8ace94b70ccc9968c4c94a7133c3d38b0f05ba17d431285890b221ad43578a5307420eec3b0913f10c2216445c884b14be0d4c1ad835714b62a7c5464ab5869a086407b4a9f874213bc8ba82e1061a12ec2498a9f198e2ad252fcb0f0f4e294c1d0913f10b2212c43088b907761ad435782d714be0d841d084ef22ea0b8418684bb0926295c5828a9f98d2469c6654a5f85ae0b7435a8b0f14a60eec52f87a7074244fc42c884b10c222e43579417153e0c4c3c691d3050608649f7806922f12a7e3d384bb09de124c54f8b05998e32da54fcb8b18d2332c97d8bc494bf1e9c1d0913f10b2212c42e87f10d5e505c3c68a5b14be04741898d05029a13bc141917908464fba52fc4bb09de124c52bcb2516162bc497d8ae494a71e9c58786b50f0e1dfc3c687670a2a294c1a9835b06ae0c94546811d27ae296c52f913f14ae218252fc3af074a29aa52bc8b90ff6150c54f921514c1294e35a87a7161e0f9c3c3877f0ece145443088b90f4e150c65c44cf8f4e2c3c2fa82dd0c4a16242c886b505ae505c30487870c5a1e3405080f514ae0d4c1ad828304c6133c21b840f0836107c9f793d718fe0e843b0913f10ba218442c88a10ff620ac4258c71023a01142508e5f0a1e294a267c5f505ba18942c48a5706a60d5c1ad80f505ae505c2c886b50d5e155c3c68a8d27ae31fc3b084ce94af03d42fa82d711ce02843d38b0f05ba1894a0b80d90b12164435a86af0ab6155c30487870c5a1e341f3885d10c221643f888a10ff620ac4258b0507420eec3b0942306c20a0c1318e55086e103c20d8c71023a0c3402284a1069a397c287814d02fe294e52981d1041a06540cb82c5176d294e52f8a5714a24bec5294e558aae133e2778e55099d508e3d38b0f07ce217445080f501420b7416b9423099e10dc207841b18e312ec24284c118e233ac5c988211791130636084c0a8470c4c02282831cbe48b2267c0d90f2a1e4c25d84ef2326044c2679422960b1e9c1f388610ff622e442e884101421e1c3bf87670a2a31fc256854306460b84a258b05073a063c0eb83af16d20ccc5394c7f86c2494c141831d008a0d04a0980be960b29841998b049757512c1914b4196820ebc5d54b0fa85e090411d8a60960f2c1c1d383b3161d2c1e63f83a5167d298e583835514c5512ea258304a6031fec59b8c7d03ad))))) (q (q (q (ReplayFast.packedGroup 6 0x199431154c1820203fca6054c38ce219bca60ce0d1e1a3a123a2c79f0e8952fe3378490a49b164492648178af636849418816a97b147411e91caa9770f6c3248796a37708f48dd54b98b5a10920d5c1af035552de3ae8628a96b1c8493a85108a2711b4289881aa96352c423946818e4215c422385108cff19fc3408d30a96706c4394839aa947163c2c5866aa4eb0fdc2c794a2835706ac0164513844611a428943e3a4ea0f8aa24d4490ae152c611484daa56311b4237878725611b1e0d886c68e431c843928570a95f18fc40d54ad81b211caa54d4a929294d269a485e50b5a11caa55c09b08a552a626e853119711b462d586d10ae1529e0778c56a94b17dc2fc850aa94717e42b854a18cbe1e5aa4fc03f233552763d9866a88ff223423f540788d2501aa47c045291d526e0499499808a02eaa4bc0930175525629a853119d10ba633882e8a9270234049881aa923137c2f2489191222332a47c1f5240511162f48444a33300c40394c118c7e466442f4c0f88fa11ec60740fb81fa03ec07f8c10a91b28e465c84791965522e9e094899886206aa43c69f0d52330aa42c3d90d9e1e5a9f4c09d27d151fe034947ea9070efc3b55481802e009405d512ba25609eaa3fc5b908514b461c792d0a8fb4a2417f534d8b0a4d32344c6890d0a1e5aa3dc591081951e623f886b912221aaa3bc67f0cfa1e5aa2cc2450f4e51641f3547584720ed405281d6a8e71c7c1cf5471848a51be1d8913ea3bf04cc0a280de90f309141d1913e8cef1eb412483e710ba23bc36086ed02a2477c1ad86c10f5a092429883cf08ee194c0aa83e710ba21643f888a11182341499693150cee13d4080805510f1477e1ad91dea8db2174450932d08f24e1c8a588baa8d716242f246cb8d9a1b2c2b854698f5a091ca33d2a302fd51962fd8c18a8c71ecc91086cb0d3e1c22a18c6c10dd9477e97f91df2355175e16f80e30c9650c423845cd8b9a175aa30c44908e9175e2eb91b8a8bf1ebc3b1545d88364bf2a2ac35b235513ee31c83d50a6621744308859114214dc46084fb0989512e1268dfd0ec207faa24c02508a501e60ff807781420a32000c079000201daa22c3b9247d50fe2da8796a87334f42f24bc38c5e18c45e1543584a60b52a18cbf105a92ba657490b0a85f09f40c65427848a44faa11c161031950861228c2ea5f3094c2b3855f25f14906122924101e1507ea09846ca82f2d4c5f383b117fd25ae09d820092d325a44b5802c8e271c4c1054bbf8aae2efaa09c42b00c6206a9dccb4f27722d723fec239076a02943fe53ef8c0211329e4c5f70c454ede3558708a74714ac3b5539f8f0e1dec33545d38b92174c8dc52f78d6e1daa921c27d06a1082e1d182870f5618c410482c30416083497b4209905a20ac4268859070a082492141298b9617548dc412382520014091533980a635b66b68258995f0fd499c4b07960e51123d4c7a90f3e32ba574c58515d1371e0888dc690871e944214c7d8e3e31f24fdc23f13f54e6e3d194348ddf1b4c377433386b20cca9bfc7232791262639089889c3b1c8c70e45298e3a14a28b3c6d922cd4b761de92dca2a70fd48a953578ec21d6c19253398b6215c2986c7a50a854c068be83fc962b00ec58a46378c6e33d2626d2b918993d8615982ab1ec14af65c88b9708ee2e6295cc2b1257130d65bd8c3515cd329e6538fb8a5730acc1558f5ea4bf195462852579f1e0aa4831522d8302477c1ef521f8136141c0d95141a2822eaa90ac2ef2421475624e868e92072e344818b8aa32f15ec02a8c56a3273e0c1549058995b0acc656517982a2130a8a0c8df0cb52ae6a0b934495672acc55c4a8f951e32ea6d4c08b1b5143362c28c82a03f0abc1538f489d530a9c7544fc3a43e4fb276dc591268939568a192129c930c9419b83229c1715ec2c0858721f1358633786711dd5342e81882ab203d1a76338869c99db19bc34e487f90fe110a39ac57b0e691ad60298d0a8d4b1ad43524cd78f0e1dfc3b28fc30d4b1a949074ccb8c8646cca1b4cad85563aa2548c3571521329e15490789943358475c4c8380a6315a633c05318cd31c62bd8c5698cf160462bc035232e097a060c46701812e8e83582a721b12d0602a805320852cae2c38e2a962b01fc154937e961f4db412c4a8b8b02097a52dcf0121d6436452bc0371c163572529c2ab1db524ce15590548acb2b9458a8b790752315a1bfc195050e0dfa267cb0f18cd04f61ad8ac4825b2dac536408995160b7416b8089025a296c2f184eb0efe1e1c35687630a2a1d941dd83a1027a482465c413d8a2a319c2928c93192a1ea42a188b3109631c45bc412d85ae0b744998565099e0daca24812d05ae0b7449984cf049e02243c3877f174613a428a836b14a6058409e80a10a4a295ca0c412d849e03dc52f812c94af2b94590823b14ae320c3d5929916560d5c5a04c8399ae0d5c61c4ae595ca0ebc1d28b6e95cb2b941d18b0a827b0eec3c393591c0231f409e9206926702243c3877f1746133c274893298ff08eca294933811231fc267824f01b224cc8ea4c7f8f0e1dfc1dd93a2984b0d646124a7596d6392453a4c7d87760e7256bd2b909dd298e15990cc94ab295453144cf95ae1adc1df83bb07420b7416b80890f0e1dfc3b18515099e14941d083bb077e319c6498c97192a) (ReplayFast.packedGroup 6 0x249e156905a90ff0a7404a93fc851f160414748399342267401647bb925e24b401646999f560aa4839458398160d6c54144a384824a8a222c5f908a50f762e785d90ae10f368f7823286fb15b42af862886ef0a9c7b4432f865e2e741d38b70865f0ec41d18c78825b29d409642e98b0e15ec85a42e38afe15e42c19124857700ec12e936d014d0a3e01d82b3281d09c62b6855f0c4109965bd8b9b06b629c212dc5610ab21792104c255286906661ec8165235a054e367834c82733d8483582a91f3104263dd826e800b001409c810902a64d4401d82091b4606642518e06833303241ec81988413054c01d93510272042400280c907ae0f649638e07033306645a682e304ca25746b6419987b62d0a0a9c139021200141eb8d7904d60a345c18e071bde0ddc9b98e2e827300143c5822507b20f6c62f82e91c5e35e414681f517062d7c6f782ab050e395c577887f1072393c2888bb10a322eca084c0051a5e03241e683d907b604e47038699168a2d840848d79051a2e0c08e8def06ee0dec15c8e2f063207d472c8ae10b0a19c411d825b03a220243fb88370f92040c1754109807609649a883d90d322d841ed8b450272381c00283d71012203440f887311ae054c0048199020603fc0848da304e237bc5f89377053e391c72b85e70b024f7c92784450c2a37241d38711041109c672583d90d322d844b083db168a04e470380051a5e03241e6837706fa0aec15c828f1c5e0c4c18c8e171cb21614138832f0b4e39042658b67098a229445087ff07ba230a0a9c03b26a20f6434c896102a51a6609c8e07000a34bc06483cd07b60b8c1948e170d3238bc18983151b460a3472c803f26a222c4404896302a60fbc4ad8e471aae37bc1b5836d06f60df415d82b9124e25e412087a71cd5054e0a980c892c703241ed8967169209943db4699800a0b9417183d707b60ddc6f78bf126ee2e0c14f8e471cae35e42f383ef0b0245fc01d924f1012204c1d393bf169104e600280c907ae0f641ed934304d6392c01d83f10946368c184830d26260c4470b8e2f0cda15a472c829f0b0a09646f78809101e236c09c8699275a2d2234cc3a706ae1a6209cc3d916c20e941d38ae10d3204e47148a6889470f641eb93431c960fc4064826b00764d440808153a6723522002c0c907ae0f641ed800502a6368c146803f26a20ba45a3896304ca096440487b701fe040470393431c95054e00283d716be2d3c00283d716be2db40a9835506ae29ac2758b7482a7001406483db07ae2d7c5a3826509464d4401d896304b220243db815316da047470b836b06da29ac5ba82410f4e519a251c3d7000a2d7c064878b0f0635e41358e070652385c1408e1b1a9200d44fc8e2f1bb22d3c72583170946396472787670e762dda4fcc3d713f12d7e06483d718be0ba47178d7904d607d470383c106520c4c70b400587ae0f645af82e904d60a340028e0685d30284159939126ee395a002c00507b20f5c5af8c5f1c5e0ba418c8e5926764f32174c3d907ae2f4a002c3d907ae2d7c62f8e2f05d2001470342e981f20f5c1ec934305fa0c3472581011b45001600283d707b203fc6d18bd3063239642c2936305d1317e15882a71cae4ddc6f74ab58b0246348bf4a3b8b3e17024fcc31326e521fe6bc948f05192056120824513f11f7642e88ef11421fc41ad847d0f4a4cb40a8943116764bfc2bb805528d918662f586188f7f01fc3db468d88fa11ec66f43798a7614f421894b8820f0de4083853d25790de61bc85810af63a54332805686f3193c1bc8a3b1cee041c34680571ab200d412e880d11ae199474a85e90c291a36083859b0b8223444098da11ab10de61bc8d58894b03bc55a43eba55e23721bcc3791d2e16146c483eb0076041c12e88110f964e5a1bcc37907d714ec29e805300aa0faa1bccd890f7e39dc78b8df900fe1a3472884a51d0a0fc41bc47bf9b120fbc040868d1ca20de63df94c106f11efe01d81070f7e1f648c2468d8076041c2c3842591ba21c43ee9184820f041c9ad8e5086f312e46d84107895e041c6fc82ab054e0aa474a8e391b1237e429c89ad1cee022c74b853b0a7a0de46ee921d084a399a328c87f26a910966ac80550a7226b473b83ef0b0a00d412f8c571012039c3db80bd298207d46d843799bf214e44d68e770be60fbc74b94c30b0a4d6c7288d59006a097c40488070b2e1092083ce971e2e39dc083881506f2362415980811d2a17ec01f94c12986161462f8f171cee0fbc41b87b70ca223dc6ee80531ab119461ba838705da38321bcce97102a53040838f171cee0fbca6185850122379c3468e0d1c3e20dc32882ed0b2e10941ba83791bb9387e01f858518bd1a36048803f1e2e39dc1f794c30b0a0e1c151829d0bce15841638ddd0d1a109629d853d0b36169c02b8e67086210926f3c091102a04747288de71c1a3c3425d4de7902a3a5c01f94c12986161470f8de71d29387e01f8585090e0dd49b182ec902b041c40a8e2700ae17ec2c48e1e99db16149d58cec902b041c6d88e9505662052713cdb10b7a016c40acd8901221f0e0229378820f3a5c2c287890f02089c71c8767055e0ac46c48e9501224bb42fd93f305460adc6ee839b298a015c2cd87c3020e389c37288151ba51f0ea618585298200fc12f869b101e0ed43e154c58b12)) (q (ReplayFast.packedGroup 6 0xfa63cf8542863f03144829474857b1c3c38688be83a71b0c1ab86e883371e143b3418189aa1b6a00cc9cd003213744d84019937a006427489b082fb14ac25d40198032066a015c7a5198d006600c802b12a226fa015c9c50032260c35b815103021b0425e83f307ea0fe43d28243005613bc74b817d23de05fc08e82bd097505f612187a502a214d43f687f1113a22dc98a932d261a331c27b831f128e117c3e640a3a46a4c32015c983030200641fb811d014600ac48b40a384861e940a883e9032e331c28c88b7116a1fc445087f902fa4c5499681d300aa1224077803123321f3c3db80a312310fde12187a50d6e054429a83f307f212ec28a930d116e2284996845d087a0fd41fb80c308be11bc4dc445d916e21044598917063e11743e480c7018a251c72c893a88bb063c0cf893f0b4649441708333127910f6489831f879e3a520c0c019130614ac1f983f90d6e39aa015c47d08f20c7c4aa402782a2341200cc0191305008613d8282803306044e2843d1d2a0dac2748141005600840138019240e25a41d892090a2a145c96089b2887b060427489b4863f3a144a3420f87724afa0c0c9c5033627440c0820f1341084e177831e841f49ac1ad89cc833700ac010802700321eea0c0c02b0042009c00c87bb139a090c4e8879f0e8214c41f983f507ee0fe40c087ed0fe2227445b85430a2a12ec0a38925129a1b1c960850b256224fc1108785128e4cdc26d845d265a25220c0c9d10e820fcc1fa83f903364f3c8f78673028e12ec28a852703021b044de418187ea0fe49e7879f0486150c45b88ef0dd21a5434986ed11420fa40c0820f25fe05fc10993151379084e0198599020245bc3f287b91126201c247863327ba4cb2107c151137906063cf82430a8622dc47786ed0dd222cc45388a1117214c41078929087a06041098151107524a6121879f0a8622cc298817f1d3e084c41dce6513b5083e98a89db0e2213f410788c4887b00cc34988b7114222e41f483f307ee04048b787e50fce1ee4449886d297e123c6ae8711265a231402a93dd1c8a10f43db467384861e7c1f983f507f224944a4815102fe047425d84ef057b14542a188b711de4c84376419b9252090c3cf83f307f20af425d85150a8622dc477819b1b62263215ec11d028e05fc0a7893c8337090c3cf853107d20fcc1fc884103360af44c6814f0d860ccc8f5930902fe1ba407f85770b3e014c08e803322de12ec3f28515103e20dc4038543229a24c44598635266d0af633986930dd1066e42088a104864c540cd817f029e25c20cdc2430f3e14c41f983f9023a00cc25d85150a8622cc45e82bd01fa049c3f28837033620ec0cf897112631b0c1998d490dd1066e1f483f707f21b1c293893f127a066c6679308857b229c28a803307ee0fe427e883b0d8e149c49f8925127a4cdc376833312f24c2415e859901fe013c13781270fd2206241dc9db09ba26ca3a0c9d10d221d04255883b1342255c49c83f707f20ecc935851d231a0d6c38587110a1624c24abc3f707f2255c1d9851d231a1c2c388850b13c525c64c784dd131524961fa83f90d821b0c73b483b8d2225c43cf83f507ee0fe428e894d124a255c960850b048608843c284db12921b044d0930306b620ea4b8ce9507ee0fe412483b12432472c45a88bd0e161c4447288630a1646b449847418d2212ac72391a712e21d0490c8e948e83391c3cf88b5117a2394431874104863a548d6c3b1260645244f147419c8e24c438891ad0e8147be1ad8e94a35b0ec474a51a78a2e26fa8c6d4bd2396090c492518b8766257282dc0d908e93e1682d82a91f0946163d083e0a2931c443d087409b334bc46cc5073844e1e5a835c6cf06953da60d283969ec300ec040927e91d34e844744f17806a388e2c08e2281db1e7c076496185de0d2c1a4878512c1169e2d391489e231c24754c7850ec93a5e1fa83f7286d254629289509d2b008400c802b004e20e2742c3f507ee392a73bc93d279e25224efcea91d5925461fb83f927f525364a6851b0a3a277a4a6c9510a2e2532735c1470975399e177831c9cb3192c1fa83f701c611d272bc22104320802728ce4f21ce0aac8304e4f854e0ac483b4e4b8c7e11b2723c1a72581390617781529c734bc48d34e2f9fe63fdc2798ff49c532a4c89d811522a9389e0d081310401387e12592949c37163c3124e178dfa1ed2706c7550e961e5a435c86b0905381e26584ba9bf31d343e34def8f5e4eda6f3c505097537762fa85f70f2d36c60a7835925fd368ea0893168d77156435d4c5f81ba317a6c4c69f0d5215c206dc3db01b6026c1194d7983ea4dba6acc03d255d355e06c80d308a1352633882ec9a5f00f463cc5790b3e37da0dcc1b901fa049a62fc44b10350106020923297a705448c5932c976718fca1e4bb18db24a9a5bbc41b2959249e86789271f092dd6393839e96db16e413e917504f51f563ea85c296cf180428184528c0b027430282a096bf158c2ad85e4969f18fc211847296930a7406e948a968f0f5c9b94b458a764a325a1d28906092bbe2ad862095c319bc080937489b313642164adb87120c1253ac585280529ae126820094d349ec56d49f98b0e36ea4bcc3d3029e1ffa4b3cac512c73c4455f496184420e6a4aec7a1032e146c94c495b8f4a4faa497c723267d) (q (ReplayFast.packedGroup 6 0xa400f8025002e20e44cb896d048a1e842994331923a0cc44a28479129d0cc648e83310c73276423c89e88663247431c847904ce0e8449b86730662218448a8328866308e413383a10ff60cc44b289a5014a146c91e4331866202948c589dc926f0f1c1334639923a099c1e3867312e625144ec89a31272274a299c267074208241438d7d227d0fde2e18e7500e90cc613383c70ce6082406283d50abe15b44ba893712f625cc4b285330e22065c11c8d950c721e841fb8859029a230435e833113da257a03cc225043a01e268fc0671a3d1ff628d87fc9a4f2bb40ff470f834a1c3a66bc1a5077a29aa667c24b240e07f2665c0e10059331e05a8dfc92a702cc05a89b89153149c0d3895284270ee410944fd832e13f445491469197024497688cb27e91b462fc85910b5a10c42068011002610a4215845308ce1b4439086630f2e17943d7924c91d316144748dcc9253024c02380bb0b2217e44944cc3a68e105a650c08f27c9317e3c6877f0e11171e2b888f90bc9171624b802c8a8b171c2a285c4987f16c4a1f4019803236221eec01907b92f5600c94b496db0064a24468180321a02390c0190e411b4600c86d0835700640d54b4f8032477a594c01923852bb600c92968253006409445cd8032173256dc01928c51b2e00c86ca959f0064a4345d38032174a53ac0191ca91a9600c86a494a7006466b49ed80322b3a4f5c0192859279e00c8cc293cb006469649e38032349a4f0c019265d276e00c931c85e300641784137803204da097c019025d275e00c91a893ab00645ea49d1803248824e6c019241d271e00c9126938b00648ee49bf803246e24dec019228926e600c914282cf00640b3402d803200b22b8c0190ae126d631c8d1492331ecc48c49b384ae094c1b2906a936345541e249ab85560acc7a449a78a3230fa4d0d02705523d5a4cdc2412459264e32f8667131f089483940ed847a03b24c6c24507cd24c63d0893093170ec48c2498580d22db24c1c71d28b525fe6bd8266917f06a445f497986ca390226cc5b509b125c60708b4e92d7045456d4969807629d240ac24910291ea63d687a892b30eec90a49518c86317a06fc019056e082406f494b999652b249ec35b1cf924ee1ad8ea28f3708dc3cd493581c2513a29ac3551c9912e626e89ba84cf099c25c82dd1239099e104853512da0a1c12a826701ce52047af80ef1db912e64b6826704aa082429a828704a6408425c80e70abe15b431290650b02320c76e426784ae0954133921112da26741d189969237270423b89b68e87036440d462186b2213c45b4547932a06544a0453584ae09541339211132d12e610482b705bd0ca64d3891b08f2268a144c4dd2339099e104896d06520a1c144825506fa3134832826729010ca6194899684cf25b4133860f08270b744e3432984ae09541cb81a50ce6099c19485470a3a12e2194c25704aa0e5c0d28329014214d420982670f42063c1cc870b0ce60a2494c862105ba24f2310d2770492253a194c3290a6b25b420982670f42095c12a839707321c2c0d286730512009400b80b7122a4ae442d88e50e8614d42a3c94b0a2e253a29ac7430a6a12e628d89dc8827095c12a8397031e06944a886730512099c4b6820907aa00941298017134a261c4a085330a36104c48d80b70c42029418f8f4d065a3db2209c32904ae09541cb81a5183d0ca6144896d0abe15b412a841318990a26133896d04ae09541d883b512763da44a0426792da095c12a89ab04ce0e8c1d7899b1ed22562133c9ab04ce0d4c4c2836106d60db44c9893513da09043d39447109e2172133c98504ae08244b68329050e0a2418e86b104ae0c7418d899b094e25444c989ab0412094c4f68357097241fc81690a3213e099c2c38546865326ac12b825304aa408482790530652264c4ae920d13da0d6c49a433190b220ac43083d5018a09142d28331042924563d094271b2a24524aec25704a60da48354957910636a24aac1a70a4e49224a9c24b12d5254612b825304aa0e641cb87852489253681082ab2071251e18e84b30635248e2de8282923f1adca41420992fe251c16b891f041211e416c892292930d841a4420984120b644eb494792fe0b644f382d7123d24fea3983c092431e84a38491f92fe082449f891f124124fe4bf820908fa11ec4ea491f88ee247a46fc14703fd196e32d88df165124f649e895313d625744f0493d8f5624f44ac89e5032e4a6249ec60f126e25744ba493b92ca26ac1d58994927302941da895c92630e9ca13420981c6192c104492985ba1892492c55f0ada1892328c08b0be6194248cc5dd22d5245e268842a922705041904673836219ca482c25704aa0eec90846458c8a0b5245fc2f9073d229e00c80cd016a4a5a427c6c3029e1fc442088ef02fe0ccc374811d2621209e0cf8717070a0ad4413884e9077264467d47f78b0e320a3e6c4cb0ef11d061cd83970c06239a21fd431087e4cb237ec6f30dfa1e5a308c54b0c211c3e1de82008cf73584777867b1e491c3611e823b047228d2339c25704aa1ca41cf4621847608e448d45358a3a1d0a298c5890c4113de1268ab6803300644d844db94a63be2244c7b30bbe1c2222ec7af15d910f66568ca087f31e1c3b3401989ce00621fbc3cf032e4f1a1fac6cf069d0fce3e487f703a1) (ReplayFast.packedGroup 6 0x1e043c783a105b60efc5998c930d6e1d8c118811d02820c4c186805b158a0d340a887ef082b0d546224231842232e42738211180e1b146498cfb0a2a070c1d083bf07761adc27d84bb16661cb429d8ce90462087c2748435158a44a407b841506b6291c0e5945919da361227dc4fb172d1b161088c070a7233c45cb81c30a2a08b410f82270f1e14f44bd8147041e08040ff8c930742471c27d830f0d620c5467d834d188a0d5c41e8e2489f7028463a853919e21e4c3c084bb15c619ac3048827050e0b645e642db832e067c59983bd18e9016e332805a842308444b9821111c214e43628add02a225ec4a081c30a2a1e243c086b7099e1d9c1d0862f09f6219442e886108f21fc40bf8949166229140dd853705b62f2a4a4c21112821e244bd87810a2a1adc3b385390c5e070c23c83bb0a322b9c58689ff25ea0b6c579462fa8862c5a27dc35312f61e043c485150d6e1d8c30f861d06aa0d6c116878f091227b462442118d8a070c3c7853904220d4c27d820b12ee07441ad84f50d62122227dc2110d8a13ec31785838b062fa2317c51504220d4c0e187890f021e3c35589450ec513ee28a87a2842308443178517197e084429c84fb09ce13d2317c2110a7213ec27a84e7196d08460e1821109ce18ba4a2c6650e11084610884fb8d8a1e9428a821f044e14e427d81470f460804688820b03a20e84360824311a6219473d885d0fba22848cb932c89f71b140e1894509f625da4a2c53d172211e416e8a0c89f714e460282d90a2a1e243c0821f128a13ec55192f5153a4a4c1de91f725da1da227dc53d05ba355427d8c8d08f228c227dc1510d82090c3d291ab0fba13ec52049458a7a2f1c23c82dd142d24e6526851714891e8e3c4878124491b160e184e90c5f14f427cc2dd291913d69878d0283a3324428b8c98838f13a459041c38386071c0da81d1028225ca0e8c1c7036a25ec4a081c3023a14543c487810a7213e45cb8cf119f22b140cb862f046e324c6d683af10c2301c3fd86b703a21d8c27a805a89f3071c0da8938838f070c0e3814712c913d62de860915a9082e5698ac2838f14e44a089451665070e28a821f044e14e436281ff1282251428a8227043e1b140ff897b129225043c982310a7614e429e8b9719e233e4599862f039a070c0e584f50c12231c4a18d8109e613e46c28f0d0932008c60385a31926121c63a820b15aa2f3422c82d504c6071a27ac9490a2a089c10f86c503fe2ccc0e5894119f218bc4bd87890f021d8c6c886ab19f61e8c27a865500ad13d629d8ce90a2a089c10f81ff12f61aac67d86c10d22349429c8cf10a5e16f424f91f109ea36124bdc53912db253c67e8cf10a362cca4a7c9951672145c59849498a2a089c10f86c503fe250429c89450d8a35ac20a8b971292162431285fb0552366a4a4c2b31b6d24e629c89868d8b24e429c853d238e028428a8793046214ec10f82271292253c8fa896d23ae33f45cb8cdf19e239fc28d8711166608041d08c07041e324c63a820b104e2f3414282d508b21b124b6c5390a2a24e44a4894f23ea14e429e896d0a2e25ea4b6c53d12d9265628c851d19ed25de29c8103820630324a7c7890f02127c3b14949927214e429e91c70a2a1e243c089771cfe25243b186b7129e301a4c3c9451281253e4bb85390a7a471c3c489390f02145473f89490ec61adc4a74977927225dc29c853d09e633cc678897b88ee33724bbc5150f121e0429e8e8b12921d8c4bac6b712bd25ce29c91e8929314e429e91d723ea2524307896d88ee33924a4cb950a2e2e7249cc5150f121e0431389390ece25241df89658a7a257e603894f981211dc60049499272145429c8941017a1e2431387810ece182429e80a1128a2e5c67c8c0705ae0eeca0c8bcd104231d24a2c477166a146467949438ad2156c31249398c4e14e428a853b043e089c2c7875d0c4a08042b085691b2e4f2c24c91db0a2a087c11382010a7214f48e389391286369c7198e63039a377a4a1c515043e089c1008459128314e429e8cdd19be14645964939844e145410f82010a7a36ac71a81cd126f2ccc5968477166924762c88624922b014c02a81c6920b004474648e1950e28f2428c0c7250d20ce2818de68f77407c81082a91e991dde364927c8ee70e9c71b476f8cce5282382cfbd055241f231cc1ef0e09151e06e80e1025d14ce0878d7889fb05e457044b98b0e23821bec30506020c1c40241039b86301a014c91d1302099c01483bf0206250a196c287018a20cc43084b8820725b40148905132e02941338029120a0efc0128017016e0cb427e8209018a0e841ea825704aa0a1c0ca92df1eb635cc1be85810ff61f8c10a81d111fa040c0b99360865b13f410480c507aa095c129825512ca151c4a08995014a0a1c1be8d731eb63d2410a832d029a25244c344fd848a08e44a040298052273a25cc2c30ee621e21bec209050e099c1d0883310a20ca6161877724e500a648e872d06fa0ca413383a104120adc014801f004a005c16f88390c7e09143d0913f135e178433587b31392270427487bb0fba12e21fbc7bd27b20c9c1fb43318a3613f2194c98104ce0cc448283bf136e247423c897713320ca448e8479048a099c1d082090a660a1c3b78dc9105a21349398195129d0cc648e826706620ee431c89b7123a)))) (q (q (ReplayFast.packedGroup 6 0xf1c04483c09d1b14b424d86c69d17012c01649b9856e08240f180b513711176367836508b93a163d7878e9cff365c9b74e7d86c6499273bc5f71ceb1c8c2b84e6b968a1b542b84e658a3a2bea266c4cd097530c66188cb09cc711e46464dd1985637446544e5b8b224fe272cc24313e91a2634484ba929f253c71b4e558e4e15c2726c3db1292472237fc5610dfd391e3ac84c893d327a41ac8c229c8b07cc1284e418dae1b4c2b84e358e4206ac2884e3389a24872715d3af017605bc3d14e258c02132270fc31507951bfe2b486da8deb1bd437f84c89c333c2c8cb90f09c1b1b6c2644df78bf615c26f9c02302dd288e26a84ee93e727cc511932314493446264839f0d8a1b6a346c68d03d6077c6884de7871a02642434ddf871a08ca6eec74d0eae13226e9c8e106e6271637c8707099126e61ed89b9138937461ac8aaa955f0ed45574dcd81124d7a6e1c9150c4602246784db7a2ce13ba6d8c6e521b536ae0f88da79c0e13ba6d2c42309dd368e31487190ae123362a788cc9b371b2c3844d918306061c1194a2b94560eac51b4d898ece1e142dd89be9b0b245447886289b03134c21b4d7d9f9e05e482a4d619ac21e1422e4d7b81221d0414e40b7811e02da618cc3106b22aba6bcce2b214133c667886229ae7098c06486c5068624542b84d6b8a5a1c849524771811e1dc26b3c263019208cc4de87929ac31ab46aec7af0ec935565768a6a9a97137c3bc4d49844634f610d82009a5b1e143bd87089a4b07c40f282328b6f13542db834702de13b436d4d1f89ba4b0a689c251046534460b782329a13167c81a46a78d4e0c92678c6cb0a79338e3a887969937011c05d4c4b8af237da0dfc579037e36ea624c337177930fe029859f272930163d180ba95b7166c13d45398f661c7c30f86cb099214e431e8ada9803043c0164bfd81ea03cc1194bf78af616047dc4bcb86ae302a5e3ca09140a0d5c5094af395e6282a5cac3cb1d8e0c8259ccb3910212d0e0d5850e967300e43f487db1be52a5e088816e94d349ec54b8a689663326c1aa8c4a965b0fd41a785ab0bc92bce5c484791715195e2c2865695c34c7c6214add8bf64ab2055c03b01552b4e362830091bf0f0c46f83c695332a647d182a920dd2a6615582b31ec52a1e0408106947b44ec923890093f304046e849eb97fa2fdc23b8bfa835b06b40d4802c93d30d541ad8c488f131e249e549dd93b603da4ecc21b24cd275e1ec81610465274e6b38398939f093433b49c5849e035c11940df81be0b524dbc2c70c09269603280610465268e11191c5226a190c2394425806e10924ccc039039645ba4cbc3930465262e98c81650931261e4a7815492f7038c8b64977813208ca4b9cb871d1e32ea4b2c36113d5113e228844f0c02143a02bc0571a3d252602b8c3e8b8f015c2e346d180ae1b423b7c0570edd1bf602b86fc928b015ca3e40db80ae036a4a0c0571b45245602b8ddc91f3015c70f48f180ae38321e6c0570799186e02b861a91c3015c9f3487f80ae21fa432c057168520f602b94ba8333015c0cc482780ae34223f7c05728711e8e02b94108d13015c344479780ae51da3c9c05722551e3e02b94848f13015c689478180ae34f2366c05723d9102e02b840a8d8b015c944469d80ae454a346c05725dd19de02b92948cc7015c4eb411380ae044a2d9c0572515168e02b88f88b37015c2d9453d80ae271229dc05722c114e602b86628a5f015c8d2410b80ae042a086c0570219132602b87968467015c11940b180ae1a2405844b78f62177c356845d0f0a1b3456d8764836f03f40db812688c7152c221443b86b619da1bcc6831d250b6e6718a4b08f233ea15dc1c9055e0aea083d17f00764dea02dc48d08b23c6c43b405780ae118c297405785b6132402d8107095a12a49ad8da51cb605e49ad805b020e161499588970012245402a936100ae10ec1bc84b71b4d12e633784b88993016c08384a90992015c934857b0b3614f46a585391216202c3de868d0b8114e66a5891518ad132614084c88a67202c3de93868a5f4d6c6a544fb806a374a264c46326b63862231c05b0952041a230c035274d116e43689f886df004495d42db80b612ac0834231861a14ca116c2ab0c31089e2e88570843f00ec9a642118b0a1a720e1c03519d9056e011849880b714543c4822d0f02089c3c78539038608446788c0700b61214786821f0742056c2d187a30d6e0b6c63a8b3319261d8c118835308c60d3467d8c4509d60d545624231847614e4678871707a21e043c7845b19f6251429c8cf10a7a337c29d8ce90a5e0dbc562815104620f7a22dc23b0a7233c438b83d10a7a337c29d8ce90a5e1b043d3944710c2216442b88c108b614020adc211180e087c1d0805b1e1a121429c8cf10a7a337c5cb853b19d214bc4bd8cfd028e0ee43888c9318ea1e840cf849f09f62b142758cfb0d82118c3628363188a262c0ad885d10c221644508857266e132423085008d8b3c341904463845a1e3c1a9835708c513ee1e7853919e21c4429e8cdf0a7633a4116852f0f1e0544120823111e20d4c1aa8463869a3112118c85d10c2228442b82150986118c280421f8a2a087c1138231153225ea118c7890f023ba202dc211180e14543c487810d8a3ba43628211180e14e4678853b19d2070c28a8789045a) (ReplayFast.packedGroup 6 0x52cc621541188e650163c687870d1e279a547ca8f19711bfe37f84c8a80701fc09045498a922c9a9fec9e708e54fae59a8c9519f249ac68053e78b1e1d4448a862491a71e9c4694aef8ad22bba198cd01192a0cc467953b7811237729cecb99141a11f45cb45b780ca16da99dc03504bd12de1b684b691a70d6c4694af595ea4e726e6c5f9267526e605989b8836f0b746e64039807206da116c5810459074e3d381d280b300f402c51598e464eda11ec23d22b10e56345839489b3019c26c53e58c3e187416e80290ae1166e131859a863f08e418f43eb806e0faa7b0c3ef1ec103ee1e980fa92b70f4c4ad4ab585662ad2178d35d05e1294e1338a52a6534ca491a53df88f22afa9ecca31279f398c64953cd900a24029e3c4ad16214efe64c851d162d32c6421879f19614cae1a6935d13793746277932b1992165254aca951ba1105620a8ac4a54b04541194b07a54a2c1a9dbc2f707314ec613389daa75b1ecc38453ab8d060e6a9d3c51d197d4a96a2092a498ff31fc64253a184760f8e3d083e2a72f1acc4e6539589a244aa832d06506454e461218aa2a6f7026415252a598b22c5c1d68c989cd74a942964b45a5c6302a4e8c61f0f6227444df8b4495771ec413180c904a62aea550ce6b099129de1dd871f154129465398a6d14ee49ac5285301a6022d62575caeb17014de619083bb06094dd605980b500594cfe99f8a6ca6e72e5c5bd8b9d24d62b9a827c1a7209d273e1e589cf07854db69d283e6a6c708ec1f34aa18d6e2a821d2c3a527614d5638f8aa0a6a3103c9964ba98f0e1da2575caeb17514d1e098814300592eb63d387a117594cfe53b83b314a1413e112898f034a413a99dc5910c52103438e801308894ce69998efa87c31e9c1f05337896212bc724530196a22d749358ade927f24fc1e5457f8afe4c0430a532fa66642da995c4ef0db22b5a990ce410b75304e60993208b3703242cd5321a4ba273298ec5610ad21b6c29753178ac246ca989c1e317f94c464a48f2488ab19ac8b58454a3d7093406691eaa61f239c04893038ac24a8421652ff813600b2978cb9724122dea977c577187d13fe25e84fe835706ac28652c1855e0a9c7b252bf9f0e0aa482e4aff95ee0ec457f4d77a6ee35da453c267114e08021d4c3a915ed2c361d183af16194aee1778396a56332e46408cbf24d62c82957d493085949f693e8d90872b0e5408a8304a14f42847789197214d2bd61d183af15e94a9e7ba82a920a5366e30f861d0cce19943658d9b0e8e1dba951c833135906a61ce81a915a60e6294bd06105523e3294ac729269512e67c38f9309723e2a6f6cdf3046535de6bb82a91bd94a360d594aaa3b31e7c8ec528b819a3c6a944c3011add0e461c883c7034e479a73ec2ef1cf94a1e608885f24ff006c216523387960f1c74a9232a4fb328406646d58daa16ea93dd20917d149ce82a82a91eed49a61eb8232a4cf1aaca2f506385620aac8314071806a01c2927c7830f2a19aa3b6c59f0eda4f62810c2ab05624082910c57b187d3b9e9108ee6a49b414c15590a8a49315ec64152458efa501291ec561085948d61e383cb24670bbc1cf522d867205ba912c2ab05663d9a626c57b18993b7615582b11db9488e2578436989b00d47184377989a0abc1bb44fd806613f2910c2a71e0121ae43591e2a18303d45fe805709b142f681890bd218221d62f98874a42b0f2c1e383071d1121d6045845910ea1232813d059054e42a2630d027054e40e258fc0530ad52c4e301829e961331845898b0907562c7a81ac05500a640d2907cc0702aa2fa27a5c2b31e95483675582b31df147d61578f82a3e30ac41598f74a3df0acc85b51ed97f648245f351eb895207fa8efcfad055241d28eec3d902da265c8ba5193a3260acc1558f5ca2a70a7c14e855922a5476e2d586da96270e8c1d88b12865f0cbc62c83ab193131861d783b507523182610c06b15d92aee13c91c495431ec43b24a8d98422aec54683571541472e3cb86c50645471630e861f137e3a5a8e1c74d0bee18a263fccd3186e31fc5934df9a5322bf261dccb7178232e464092f518c53086610835506b630ea6cfc263019209ec6fc8ada993f2aac654932d193d34fe5518c97265a323a495cd9f13d224ac55149e993d234fa8dcc229103546b66ce8ceca35317dc3954e438132390a8d3c38705fe15a460c51a589c21b6c344c7970d11467610e822b031941fe1e5907f078d46362c4907ca30b16243124e55873e1c8c72a5161870e081c2278606994301146505153802610328a6c2ef078d3a6e0488e9b26d5451618383130235450e391872707b944ae1eb84c91ceb14bc73a5127826a00b2878c723073d41aea4980be9bbf1e14835487f9bbe21fa83fc307073d41f648a8622a0e7488c38486cf04f541be0898498965302cc594438f8c060e3a835c6071c8141969a184ba9d131ca4744504f922a1caa266c4cd09dd38ae0f78e2aa03f163c35d86229f9f1e8c05f4f6d835208cc088839e9be7006c6f9494183c61e8c4a0801101753d8e02b842c871f0e3c14f4f5b8aae1e4a7a4c46912813c9602b842a9e3709340ff4f0d8f0a0e2c1a84ee98b361e4a763c4dd02dd3a8e27384e906e5391e3a78e469d3f18743d8861f0e9a3a5e72084c89d2b1e141c5834c9d270f0c17d89d29d1f)) (q (ReplayFast.packedGroup 6 0x16142bd90faa6974ccc8a8d15129014a569d2932ca43f069c286515181de3e1a08bc117243d169e8a885a6a4030c8c25d93cd20c947ee3c2878d0f222a825cfc5f92955045608a830096fb25242b84b73827648024dacc93179a291c4da8cde874f2e7c5be83a716e545f630091b6985b2a8c1059208826f04dc9004a2383d2301230ad17d0c2914e630e8538825304a42758a22961b2c346168b169da7201430b8ed29dff18149a54ed383624a5259fc0530b3e47ea575cb3f15d534be77f8ed31a5e3beaa06d4af291904a60948282a64b14b424d86c69957291c0528b32967f2cfc65583b516352cfe1d883af167d1ff642187fca0bf17ac2f4905ea63702dc9318bdb811a36421abcc0b17da0d5c5ed52f1937e1d92919cc3319020d5c65e50cb878e0c347444163a636357a094c5e117ea288c2f081290282058a4bbc09512ed058e33082dd031a481c4ec919d02c63934239948c825317840948b530cd2172c33085d505ba00a4511824b0252432c1e0912b05b2086c2f0866502e2061c05e9129283a10f409c948d08e61344215804d2649432e511824b05ba02f416c86610436178433294d102522d4a5ebcbd706ae2f9a2d9c5b329c904a62e585d51446092c10e8219042e17843348661281a0e84a27923307760b74014812905b219a433286b71306432c28a8c3b25e148ce16e802924660f1a2a7c54f101948ce89592330f0a1384688544f85b2086c2f0941d8cc20b74a67540d85b2086c2f0940d05ba199433094d1170d503616e8a23049602f20c1c1830f46498a557c10f104d1b1e74486050d8d29965578a6514b12abe1d78aae89fb1b942bb84fca72b1344a6a536987ae4c7c226527f92a249fa98dcdb71a854b0e5bd835b1735433e0949190a1971adc8c84ee7843a4da26cdcd9b0d56513a715c2070975288e51182829bd702f4684c0bb003638aa5b2cb7b06aa2d9220ac4151925322e2ce8d08987b432c867873b21912af66458abd06aa30f2532c3b114c929be98d8a6e9bc33b747734a238bbe288a6dbc5eb1c452c7626f868925852bce5f3941d1815295652a8b0114b20d6458e4a37812e114a511ca23146e2a366db8a8c94470a0c51b86610cd2199451182d90baa172c2778af323262e1a579c2dd00521814a46846d272a2d22511ca370cc219a433282d90baa172ca7e82dd28ae288c16e80290c9e2e0c579932f1bc2524c2f385eb0dce15c46f58e3f0d112e0e9ad94b8944713bc16e802917064dac04886052256288c268887f08da503405d54fd8cca28dca7e9027170d53f62e585d505b219a43308a3705ba00a49b58605225613bc268846d291945f68be840498630ed41d78c30a9f7025c11954f999c61d1c4a493e49cd72ee41438c589c230b643024a2f8a2a483a515ca2b076228ba09ecc93027a33ea0d7ce110a5a3a340d7829c9c233a345898e6a97232e5c5c884791419316e4c38b96932f2a5c4cb4a378bc20a0a517ca37074628ba197c32f1c210eae1d583b118b553de19793b8a9eb04cc0ee8057005953ce24b8d308c2310143088c4aa9e30b74014912b0f0a48faa77c4ad09560c92a5cc933216d49369ad90b2a04f409c158924ca8274d6c84f5379a6f20c928fdd1fb0b814b6635186b30ae1462e18e92d90649305ea0994b895fb2bf45f68c1d2316305a6f0cde1265d53b6999909e94c7298c7c054eba54a0c02726c5ad1e4907560ea823c8c8b48747268644a9d31e042b852a9a5524872a73d3f5268a0b52071c64b01c60b52a72d2810ae1535626489490db547d6720834aa3e347c48fa94d4a9c74a9418251278126011489354e18292449a086c0f30219537e04894dd85965002a6dc9e70e8553660528ba4a9af4a9418154d59eea0acc85454d3947a181440254d186ee533ea4686051035533671284510a0e11ac119506f93ce11b2690c52d20de12ea5d5cbab07ce4e6c6904d13867e344a1e2d31f0789532e1578fb8a99331448754f979f2e0acc87c54c7997e32041d98b20a98732e4a60c155190152fe90d8766a97b324ca5dcc75074e33f2a38c81528e151d6a3a8aaa913315ec2cf8898a5ff4aac50b52b98206483a45fc39f117e4bfa892c58522490dde95c8376a9034d6ca4054b59f9a3f047f888751fe552865d9866aa9172fa457d83b31819521e7128b6d083a1132a42c339071208caa40d05d162a3e1aa3ec7510e8e3a5aa1ec64b287951de9f48470a8eb27d423c8aa4a8e30f9c0aa8859105621465238bcd10a2337a0f9c1f303ce08caa36c25715d9519e0f781e30465518ea2283049bbf1e346ef52318aae48c2952c1112549516e9f38626a6cf0b749b38626a8b318f42dd544f8f221e0c38452698b1e24543a38622889b38942264115822a044493482fea893389422943c59a620f12a1fc7af0e1138962fe8e24944f289ca1f51c18952114c607c49d0a1d29264f394ac944f4704524847919c128965138c0f144211dc5124d599ab236eaa23c53d1bba099a5f9c3b5075e2fcaa21c9f7158e11f45624f399812287c23e8c0699a33344302404380863ce2a20c7af0ecd3a5e1ec8e96a6cf0224478514d87264d9c1824cd1a5fa185a643c325229a0c823b9cc8719b233443b98c6a9e7300ec01f8f38a87f291c66f847b19f150e60d2937aa86b1e1c044907e86630cc459a542da7d2) (q (ReplayFast.packedGroup 6 0xe5428a83e116ba06d455b823507c6055464c8c970f3e18821f1c51519263b141d883e28c4305549868c230c422a8a613caab1856327c917833296bb1eec894852d23422c2492b859f18962d721f0c4dd24021454191839507c246842968ab7046a290c0aa8b7a94872e045d38bad14862e021f0c32f2671018e38593a90f8e103c304842d00360074033806327da0f8459183230a2a0c147468677046a359416d93d91086309c1f3885d1142314c1d892769acb0b6c9ec8843184e290e1f3953710b90f8620783a10722015c72284bb090a0b6c9ec83e110ba22842608a431aca33a2498cb9b173a29c45b88b7b141a2e4c5cb87dd126100169ad800495a753d45694a23817a01145114b7d9816299c5ab932316b11b5e48a8b7c83bf2d440aa8b588297077c0a546458dae163c4ea92750ae237dc26484710db21912522c78d17620d440b48bb29453472ca6a83b70e3e41924adca471496290c522895b14515206a57842ca8ef02340724c35986a12eaa37c6670cbe1dbc8f38d84a8bb13745915451828e083c83253958bee4e5448a483da42a14b236bc6d710794c96744833b23412a9699283c694b3004400e91b493df27bc52c4a9195222a92966d2cd1a054dee28e8a4c8b931724a554ded8b3609ea68cc42f08dd0a963be8d18812b0a949bd80951bd9505649c8a46936b52f44da53c99ff23f347618f370af61292860d15508893c1e78380ef1f2930961ec90c08f131e244824b31984a2cc24cac9952829453604c914ca677161499d4a8785662a1a25bc267096d1b5632386d4a38b149ca7945ff8f4251ba169c5ff05a5300612b8c009bef09546fb4413882600a28b0c38922c146963be91a49b870b746e14d1187ae34426d5c24b1b55213e1ac884e99870fb4661431f87aa0c7a860c7b12389229e12688a69acf094c6b34d7384ae35ca5eac58f17a938363c890c08a730f5c29c4aef95de4f243da8e0ca6df3e4c833c2a920cd30c60968a5598622952980c0ef162930961ad8c24a36b107ca7e4b03908222849968333160545464cb81cf039a3cd25aed1511df507b616f81ed086d2c36056822923692b7e5ae8adf0a3a2d6257fd301161a2bfa443c013110d2d3e1b989bd169e08ca913d4dd099136c60a281330059347e136936e8a6317e42984c35840206840d3849897e717ec9134b0d97e64c024cbcfdf214a072c7ba40db89d2036a457cb0d18690a5e140843681b7250c014950b132e0a5c79c8627115e12b41fc80db0052052409a8a271996206a06dc4b1086e1284128862700523f0c0a484dd026a107c016816f01b60b7a5f0cdb121ad28ce59b83af192d271e2fd8a9f24f1265e14b81471e7122be1b08be090ab4ebc05e929306092096a3b80e2852f54c4140894300520a5c2c8842f0c4a17e4a814297aa6a4ddc79c83232a620d841a989430c4e182416f827d05960b2414b8437076e209405e825100964a94182921b138e0e4c02b48258c2e189c4a18529040a4ebc68f43b78eaa1d2c9ca88f0852f0b7c16482cb050a43ec191872d005210dc2eb847128ba103c20f837505ea1c7c14b93e929aa265c01684f10a4a1e6411a8251005e012c42a84bb036a0284242939d25b622bc1f383b7056a20944508c9f0982514451948af90ba2284260825f102222bc6748523290154de539884f16d1215642a880f04bd54d6a98953385be09f40718a26aa630c9479c550b93c610cc8d7950aaa5f53ec6f98444aa5b098c1414be185062bd613982de87532bd45f083a916a154ae9ad8f86aa5302945aa5527a6b63dda169c2d32609549616882dea9f72e7ca7d8444aa4713741e652c186ce508a68fc52b1a3d4a5e9609296aa4314ac313522b84fe48aa8fdc77d23f531f663e8304aa3f09dc0b48934aa3b39042b889e70ba209e420e85baa60f091c983551b9cee0e724f6ce4113d9546613c834eaa2f174413c8282aa2b10dc5de8282a82b505467e55139f1a03bc77e5511845e1e5440d550f903611bc323842aaa1b352405c550b88da289aa84ca272a0f332c4f3881a8b4339bc0ff44c78d8205442d084c6aa0b151c2395503a0de289aa80d35b21a953fe19d838b099153f66658472a9eb0f5c17e46878b6a1a1a58cc57b11092c06580857d163153960f494f493e727cc60554d193c63a5aa67c7470ea21fba69ec473134634f2a5cc81b144d314e629857d1a2d52ae20e8436964741949238b22a8eb44ec25d543b8f4a1ba24c5c5631202262aa01c5fb04aa16e45de8e771d2d0df61be852c842f088c10b84dd1a412ffe5ff8be717f649ac57c50d389964872868c223043607f2841c22107120d4204bc09727d93366018903320ba420c86890d300a6500a66acd9d21f650ea662ccd919aa11dc6624c278a86055445b94751142213c9968c26a9030554a2bd4511461231631888c4a89f1cec676534ba6961322665c0dd199501860308472a8770974999880921ae40cca1d8efa9a7711cc06e844499d733ac69d8ce887f31dfc1fc541da54a2192896c5191586339c9918cf496472c8c1914d198efe16ea0cdc77d033531568968cba989f313c62a86c91a313f0e7e188c68dab108436a41eda3920b520f0c1ed03c208ca9a5c59b0c994ce69a59338a79b236c10852c7937e1d9a89ed2c7227a1a2e345923ea74b07247d950fb8b0e) (ReplayFast.packedGroup 6 0x1062f0806303aa051c27384e909ba0d4c9cf8437081e0d848f082d921f602544d4948309760ee424285130f3201041c88c45179a291c0f3cc9319d231d42be88a30659010603184dd292a0e8402581b509ce13a41a98029084e49bc2e48b491a4e2bb411a838d03ce30b40e8893925ca0f3c1ef899b10c2290ca3480eb0272010407e8214884f0e8431d8427185a074449c824307be11e416d87dd19b5109e1d081a724aa109c21c93d905b64bfc1ef885d10c2228444584c108ca336a289c66b278227cc4984095828e44a487d840f249e193c1a985150a4e144c3cc809508ae079c1c8864107722d2409c947908091906868837727d252ba1c8ca7316d228445d08b81047e4db42be41e782aa091c2a188b7114234fa04ac52b0a2a051c894863b07220e840f383b91c8a015c2168561012a24c49ec8c45136a33ec09c881518f2514a1c8c645072118ee0aa93d88a2714ac24d814706a600a4335916b0c7632bc4f28e1d060e29da1c6c9890d010756320866903a90df65188155148d075605e81d485eb05542a188b7116a22843fc8b01174a30a4652884f155107c6155905c83ab13a432084e700c61ec43bd877d0c9e0d4c0f884ad09420c4c18481d529660e6c4b6827d04420d44a80879f15d507561a98b0703aa0ddc5f8850b10f1085e5b0815516d107c61b084e90c82139c0f890fb0f620f1c183843704a21e0c26e82d9154a085c302838d248e015c4b682f5085a52bc061935b1e0e256c0df42f58ac2158c9828d20842f19043d887830ef6139c27484dd00c641fc90a896f042d07c603191e106c219043bd87830f6213a4191825109ba0b6428982f705ea2adc1be91ff03e10df6191837d24012ade26e85610b924b5c7698d208a27018c32082d9064613a4273804b086e09443d887830efe1dec26e8353005241949a1852d14ee49bc289846908922a5c5ef802c94ef191449846418bc2190251ecedd1e01260e5088ed91425190603186410cd6493c27384e909ba00a4128843723c22ecc4e6801b003a015ca00896f130629dc0d9496f817a0d4c4b789f316b925be05e937f242a0ddc49841d5973a2b9c4b78b7103aa2e5a4f9d35b027121e64b695008c8b0ddc1428617164614543cf8cfb19260dbe421947083e306bc59141ed817a07c4602414b8c3e18749908c2480c7139c274802900c6052c4f9901f0e8e1d441b983d90d460a5c32282de829713a44f9806306e64e64140843710f2036c3ab874d12920b7c13e802909ba472451e842d0022006c00e81ed06de052c0f58b4e83db1d840f684ba947b0b7c9cc8ab70bad07b60319399050210dc3ab874d12921d8413e89f3085a006c0b481ed0f1a17d41a88451147907b6140843700c64e643ab874d129210b400e801b0ec209f40f686891bce12649f691e495a33d3c1549022956f192c07183bd1bba379c6894a299ce2250c9a286db1bb927ce43c86b710f2018c1b680db077609f4478c5d7144d21e60318626884f08d40ff84ce837f400c686908880c7018c30f861d0bc210dc20786670cbe0b6413e864f06a600a427484e709ba06fc75183d928fa30947208e970ac6107420588f10e3a262c25d811d084e0d440a693d905b620543d383e710ba1fc4450817f246e2b0241ecc0b17ca2df44f98be90f4e21e442e88a1184d06fe396802906c21adc002883d094212b40a3831306121d9c05e8251138e2a7c38e89bf2a5e165c45784b9267254046979257037e336241ec83d0e9a1d8434494d4907b1adc51448399a3a2b449968d0e80c7139c9d4806325aa1f1c2f084370cce197c16c827d0c9e13a426e8ea3250e2adc08e84ad15b220e441e8b2507864c940814b25864e43ec59289df076230324efc7bb24ae167c2e088c9103e4b4c69789de984f302c541932d18052c961a98b7c90732fb459293bf028a04cc41c83c3264a074241cd3bf22664f64a8f94af03a2112441c4b2596f64a5c1d0927a95b300a405e8905255e36c255bc40f17d220549d492d506a620f428a84bb090a302c42183e710ba22842608c02954f348c68b932d15b120f61a9920e87c7213c42e406386d60d849d487c70bc210dc333865f05b2182426e86db250e001448a862907c6163c03143e386a604742568147062602f426783e315d60e4494b896d234233ec6498a47179a2b1463a92e5195624ec07592de87c7133c3cf92e9277e46ac42e87f125ca05fa031c5e121f61f1c9d4836109ba1b6c32780050ede1c2c16c8437250e0dac207865f04fa18241a9802900c6028405e92a3275e24140da842d08ae524c016802f07c60e841dc883d154e20541ef885d114233ec562932d19d12a9e62e8b8117762c9464f483d907a46ac42d882314860ad49ad825f1012202c43987bd1b5240f451d90f294872e6c5068b930fba29c241ecd3f16f6227c7358aa687c70d4c90085150f3e2e5c649881507c51e7e0aa8c991546325c3cf82430c410f866138ca8848f091c72c43919702205452140638cce1f1c9d483610bc2137436d864f000a2454314876f0e160b6421b928706d6197c13e860906a600a4025806307c20e841c8883d09762adca57821b199607fc24b84cf12da30ac5998c93274233f2615c98723b232625aecc5b16f52ade419815b82b6114a41ece45107a149c94d946e87c31c2c26e83232402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa825b4ca990f3e465c21e4b619c3243e253cd123222a3ca453c909496bb02cc594816726f92d3e06a80d9247a355a145c28b17092c967ab859f1f712c8e3ab86268d0b135c2da86850db507860fc93b103c12c063bf87870ec92bfe06084c895fb088ca14948895530b740738973298e2aa257bc94908552bbe5d8931908592b7e133859525e12b660298ef08a1311d404dc09b0a12263a55bcfc327f52aae5cb8b7b115e38da466c5750caa23346da4aa99e0243ac8cb90dc951710cc1414a878b0e4742527ca4f291529de16b951494eb415c15590c8949f48441d443eda06e290c6338efc801f3cb4881805520f2440c84c910f1e5a40641f680ff0be6022c22c8033001e22242214a439e5244048cb911e94274c9c35789e6940b099ca8d49f1927e0e5a4dac2630192508c903879292b7098c064891512b51426284845292b71d5c3a68ddd059e4d2a4a9c30f1ca9244e95392570dca419a47cd48b16b22b7c9048b5091c302641c9940929ad046e5f792091835008627584e90042256c05980b502760b7408d92f914e9046e010813b12b603cc08d80a1051a061447c82d711c2069c274824f98762e1a010c02107b2093c0b08367242604fc7e7895a8d4f06c48ac8d20804326d40a089f10042099c903919d13b213a4270824f05ba1a9c1928953122527c61b589b589d22fd2135d50f151d057e6068e65180d00864ad80f3004205041e083d724f905765e58bdc804309ac27584e92426057c4f89207233a276412784e105ba4be44a982d700420574489c6b927fa2a3a0aec2dd04d613a4275921302be27644f8824f233a138416b802102ba0e8408d8913136a4de418287290f6a2b6c14185bd23b613243168c7f12e632049048249259a514c56a8c3893e309ac4ad824f13b2484c903815f09d213ac1e083d705ba0b5c01094eb127e239c2b0825b0f260a0a4efc9430931246e48d841284d7256c07989df12b6024404780a102360dac49f826b11c1269e5fd8be717f22d4c4d38af893bf13841b583c107ae256c27488e1078206c405f82dd00222a3c4a5950f262e10aa4ebc9c7019d26e635b8626936b4de469049b1853a0a7c00d923c931b0b5c302498b82721e7ca0d843c92b713a44ad49898f0a1dec934418d827606342548d288457431c7f481cb1f01046e2748989049e046c0c681610456088416b8d3722be3d6c141496fa63e26c20c6c4b1031900862b1855b0bca00824a9ce4d0ef20a0a08dc96f0276093c4c4811b04ae254c27484a922be156c07988f91316080411281a129ae0d8c182498b860e078c4eb82fe823725bc4c4813b095e093c0b884a909d2061424e8ae30aaa457c2ac855b0abe046c10088a906461dac0d28103183214847278b54823702d412781e31372046c47389db28ce275c3c1878b0ec60dac944498992de04ec8f549838b0a243a392c9831f650a8e98f8bf105461c942854983a23e2a1c884496f85ba13a4270895b01e6353c54793cb2a1d256e127893985ba474c547493185ba2a3a445c6271ce24b1a436c591145120f6313894327ea31f23fcc59127e91e7e9128ca68c8b41fc90a93ee8a3f28a428f463b84be2a2c89245d384664a948a64521a10a3fdc6e290e48a3f4d7c5df8aee8987189c8eb8aeb21cd12565278b2e88072cd40158cf2878b228428f932c848f20541234095902a025411f8a3486df08a408d8cca853704ec1e5404186de018c01484ad00821ec4201876280830dbc25084ad0082018c1a985e1273e0a6c1e292b8853701042f080631d46125419c83270b2a0b6413e924f273e0dbc25084ad09ce13a426e83530052288c290926f0ba64c7c17d84c32a3a36c414d923e8ba70cbc5a4837719a914869cf864f25720c9c87d8ed30a1624c4197860513bd12562f08063273e0104751924504fa0d44110839b06de10dc20784e709d2137408e835310790dbe020806300521374274836f0f62100c3b287631c8a14ac75183c107b21784922866b22d609f4841863d1ec610da201c5d3273d0dbe27384e909ba010403185e104fa0b64751836f086d0ff66058afd072338dc57b840317d50dbe87d8595249e4e7c922835306de0e841e583c3210606d451784bb092a13c492a860513a60ce4289839102720ff443688ad241e18ec290464185563daa31dcc0b17d2287c5418c030fba4b821c8c3530722077a24ac98b120235bc1a88605045205a4a40439187860f2c1a9802924aa125430289cd264a1e641c84513920a07bc7a4946686df0c9c9cf924506de12ec2e483510442395c05e84c30a263bfc1bb45c99202534c89d4513817a2bfc66a436f8a2a077c1b780bd0a4e4ae21b7c515084e149c320837727b20b6c142836e898725b421344658b6a10b2213d48b03cf49ec60341d5940a284c361898313e106fe9d790d0812b20541238aaa808317840ea8147012a12ec24280632906010448293af036a139c27484dd06a600a49278437081e52843cc836123c20b640b790fb065a0e8418383b903c607bc4a085c9071a06fca0a8391084e31140f38bcc884f30b42a081d125ca0f9c42e88a1098633021c8cb9716f6150452183e6837f4d6c0df432da8ba181490040958bc20754295804103f6145448284e709d213740318353086e52843cc83610f3e31145238cfb19262b144c6881507c5) (ReplayFast.packedGroup 6 0x12541f0d4ad151d0cc62c8840d002a20f214bc3070ed6145416b827d01120db41b083530042133c14b84a9086e0cc420d87430c0a0ddc201433180420b74a0c896702aa2eac67c8cfb188a21743d5884e852f1dac28a808906da0d841a9802105ba13bc5478c8109521d0c36a81550c0a2b7c1bb879907c2085a144c0670112003c183836105ba0a5c144833087c70ebca0c4331860e0db41b083530ed6365c90d87650f320cc4010872d09ba100c267862087c3008416e8b81174e29cc1f18baa86630c1c3b582f58a2a0d4ca61429780ce0224007830706c20b7414b8289a796365c4a18e7124360c1416b92ed1c020e744028047173e1d0c1448930852f019c007830705c20d843b58d9724361d943cc8d970042133c28a80a106da0d841a985250952530c26e82970f52103c5fe82f5031e0f8494c83df14c22cf4581885c83fb40cc6418efa822709340fe4067801e0c1c1b6836104fa044c12681fd01e6095c12692a526ea0cc40338d250cee51441828395885e156c8af4331816a0934010937d16ba395c27781af895210da089c00f060e0b5c16e862706c20db413e83950662103c066825707da478421784dd0d0e0cb428a852d02260ddc30281ae82270db416e87b504ae4af408982f713ce46821f6c36d05ba1ed4313836106a600842778a8f0996134436a83ed0b2a12542968d6b0a062bfa1f6c2dd1902008426786270952119498f9153160e0ddc5cd83df14a22eb442e884f16c50cc606682dd0c4e0b5c1838353066210dc8f084a9093a0fb41bb8605286e1434a0c846592da261c26143ed85ba189c183825706a6039c95e80d927fa0bdc8d88b0712da0fb21cac00f05ae0d8413e80f301ea119420793cb05ba189c183802101ce0e5421784dd21f62a5c1968bfd0ba6145435381131612183651e8c831299044e01084cf06c20d4c5838112872b003c16b836106da03d423280a105ba1ed4313830706a6008427784cb09a2134c5fe8fcf031e0e540238949099212ec06085151d1a531c4b9877319022c8487586592531119616e8627060e0d840108aa9086e4f2c26e8409152e3f3a0fec0cd03f90cc616e8627155109c65df859104e2033c72a4113842e044c2be88a5113a218c45983df17020fa45c2411396fe38dc5d040d181a24d6c5688b1519063b7a068d35b15a2320c757400f81a2003c28a82d706460d4c1988761077e0eec2ca846502262d244f98aaa82270b740898a8f052e13744d889f288cb1d3c0448e4707760efc3ac876106da0d840108c1f27964dac2928465295a18343a1446586da471c3038aa108ca13ba306c4d129aa14d62b491b288cb119414b4331801e145416b832307420d4c16e8331154a093494d92eb257a506471b8cfd18ea2f343898cf8866307ec552411385ba4af2068c4a9001f0b5c191836d06c20d4c0078113066210bc0688021077e133c1dd83a10976137434293b7080614d45a489f28a6b008416e80e712ce50644d8883b07be262c21e885d00a60f1429a8c408807100c5cd4117969226c2068c42f06460eec1df8d97279603cc01084cf01120e8416e84bb09ba12140b78bfd031e045c40d896728320f3c1ef885d10c22284a54883b25ca4c5410a8bc901a2336a201c02105ba2e5c5cc8a7116f610ec5c94331801e008424a8403019a044c19182d7077612748aa824e8227003c13e82d706460db41b0860d022610bc16e928b0f6a189c2ca83c7019a0d4c25d84850d0a0cc41e38605242a43c4a434113864610bc87d82dd0f6a03d407980a10c4e008407384bb09ba044c37f87a9262648544b686450e4a475a3d4c06702dd1c963d483a106a60f1c90a8d2112da253c878818f23762c5a306c00f00421254191840325160f1c1d0860c86630b74073924712da1c942bd83310c8b3ca4641904886631954198460d85ba189c1b68353004213bc24e84bd263e25b4640894f23ae29e488f44038646003c2018021092b0db46d34403808e457c72f85571ce62ff2007c27d05ae0c8c1b6836106a60b74073800f077e0224a568645052e264406692bd0806334424a849d22a912564638b688807008426783a105ba50641ef88591056218445c92bd12ce479426e860d050a20ec5be8e37080610ec24a460da252183416e80e7080e1374514843d0f3e15ec5e5460d85ba039c3048cad0faa18342018cf89323008407a93cb1b2e011c7638fce8c8b02240e9d4ad1261003e13e82d706460e841b6836106a62d8414b800f019a4a2c1e381d319a21914a1a94ac83a70b7431380e7286e491ca0c896d129e475c521400f86460e840238e5f1d362ff40a6800f03a652b44a58787181d074e049849d089d003e16e86270042039ca1b89672832266c12083df10ba23bc0e9800f168231c20e9c2dd257a039c8eb8e37132218346238d010e6e074a306c60d0caa2f725e5cc8317952f761558c8320492d8619182dd16c203349458a8f295a50dc668943496c32d8416e8323008e103472f8559151e52b4a1b8787012647025b0c2dd0c4e039c4b98b6097973b5c825919720852ece1029441252e1c748f44a33a1da33b48704621946614543108ec5075e324a3eaca990f3e10f42ce805500e615ec3ea4b61a6b62d825d2ca9d15864bd453d4b7d99be37245e64b719a06183c67f46ff871e21fc6f994dd0dfe)) (q (ReplayFast.packedGroup 6 0x1d3e3c1878b0ecd1c961a2941c8e47050c025468585021a12389c7b10b161d1c30e865d19c653a230ac6550c291bfe103931f25951a9e16e80408d0f15948fc94c68d0b09fc09446738e321c6c1ee845c8c8b0904360835b276918863ee94548c1b17e470d4603a37a04d22e9c2b124bd028e12180a302fd07f69ad90db0b0a07f2068c0d1099117368f78f768b934d741a586830ae116ce96892268adf17346ae45119e660aac7a244d39b323652261c4c31926090456244c384924e4224ac5850b0e42e223dc02105ba2acc0fb8355155a008416e8ab306aa30da232c35517b1029e01d8b0f014d0ff63bf8ba887db12a484b43e188da11cc11494fa876f132419d894480c32ef4030827a866332ec51c847b19650c26a5f832285f31f1c13d420f8daa27420afcf1f00be3ad20a4c32323960c142d991f90f8d0436010810c826b02c41b6833081630a040588c0b17ea1374107411984ce36c2068c603054102c600780b10626297c06681e1026a0c4c16b8309253a271c13e80e7023212c487d80d0823304645c341358162003c17c84ad026a0c4c0a482d706120ddca16827d019a0d4c16e80e70ed612c42ca83b72832057c5848aeb2966261a1dbc267169224bca8342f9801e12b418983530ed64dca0f0c24d040604c40a181e08217377c1a840b182160be4133800f008a008473f8ca1016600840588bfc82170a040078147001e01141b0810b19420b74313808900424f2c05f808d292624c407a95228217003c0a3800f01ea03cc0858ca117fa0d8401093cb02de13740078361004203d4079810b19422ff49e5816f05f212b4269876b15510e26258843685f3003c01081f5062639fa007c281001d02c64de837280cf1634206400f80ce0be405882d704fa003c08980cd14be0d4c517802106a60cb40cd871d0a1e124ca2085c91dc50be6007806704fa02c41c482f8872b18942fc94da8723297458b84dd09ce2cdc21d8b2e8713033452f835305ba26044af92eb126a0f0438f83890ec2250c738920f23d225bc28884490d02125c2c88e8a87130d4c907851528be137414b42f9801e2fd2135c24d127106862e484ba82bf43ec1354115990640e2058c067001e02c4089811482331374201411586a6057c90740b180ce09f400780b109ce297c4e7821b127102c61e18a5f00420dcc786897f139e036406a821b0162012c4ee82f915de10dc5fa40b1a3d60f2a033c00f0042019c058827d022a04641b987af242e0e241c881e503420fe458e43918a5629aa1c4c2dd0a561dac0cd83f91ce21644a23411984ce03cc05980b5049a0b744de8bfd1a4a19dc0d0876b0336250c9f0411580ce02cc05a800f26260cc40108373130226f2058c067001e09f4058811506d20462198c4e717e904667518bf4822b099c07980b3016a09340108373137a2ff4692867715da509408a9475049a2ec41a886d31869045608a839529ad04560108bb111fd02c616b8067001e07ec08c8369016238ac08c81e301e604541c793591ba504561e181e305ba2dd44e98e8923661e1c3a184e7151d02c6079824d07120cc408a855b01610e26473855901610cc61e181e316ea274c74491b30f0e1d0c144c2dd12bd04661e180f3139e02cc05a802106e626f42b3856d0abe15bc4bf867316da1e1c3a1891a8163139c8af4067801e019c058811906d20b5c07a80f30f5e0b746cb8289022a2b4c4a18b008513008407a82891b2e0cc404783890e3e48449768d5c871306cc38e852528810cc66cb93cb00422ff40b78d8117e90a2602380bf1f9e137c6f941198162019c007802104fa0b5c07980f506e6046419c8bfd023200841b983390f460d4c05f8047051206c4196d1e9241d0a269528288852f083c6054289836644ec29284ba823300841b98bb101ce4f2c08c90fb09de10dc135930f149d09ae9ad81fc841f008416e8c0717d23024541843b1805046601082dd1a9e13bc68c895e8163019c007835301620da41e0871f05ae03cc07a8119071204545fe87af00420b749e58943152e1d8c27185152985046607983c10e3e27149ac9473011e3a2437c87af2796512416e84e709be09aa058c067001e008413e82d701e603d41e083730e3e52145d8820f0ec21d5c976938f1d121e3405883c10976011c08c420f80420dcc5d8835309de2ec41e0871f074202849e581190026011c21b820f28e64e3c744818f1622145416e8c0b27360e446fc8bec8233397c08c411b81224a8208cc0bf012251ca033c00f00ce04646cb828906d21c1c18082fd15a61c8c13e82d726b2046c7004289801e019c08c802106e644c419c8bfd01e603d44708fcf0237011c87d948b05ba189c073860d16a9046616e8627001e019c08c836904fa0b5ca4580a106a6039c08d90fb02be23e41fe94b326d61832107d30311cd046ea4582dd02be23e4254811b266a439a08cc00f06a600841b984e717fd019e1e5800f85ba0d84007830700ce0464126852b1c4e083c3b5894306090466007806705120a5c16b827d22520224183836d06c20b744a18331023210dc1db84dd0659046616e80cd01121cb42c8842f0c4a4fd441e94ad2502046426e802105ba259ca0c80e7115e20ec9728a33127640d4638433186c20db4007806701120a2414b82dd1286033419883ed076e0f821f6c02105ba) (q (ReplayFast.packedGroup 6 0x18ae16e921d071214ca305c59703fa0a0a2e1c0f301ea198c16e87f9086e328402b459780ee15be3a781348a9b4a9ca76448d94fa11861d492a7041907f603b84610efa1e0c3d7875705ba250c2c493f504ce0e5424680b109ba10d42c482dd27ea250c738827f01ea0b5c0fe8a052422328419281a083fb099c0fe80b3186a1d6414441fd81ce22bc0fe4533864a257a246c0b1019a297c13f91f9069e462c14444618bc60a0423080c907b20084073892b1a8e4334716446180ee162416e85e3230a245435e89430ada0e5444583a10b7a008416e8967283224f441d443187b204d21f6c02105ba259c1e8d41906b620ea03bc07709ce13742569357052d0e5616e839480ef01dc13180c9026901de1e8807705ba250c3b0826713c646bc82d828105121d84a7743d1835e01de5458135085e12b403b91bc870b0e1415982b11e990e1681c82af1ead0dee01d82a91bc50d962fc891c86bf08dc11d8a6c86bb42dc32a90b486b32edc82a420d98162d641068b56866706b48fc42ed9be625da175c77d06762b4a173c7a301220ce489e42e58d5a15bc6b040af8b020aa401d80af101a0972162c58f04121bf2160cd3b118d09c610487670c5108262fb8da2821f043c12b802113ba07ac2f6417b930a1de2028c58b26c9002e0198cec8003242c40488110f9600d441b8003016e00042cb854d00160d74039400b8012013417582ed064e0dd413d927920520aa47ac400184e202dc199890b10121ee440887cb0af600d440587bd1bae21bc41b94a90c12000c27d85c105821964329835d0412315c000800b0012013c02882c507a20dd493c82e505d619b433a86791186241c4508853265a05ec1548dbb20e240a4930838520da16e44c28bd1031e460c2c88681243905ee41483d11eb20ad413e837b1f0a05ec3ff42e587a20b9498486c3100e211c38a8906858b0b9c17683d326121b0c33c92c484e30e8415782a71ed649e442f89c7013209c49ad8980858302dc160857b006a000c48584fb1012204440587b90f9621bc3de8dd70b82194c1ae82c5050e3dac83890291b7626141ac906c86bb039c16f4359885e1de2162c90b10221f2c40488370af6315c0008009009e0b9c162883126110b0605b857b00060a1493c8375121613ec4048811101620dc3e587bd0b82194c160882f105a210441182b501de4664000800926120b9a199d36f13ae16449ad90da816f15ec16f80e71905000e001909b1dde0d64001909b016e40ac777829380a615ec743859f1216225c27d88091016207c3de92d30b820ccc36186591bd1061e44884828007000c9ad908a800712c47ee829300064244777818721161634218915f1ee603bc1ae82b3055242749fb905080070a4c7ee8e151dde061c845858d0862457c2068f73002e03bc368909d0b020acc00181cb07d9061e05b902b00a63f742c38e87030d0d7605587db10224cc2149d08f1fba0a4c332909d0b0202dc815805d050242047438eee8527423c7ee80b720560a048408eef02f2118444b87cf0b021ee484e848d235e42420c3c281210102de05b827f213502de05b82c720a20adc2bd8eef04fa420416b8273030e3dcc4d882a908022024405881d0f7a0a4c2a585c30dba18aa0c3c0b71dde09f484082d7030e0d661b28fdc830f05e4729860a8307061c0c1412b8af614cc6d0410d84fa0c8205bceef04fe426c485881110de02dc7b9857b01de465c8478dbb130a1de4217908a816f02dc086827d063904360958eef04fe426c70a80b706b2242c40587bd101e212440887cb10121ee401a90870af604347ee835f1bae423c13e8bbd21020c9c0bc8a67075e0d72086c10d1a3d0d660da827f213604ac77780b7210e0d7c0ee8d7b0e824144153827d21020c743738bbd169a423c40b835914cd1b9e5a293b90c331b3ca1f435f9dde09fc84d8fdd0c1605e413e9080825709fc84d817102563f741af81b51dde182e30c890a86bf008405e412b80423854022931b025601141298e15049607744d28bdb005904ae010812b04d902de70a835f0042182c0fa80450dce02dc5ed460b86be008413e90811dde09fc84d82531fba0c84a4f88110f96098484785b9177a26d493281ef05be1df43c683cb184a19aa1afc27d210209fc84d8eef074215ec1b28fdd0642527c0bc8811101e1f2c4248261211e2ef44c28327150a0d741af86c10f4e3a1c00080510c16509a4cdc1f5021a38820c1c02103050d9652b899a82a70d940a949b1810201fc84889b720a1266e258908a932338fc3b0929c8c5703bc5e34619a2ca048a057c07f0c561f6446b93db015e0eb430c4981854e0abc158906d1f364bb487e497f9fc24b3c85849738f6219aa4b7c2670f5e173c2ec92f0929f515c649494d902a0f9a4a2cd3d236d24ee3be8ea88adf099c2b740f1848a03c249ac029002a00749d78d2692634ebc181492f8e3e455a2d0c5a1040909d613a82d48fbb408c1559040859b0b7c166828287bb1d8c3ee871b0e320f7247fc02913aa0b7a08cc20303460462427d24306e51f7669687628fab1e343ca83f927ce0ff2195c03b065610023d4d35b0f510836533820d16b610ec5a8420d85ba280c533862116a103a610680e903ad1ea67ca82a920d11dce6be8ede836306c47448dc704651d964f88e89173d1d660a189652315) (ReplayFast.packedGroup 6 0x3044a46408f85ba023c03181290cbe0b6416e80630cca2aeca8a408f896201fe04786b709d201e43d882dd085e1274254807f04c6032413e82d90cbe043455d83250d8a25ac1df874d04a23ba203fc61f0f621cb433282dd0052193c16c865f1b120eec93c807e814f03bc977407fa2520a0c183807f014e09c433786710cf642347b780ef1899029e89480a719da3eb2053c58519da3c8487f8055294d01fe894846120f63eec797814b08c601fc07780a688c744847dd81cb203511868cd857b10161ef42e093870b3e41120a5d07b05523eea047c66505ba00a427484e7085e023c141865f02960dca047c079225212bc254849d09ce1374274808f00f2187c30e87b105ba00a416c865f04fa2aec53e84630ae2166c3a6871f1626081423044638c3e18743d8872d05ba158c33686c50e3209ec32c80610d1e006c1d086bd10be2e4416d93d91f0a205473d82718aee4e020a4c7b105ba00a490e8069199a18fc74b82d915b5023e33280c904c60f64751828280f3199416e80bd0a56023c3c88795019213dc13180790aaa052421785ba8293023c27b82dd017a14ac112821d04020efc03c87950f620f649d78ad30eba1e2c3c891d527c9023e32f82dd017a14ac9d7861f0c3a1ec433280290082118c27484dd09ce142464d842f095e1274023808f01221b0c6c4820104fa052413846c385ba02f40148e9f1a110526949872d03de362413c814914fa2fa41068be5074642ac7ef8ef10016428a284c46309ba0b7402080bd0a564ebc30f861d0f6200a434480630ae21b0c24c84bb0e8e1422361c7b10e3a14262cd812888c70b7405e846308eb0efc5fa44638d860b743d880bd0a56118c2aa80410c3a08046a491350a1253e423a45098a5608046a4817d033630d4265850929191b0e2aa82dd008202f429593af0f6207bc36186ab242e2c72361c2dd017a092c10d80290c3a187c3d88555008213bc5508747254636ac23ac475291919e6111821b03fd196616e802925b209c2231c55500821a221e6c721131e46c2173d1751ae6459a0f4c8730f72015422c8463082d010605e804501760104049851f144608a4a068c55008324140f4851f02760774511822909ba0f342738045017612b4709814703ea12cc25886790cb20104173833d072e23c233cc9050a3e288c11484dd09ce011405d809303ea12cc258806301b652bc3328389025216e42164675854e41e232cd3a30b06125c8138b9c8c6f5014a49460ba17a41622b7c7b320e50fde433887110d2207c3eb83f68a3f12c400244f78192098c27b8281096204a227bc4f70a0f54b406444f785ba120416e8795045e526c40d82dd0962018ca4644b9a7163a6224bcc3d2156429439b90a88903493c9cc44318b1e1c4ca6744038f2a1dfc3c6865d23190ffe22c8cc2852f11b4169846e83430b1c141410f80ee02fc14b856f034203348f2810e852f165c0fec1fd09ba0ffc192829705050ffe05f80cd00ee0fe413380d9295a206c20f8325021e0e5622494e0852f48741c4410f83fa043c14141a189ba0b741b28077017e00846a080cd0342128444390c083430b5c0d041b195b240b2087c07701821d3c09a82dd1ce202fc27b84dd03fa139c1fc819b0e5a008408791f923fa4fd4480859109760b5c9f9801b110e4f5c13d410f826a13dc16b9279021e06c416e894304ce16442588395064a0a220d8c2d72a2a297c1a689010c6e0b5c93c80e721f648ac3a1844500f622bc32984b912263562087d2970805030605f82d7237a06c40fe84e70eae1d3403b82dd09ba0a0c2cd8507086212c4250838924564554975810f0c0a03046ee834328e60a5a1c8d0f5235a43da14bc02108061ea41c8935b052d0e4631b813d0c5e0d6c5d2410fa5d6115c8aa811d14be0084073874308061e3404485f5069a160c956810f052e00bc1ff8869111e120424187a90042160c8968390886307f43ab81b109ce02fc8de82d70a0e1d34141859b14be01dc945849723ca10c2283c2dd10da5452218c2dd0a0e16443fc8edb1ae610c2283d22b09761d0c480878d0699125e3a687570506166c16b82dd06ca1814a8a8437018237741a18431821a24fa14bd273080506c630180bf836202fc2188ea2836306c416e829712861644312856d072a102472f81fd09ce137416e89431ce20a0c3ab82dd04c6256c06486db068e2ff205fc1b105ba0a5c4a185910c4a15b41ca84091cbe1d5c0fe80bf06260a0c4ad8e0d071102fe14b81b1077e365c16e85910812397c0fe80bf07b220f4064872d01ce164c24b8e9d219a356a24bc0c90af6466c641880f1ac64f346a240bf852e4edc0d883bf1b2e0eec16e89430eae02fc36c813526f102fe20480bf01a60b742c88e5f268a139c28f80f517fa1c9419f832083630a5c05081b1092e0c4c146800e892f06c414b80a1026a2d1c14641b189ba01dc0fe8297092e0f5c1dd82830e9a008416e80f301ea266c47182d709763db40d889de892f07f414184dd03fa10dc13180c904a60b7414b89431ce2519427387570e9a01dc034921d0c16523c4d6846709763774a6a8507092e0d0c9ba862b864224fa305d21d01b21d0c2388e8f01ea02cc05a81e31acd0a5e2cb80770e9e07f427383f90c161374133862b295a1d0ca498297008a53949014297864a0a5a329cbe1213d)))) (q (q (ReplayFast.packedGroup 6 0x35c05882fb230a49e4205871f288217ec150801b26ee0cb2058c0d7081617ec150801b26ee4614738827b01620a0a230d151132e3dfc0e48fe6865b1c7c3ab8adb05050bb606084ee81af102c12a92790bf60a8404c925101ae008417d82ed0c3218148f2858306590bee205937702690bb62fd918484ab102c2fd82550ec21d2c3aa82ed07b249e44e382fb026a11842c494d088c3102c03b80d7004217ec20582ed0542026493c925100361d54292828320e6116e579832c85db1d842fd82a1138e008c17693770ec2102c0108077128612b4277830126ce1be419242eda6ee17ec15080230ec2271c2058943095a137c18080b10649035e2fd824d0c4e035c976943924f2512c1de84ad23ed035e313852b05da035c010862726ee093420585fb08b61d34721823302da030427782cb1d090bb631380d700424ddc12685fb2a42116c72183bd0466121c17684d50596377222dc0d70042189c9bb824d081617ec12a92e728ca024405a91850e3e335c33b81672882170c277442ba6ee338c34182cb138d102e2c793f487d732fc28b8cb6879b17d432643938496349a184c591277509be32a8f1683bf077c3d287a71909077e66987ad191106360c687ab0f4234020c6cc950f3a32620a4c3b918c502de125818c811f15e40a4400180024d6c8024001800210d404740aba3621a02047c0011da216342068011011e02ac02a90070b5a524421540ab80023b4469b8f4701de163489480730fa2202c8bf901d2866023c15493f51fad0006768826f203a023c00083652019000680d80011b4220443ed81df01563d1a000d01b016e09bc80e81df1e8e023c15482af1fae3ff42fd82c7255a0002146c081006203bc0f48e6c84df406c2ba81df1e8e00c404780ef0caa38c4803842f04dd077e80d828d03be19542c8901c83bf011c047865503be4072146d01b051a0e4c141857b008e0c242179007189a4e1c07388c901761ee404993dd08b240321c9c27d016d0c262aa901d22be156444082ab1fad0a360478b8d051a10bc803428d8256406a0a4d1cd000e0faa047c08f0d0a406c7688a572009023e1468f4702923f5c047901d0c9e0b64302900d0bd22ad2146c1491fae0b740238e128293023c80e85eb1da2193c1558f16811f3b44332901b016e05247a382d925da3f5c332901b1da2199c32f82dd0052193c13e857b011e401c2dc8069177a15bc612890b1022202c43787bd0a8a0a347f68ffd24a60a9ca4592e3049626d2146cfed1da20a341908d730b222374802428d85ba00a461283cb03de4b042c1408f8cca406c76881491e8e193c9c388c90f724f7422b8459011d0526332901b1da2193c05b80ef189a401c2dc814884df19541598b8c829309fc80d814901420aa41578fd71ffa09fc163901b15ba3b444c29287000105262bd8db9080220443ed886f1b7640140a4900d015702ac0778ed08293164412985f906ca18a432f89d10291083e2bd8655229e2ad20efc5551252189c4a18625017e15b406fd3af2a1102de01a8fc90b3e15ec02980df1e8e03bc61f80730c9e1f3c40f826f056e02da06fcfc90b3e037c80e8dcb02132344409890a81bf3f2452b9005008e00d42cf857b00a616f42c88929119640347eb83ef011621d4803820f054e077c15b8e810212193c07c934501bd083e01a805326824fc4073880910e636a422b8b9083bf0a0c49485911b723ff48e1800f193602f416f808d28ce52bc26c876e835315ec0c5cdf11031023e8ca900c80c30184254808f0c3e0184206801305b2217c32f80150022467c03c861d0f6219940c584610506098c55d80c915b6367c3a3921b040a0c245278c0b15f62f5c4cb418b811e018416c80790cca09f4146861f081a004c42f84f90cbe187c206801500261ec41c98ad303be062c107878b0351077e94989f10eca4ad20c5c3530c3e467c0c586ab079a1d3438e8205176647a40ef43cd85ba00a430f861d0d9651043b789931dcd062e30f840d002a0bf4008919f0c3a1ec41b98171079a12bc0c58767078207fc11191352a1d0f363a6871d040a293c8f485208727187c20680150c3a1ec416e8029184a3a5c2058dcd23710a3613e808f0c3e018420680130cbe00548cf87b10cca0b7435b836b06c20db4184874d291a13bc0d4c61f0c3a1ec416e802923f62a8436a951127ca0f34229406184e21d8403094ef0cbe09c43b08061096e14ac3a5808f0c3e18743d882dd00520dac25684ef154229fc146406184e21d2c04787b105ba06a416c865f08b60184a4641a984e214ac3a58761011e01e430f861d0f620b7401482d90cbe3a5c0d48a7f0aca54aa0d4c3d7153e4b5c0d483931ba509c6047827117e9102e2b182dd0052390498c840b060509c6332808f04e200141b6836b04fa197c16e948d09de083e16e8029041d0186094859b00c1116e32f8abb025109c603c808f04e20b6432f845a88c30b7401486cb0d56122222dc61f0c3a1ec430482dd00522e1c51c8bc119020314122845b14fe4b7c63185390e3e3a5c919445b88ea26a45fa4271970e09c45c382dd1472182416c8bc1190203141228461197246ac42c882b109613dc22d446185ba29fca93445b836a4a4c2308c63115a116c96f44f797820a146088dc919651186396929318c60a1c97d852320ad09c616e927305b2) (ReplayFast.packedGroup 6 0x3746d842e78f0a39d2169c4f9151d0a5e00182c52759089611c823b15460084518421d88ca2fa2107d3bf1925006600185890df61bc42e78915003241f20f6c953078d058e97e8605052d037e76180311ff64d6c7f784a9095e12747fb80011fea1cdc0e140cf841e4a0c8bf4099808e525a018cec302c6099c0188f37043a164449480470aaa169c7e680991fee033c7ef80df05ba199c32f80bd120a02eca4985f500c20b643e392ff29e238d41438c6f2829037e2aa80471252164413389431db6139c06f89290e860fb2067c0311e6e0874494826702c6164402385550132033c7388627041222ac257859701b5033e001816300623cdc10e892904ce164402385550132169c7e682dd0cce197c05e89050176524c57685f500c209f416c87c70c5252d497f8e35140a2454216828718e6135c7174099800606bc0f6864d017a4ebc29593a90c4e1f1ca8386670412136436b403182c602849e48099000208942c880cf1fe60a347f893f517e6058c01880a10c9e199c32f94af0cc6487416385b904fa08be1738bbc819f38441b2409981de058c7fc82250b2215ec01880a1279202647f88e31051a193c1b28ff28133000c0b18ff901323f0461f864f1312033c2158751129237da04cc5fb04ce4fcc2dc88f7013215c473b93aa844b058c7fc8a571fdd058e0b1821da6b63fba0b1c435095e00042c28ec304fe3f040298555294e3cda09ac4dd243903460018134813f1ac404f40c98c7e12dc725405f9026195a02dc9e318bd01261ea88c4800b000c16980d08007000c11285068007000c257800480070f5c1ed800300b6017c0248ea105660aac6c9936b1c05017e6b180491d42089474e8da110161ef4064859f1b95016e1ec8003044a016c6ad803500923a6425c816300be09720b1c22507ae0f6c15982ab1b164dac6fd405f901a235c1ec82250b264624748405b8006016c02f8d350092357c01d83d707b6182432a82b3051e058c6218d50814f128c682405b87b2016c02fc0c900a60f644858c571016039c3de8a3b0c9e4e6202dc51f00b600142aa80c91a72357c32b880b0f7a195451d404980b651ec0024003890208740028013044a1e543c1866b000634ac2224003805e001402380490c9e017c3c182250f2a19ac9bb822f295e000a02fc225019235a46d98d39014e0002001c3d9000a011c01780c900be000c07f825f10161ef451d8005008e08940648d8b1ab639e46fd805305523d821ecc2250af63702001c225019235d46a28e0f014e000a02fc005008e0054008822500b603241eb83d9270a0bf418283ef060e158c02f87190852014c2df8e79025639722dfc0c91ec204046fa88751cc1120610e82250c12493a1f7c0050092011c0178225019234d46c98d8b1ad235fc6b88d830aee12042f9866f0b7d0876002804700b6087449c8c54844b0fbc8de822480bf001402f8d52844b08942c9c4a90009089601483ef000a163402d83d70f2a08bc11283db081a3154a4680130c9e1994239881b0b5a10e462180ab08a6179c2c987251b1e4c046ff47259e2e2ad49c4459380b600142c6840d002608bc3ca948d103600a411284730b5a02ac22985e70a3e0f6c1eb8c4318aa199432783ef225210f47118d5e890303fc0808d75270a360a1f7c00500b634da03ccb3115222b3202dc005086a147c064805b0902039c2c980790192167c2bd919b1906202c46c8d5e80f33a646338d5a80b7016c00280792732189c25780be80f3016c00289290a3e03241eb83d90c9e0b7403c8c9b017a4ebc9d4807b036a0c143928db31cf2383c01f80ff07de38240298d5a8e4b147c064857b1476234440985932335016e064805b237a1c949cc864f0bc2362c01a88988e4b46f49cc805b01de00c4064805300e61f4c3ec91bd0bc21204327937701de00c4064922106f637ea02dc005085e34d41eb83db0e4a310c9bb80c91a9a354402d8d5e8e4b35346a1822f0f2a11cc00280c910ea354421a8d5b0e4a357c15688d48e4b001469588c684ab09544fd89ee8af315e46dd46158af218522b5c05301ce15aa38cc2af1aee38f238ac58f139a1bf2389c7ab26c51b9e15882a71fa907c60f88ba28da31b447fd8f45039e405a36ad22920711b4e3e091688b7f0fbc045917a8a97152c2df46d18da207340e48fb48da33e440e590e68d8743948908739223d1a3e34781cd03963e3a347d3a521c919ee11d93b28ce707340e48fb68ce31cec80b41ed8ee22ff40f646639e6e3fe40538fc083e30ac40f84033806638c2150c2a118d5077605981dd137a2ff232cc6731d0906c677881b1130642aa326c2dd00ee189a146c055051918462b889bf122a1da22fad2bd05ba2e42038d361001201c217dc9b305f510ae3ae842a8667099c19940778eb601da0c1c51f0305170e28f8a2289ab1b4ca26401f803e13521fdc51f0cc50bae3c682ea80870fec021424781ba518204ac2470129169e70980b185ba02c2124c249099e008498345758e4e458229cc4eb234914963c694cc8a4715d43084521a3562eaa28bc04529c9142686583ca89ef093459444d5802246d225bc5ad182d1226532933e88eb18fc2ea866a8817169c78e432da6663dda17dc6cf12c9089e2ed82268543319423b8c6884ab08dc11c823b13e9035e1d790a681630b5c31385fb04aa)) (q (ReplayFast.packedGroup 6 0x16cc14c82cf0d6618ea167c68304ae4e5a14cc2d105325492152c68304720efc1de82ff0606059400e80230ea60c143b783fd0d1a0d3c15282cf2a4a11d407243fd84720ef434183bf0606008c17f8165060a1dbc16482570d66377a164c2c905390c1611c83bd010e1a0c1df875f0b42086c181825705fe059401186b3054a1e346ef829d05b252e2163c4af02510a9634182570d1a0d3c4e6860684731acc11c42998c7e039211cc2390f6214ac497829925ee4dc214cc52b04721ec449780871cae1a0c12b928f0c222734a8c828112e508e62958529251e1a0c12b8239252624bc7098015008a0b7c72b82c7053215c497b8301015a0a041528c55083a289a11cd28f0d06021c72b82390122384c14e8015058e0c14549830b069d08e61fe928f0d0624c4341823910a919f63a38751094e0f6c2fd858f268916d601082de894f129c3ae875b0a5312cc10244a7896614a4253878d00c226b43a189748a530184738858f0eba1d6c6a4867d0d560b7ca7382730db6137462a44a78cfa1e343ae82670eb614a46c692750bf216d42538945040913de07984f6900352b441347ff939a0b7a165c2cb278105d6a548174809352a402447fda95245da18fd4a9063d1f26a5491be81f752a407d47c5a952200210ad4a904291e4ea5487c88e8352a43ff4715a952241a37cd4a911811a363a9874907b51716600932a8a13092c90381fe87bb1ebc1ee43f780a6167c1fb4503941228445038a0f1c724b82276c5a7128621521c9c36d1ac109568648655218d056e8f983ca814704f49ec82db06b64f7c4fb409785ba0c2403185f90c5253143e393a90df210dc09480690146025c0ad85fb0a06479c28a852d09d20ee40f9c583241d056e09484d11c661b6c234883703e60f2c2568c8681470b642b740978bf20b741848709012e012c0148063298a10dc09480692752028c26590d302b611242e240a3861217e404b86f90975025e16e80290cbe0c2403185f9298a10dc09480690f8e199c38483930c121284276825503d6028c6c0841b012e08ca051c1eb023a01a41d08029085a11a4346823311be36c40a38145029a0d0498f809d117e1c2c08180a28723074464940a3812a028c93b8be88147302c5448c1d0b06028a12ac4ed061217e437c860907420f2c1e38255061a4c7c9f4839f0e1625b4284935b0721142693b91d9163628d45c08ca90ffa328a276c5f90a110e4e18485f9298a10dc3e386f909da13949ff846907261bec284d135173e390c2844393a40e012c1c983cb078e2e541908c8707163442384c2dd061217e4a62843700c604a49d486f9017a26b48ca81ef275e526c0f18469046616dc41985fa8df3163ca5b46b18ef61ec46b7469f85ba00a413886b10d3e1d1c38a46b184e2163c3d986f306e3168c314427184e2139c2aa42718cbe19943d982dd05b24bb41b88271094602f49d786b106da0da456946b18e1234b4367946306010dc616c87b305ba09f4482907284e309c433286f91a5a0b7403184f884e30b7405e86f90f0a197c3d983710aae1f1c358827086e30b7432f9493017601149d786651a5a0dc41b680630f0a0b6497686090f6600a405082090ab6187c82787c51d121d044c887928f8b2d4c50e8baf15022f9c5f180c5047e4b7a37cc6650bf61be4141456da21a44146ed900887df278c2c5946b07de15c212dc7c50ada006412d43ef8bee0fba134c1cb167209a241ec0d909ee4baa22dc58f0f1a1dfc2c480d10e12008406c92b308de26b4975929d0112116a41bc347067e04a2418c1471c9120be3138765287d20b69998ef290534e7c8c84827a5fa0b7a324c4590c91205e3c881fe902b19542914733849a4d1c66383230f0200b2324d3dd00aa21f2218c75d04ce10c212ec5812496097231dc02905be27543994607859e0b7a2cdc59b1bda15c44ea860687e70acc2884275a33618ea11dc2df0c9209d211cc2df06c22c320eecae7047608e4504417582ea05e41f9400380060772308c0030c211c5600187148fdf000ca7147d7800649c2218c00308611f460018940858b000c16245b3800616ca007c003001d078600181e087c3000c1f043b780060eda3e7c00315ed1f0600194848f57000c47045138006144a3d4c00329fd1b5e00186d68f47000c9ca479d800637aa3cbc00329f5145e00185168f2b000c557479380062c723c8c0031809149600185248f17000ca6a47898006535a3c1c00328911e0600192a483e7000c0f944f7800613da3b8c00313111dbe00194668ecf000c712444d800611323b2c00328b51d660018ddc8eab000c43f474f8006472a3a5c00326211c9600193128e33000c792468980061a2229cc0030a711bf60018fce8d1b000c34646fb8006364237ac0031dd11bc600186f48d9b000c4e246c5800633c2358c0031b091a7600187888cc7000c6e1464d80062ff202bc00300ad186e00189488b8f000c2e345fb80061dba2dfc0030df9168e00189148b2f000c30d45938006219229ec003104d14ee00187ee8a3f000c3d1450780061e5a26bc0030f2513260018d068973000c3c044b780061b32251c0030d891206001869c88cb000c2d1442b800614f21f7c0030a750f6e00184c88467000c11943ab875631ec1d18c9c87b328540528af0874b086ca17428b96122b9c1d2828a87af) (q (ReplayFast.packedGroup 6 0x33920ddc2dd05b505d643081bb0a6d03a631f817501d2139c96681d9800a075e030897281d3083c0ba8457038e08dc16e864f09ce272c5258b9b192e02941d783df10c222e43fd87e303ae076407481930322047c47e806d0f6e486423f420f82ea071c1a9863f02e2193c20982c50b0608742ee89190d9e366c10742c585b20b1427389e8858b0d4c11b81510c9e104c16e82c5192e292c5e783cf018a2e6c05283af068a063c0cb819519ea31dc17792510e520e7c3638d0302c612146ca840f160a2172162c63f0bba246422e86cf041f4eb43e382c482eb071c11b815102e21b7419b835b067627a42c18b7b02ea0b643d88bb9027a4efc986831f116e058c450935082eb071c19b835b0676054436e817116f602942c189e9046e49b416c8c1117720f54062834f0f261f7c18f88fd02ea0de4107431f838e0d3c06283d5014a0c7c1a28c9906f32564457434f832e06546488c5905de3a221a2d29f0f890cee16e8a30866f0b7419b81c7148e1b0422b823702a2193c19d8a3106fa05fc92c83cf235606ec0e6885d10c2120c10a893d114222340278dbd26590cde0e38237066e02941a2840f265a229444e8863116623b433d8c93261a2cec28a820f0d220cd21a2c00505ba02f48b68e4b02c610dc1119223035e127419a8309273e143c4b68fb505563d9219ac00506690cee0e382370fda1fc444e885d116e4c54996867b090a103c649916d0f364c341118c990a2a45543174337972e18845bd41c7868a2cbc19b8b171666071c59a847d08760cec4ff41c7962e0cdc1a28b2f16660b744ff8621038e297219ac0611051017619a857d0b3e28ec02e914b082d0d1626e8b208677008452e43379642139c59b43059d6e0acc1548f2d01623b9217fcbf9134e065c57c42e78efe1e342d1918485ab1e3c3668ded05050b46918842c83ab3ae41588eac8193160432b87370a9d02de1ed87210f05013642186ec800b1a1416e85e1291a17542f0915f09520b64334866104fe0a0425885d50bc219942e582dd0052019c2578013002a433c02680c9295e392c8b384d1225600142c982d4809b199416e802909521784258828104fe198433482d9095e433c03380150baa177c2e58605009a081405b84ef22ce04b456982ce825b0c841dc8592809b0b64302866505ba00a425485e109620a043308669095e433c03385cb0baa12742ef85bd05aa128c2b8844705a20c94643804d09c225b40af812d1256464a096c12d03aa03bc7bf42d187960b4216ac321059e0b461bb8b54859f0b7401483c305ce35ba12bc03f04ad0b1e7a28fbd2252095c7d742a5a016095e32b88110fd220244498ced22d2146c8b741dda6f6291a071d48b247e53da026c2dd0052172c2ea85710bbe178498e91db0b8e0f1a021c30b0d5600841b9833903ba013419d9131095e0a0416e80e700861d9470580e303e237848e68053040f408463041dd80420c2c355837306760a04341825703ba1d442c787470dae332491184ee83bb0c2c16b868304ae077430286b329b60a220eec04306ee038a088c71f01cb03341ce40e386162d52026c0f501e61eac32640438d061d7c3ae874904ae03940218021009a1acc04386d90d1a279c1694087a4ce13ba026c04301ca1a0c1878e6f0ea61d743a4804d0c9a0d040888339068a0de4141802101ce1a0c12b858b097212bc38084330ae21d9c2c18b550c16136c4998b1f1a1501363af804300421a0c1878e6f0eba0134259870105023c6c7768583058d0136021875f0d060c3c737804d010e3c6c1e0404d893e1d7c3ae874924ce0c3c3af804300421d4c1c380e50eba488c2c1804d058e0cec3d4846726d1013618780430ea61d743419223085e2d543a4861b070e039c12b86b309ba536c216804d1315010e021830f0eba0a641e0404380861d7425780e30966012a021c75d095e039418787530e92010c0ee84eb040e162c34284e90a75081e1a98bf509ca0a0c9118af504ee52820eec04301ca0c3c3a987490d06095c2c186a90f1e273447f4043870e1d7425780e30532039418787530d22010c38182c680870e1c0218367232607745bd8b9b0bea4e7461785bd22d5010e1c3872d0bda2d548c98139066e0a0402185870f3e10f420283f7102a2682072c75d01ca081c1879371070e1d74010933d054a0b1e8c98b54854b0c3c010875f0eba1d249338a7c840f1a0c1878e051cde1d7432680e281cb1a0c12b86b301ca27843ff40e5854a03941879371070e1a0c180801d1cde008c103875f089e1d243a982570d66166c346857505aa4b6425c924505bd0396341830f0ebe0c04011801d26e21d4c3a4825701ca27842ba8a2725b212e44b942a58d060c3c180801d00461d7c37f9139095e1d4c3a482570d661aac4f3868d04da4bf48378ded08a6158429c82df06e604a2136c4d10f15038e1528683061e0a641368301058e2bd41c382df01c62892163c2a50ea6095c163868d0a5e18f496c42c785321d243a982a504da4914341830f06020e1c12b858b0cc212dc3d483431bbe353c09442a58d060c3c14c826d06050a663418239077e0ef418193af04720ef414c8bf10d060efc181802305fe021c3af8e290ea61d242d0821b1b9e1a341db834305aa0b1c16f429984721a0c1df83bd06060bfc00e80230ea61d24152833b076e) (ReplayFast.packedGroup 6 0x3154894825d10524e7c14787370002040418f8fbb1d762a6c65c92b11a620faa18fc0010202072c6ea428f98aa193c18282b322fe0a3c7118db710121544449856d0916123c278810127d23f4a182ceb51f663d047db84fd29850bb62178269045a0b1425484b1093a12bc17684df00420b741698609019a4bac64080d1170e071c1d78255060a33e428e85191a02455467943058caa183c23181c3060909569048cf9027a0952176c42f058a12bc3bc82c981a20a0a149d31f18862bf42864269895212bc30482690ed60a4c162842f05da0c7c3614269885e457c2ab804704d10a4e217915f0aae011c1648269852609a2164c4af058a0b2425486090ed60bb439b873d21d90bb62178cbe8593195421782ec85270b748af855f0aae011c16442699ce6397c3268c5484bb20a465f422d858a12a4258849d085e12bc134915f0aae39cc8af8559008e0a4c18f9011223600fc39b825d0c9a08b41588e5f21c108b639b803f121a22c4883880d226a235c2f8822d20e9097670990750bd60aac12e431f8caa0bb68af855f0aae011c65d82dd059324149d780990852332ca574293a2263c7c8078655006a23ec44c90c304fa411a134c2c5095212c424e842f095e0a4c7d690112226446c1598268858b10bc2c685ad00ce08fc00884df26a50a4e32a80cf1f563ec439b8cbf066a32ea13bcf231d9e3cc412b8f2884df40ec781829321d908fe00285e48473095c871423381be1ce4338421593562682109c4ff091d07769ad8fe1025607745718f348257077479a935b1fc204ac4948fe5008e169c7e58ec10aaa3fa40cb842f1fc504ae9ad812b1fc1077676081dd1fd60796159817e83bb07947f480ef26b63f84332858d04fe3efc02991990fa61f641bd81dc83cb03bc9ad8fe10b7a033c7f58591050615ec1098c4d1fc612940f28fcb05b2197c333940324f1084e32781e58af64d6c7f080cf1fd6164425281dda7ea3f2a0ddc5ad00a106863a883da82573fac7608fe90caa033c79a804702563f8c141855d00d206447f285e903263c5c7e582b11c2606842f88fdf01f62ef2095c12b189a0aac0738e131f9501460028050833b0e1c60c8091234e15a416483031cde1e2400a81650c9a18e20cbd38d08b2255c43b4195870e51920c9c5f3055609ba0c8c047012601a42dc82531a9e02ec27b8aed01ea2d3c16b8d6682ff03bc2c08401121e2044003918682eb11840e340eb8a4e12ea056c175000a0d4c05686ab02ea0b740148d9b01d505d605684e70233315408c8175015a0d4c13f817f0d9e346c4ae83f501f6297a0bfc119077e4d3a0bac0ad0d561ebc1a986191a5a0a0c16b824d0dea078c0664119815a0d4c35587af0232176437b896f0b46189208cc6ab287e14ac0cd40eb8a5600a41ee40ad815a0efc2c140c78cbe294a056c0eb018e0d4c295811905be1f54056928f094e066a056cd1b0159046601487b100c21da49d1928f0e3608e496c8279069502b60568b0d043208a489b83fb1cad03f60f280b5016626f432640eb8a5603ac48f858281f71c940b2937481d714ac07580b5028a03340b540eb86a6031c33e80eb077e1d5c058929305ba250c73880fb0f1a03f400e816904ee14f41a440fd818e0d4c16e8e71128619f407580fb0db214ac07e82ed044251b41a440fd849a094c1a38aed0e4a08cc96489da81f70b5c33e80eb0eae1d3412682dd26ba1d6468d83cd13ce2bb426480c102da1f3c22d40eb8a56066c68d80cb849a4a44133937502320812063c35314fa1adc41a406f832a0a1c194405d838e2a8c02e8d9510c222e490c8ac480bb1474562403380de1e94360824302a20b743278033133e28c4063847917a649648ae915b191a103c2ce87ed0aee25ec2e0882b107e227402e8bb911924c54205866f0b4a18d440340c785ba01bc0198a31000a1e943608243018e071c065843f250a3b64207811d0a2a398c21b916d0446086c1148409102d032e16e806f006628c43d28243018e071c0a880cb265a131c44f88a5113a1a442bb884d0fea22cc0bf930d023a1454075833519321cec3978be90d3603ec07e80ff18460e0c1b0821318b1032e16e80331462001412181c702a2193c209840f019623cc45c87f3261a05fc28a8e63023a10dc8b68409043624d466540cb8b3a0b740198a310d82193ca1d85770b8223243dc847927b900ce3d286c10486054416e864f0c4205549da93b3014e1454348885d066a1fc445088ef149a013492c932d0d2a00ca037c17102a20b743278cfb1386291c360823f192604f41e787a7276a4ecc053885d10c21fc445088ef24b24c5499686ed00de01b4080859d0aee170446487b911261edc9ee91690196067410a40e989561a9a063c1b501d205d466f82dd148e08dc0b88191018e1f843f8813d24b1031e16e8a47018e23f45cb4175836a05d407481bb032608dc98688bd10c6515419d4193836a03a40dd847919be18846464191838e03a40ba81bb02e208dc0c888b310b24c34649813d276506460638151037608dc44e931503ba1e4c0c9819703224f3c1f8806d00de1b040a887a706b64ed436980a683bb0f3c1ea82d9177105d607481c702a206ec0ee8cdf046e05c416c813d19262f343d393b302ea029a0eec5150c9e104c16e81dd041f018460981d883bb071c28e81dd08f2))))) (q (q (q (ReplayFast.packedGroup 6 0x289a00ac49d095e011c027800b045207d4571800105ba384c04c80bb08de0b4c27484dd080e37cc03882dd00520054141834113ca1ac433591c307b501c603f8320809f013c05e8001002203d4010804715c61374257838900e24f2c6cb86fd02de020c068832081070c1c03fc341050501c626e80f501e6008419283230f024f2c91686fc809f005c00080bd05ba252c4af4031808e12a40008ae300220e2401c8267080e1274a088031051202f2018c49d0022099c0008407008e12a457183890072504414480471c263da40008ae3002212a4273849d071213a400b8267080e00e4a0891c7009e0a0c72b84dd120a0834038834d0336377c08194f700623bf487288fb214901c627484e714fa409c06d807f05b20be2027c017093a00441338001080e011c2548ae3071200e4a0891c709ce302c2748353009e08d410c80f51c26094413e8ea31ed2042c1a8832717ca036c5f485f50d7a066c32783a3276a39ec0818efd206e15dc3b6404f84fa011c1c4803904ce013c72b8c210401013e06880bc807303cc046950c802f12a40008017093a34c490f8787007245f200bc047183e4f2c6a7849d0355004600084a922be12742ac8011002e487c698809308a21e1c01cd4ad0131005e8af85592366000425884a9002200e46a480168073457c2ac80010022011c00582292366005e23782d2802b0d1c19f82828023000405e8d4f286e0b4a005c72503de1e42004c01121dd000621784af045a127425882c50012011c254855522be155c2b98e730016097400b9123000243bc0e68014802f004400b80391d9e073479440398022005c337803504ea33b44048233076a224c080821326c1005e9678ecf0466070a00ad2cf00010046873823901bd002e217822d093a00242aa800b18aa039c25784b12026457c2b98f2300e205e406890c480171274116842f001215542589013058a44648af855f0ae6011c16e8f231216204415287e90c7e524c8b587b3017206d434d812301f205c46d2802c801312a421780a90b22103400880170012470c00586671645002e3e784d10bf6250c36b4009801210bc05484b122520b1424e822d095e002c00a944f000219cc08081270fce203c998919b055e3eea00ac4af085e12c416280a9001208b424e800b040a00c412b82ed1f25002e2c8840d0026057c894840f001600c487490e50202195c676866f0b0a202440793611126236c8b4848f01061c4499686e12346227a005c00b000244847db81011631002e894840f0b0a0054080800b110a1f9c7d9880f12150056337820522523d0480a82af043e23a437086df03ba2b9c67687310e5a3d044b48809112620741578daf0b0a07140de83ad1bb23f6c00a800d020a4fe47e98295052217bc15b87fd18920ae47a940159e8216143378491091e13c425e84450ef240247a980531ec1002e33783f1020245bc6df81b9024a1a3c0e08d8702e6242c0058809076a224c9a69169091e13c49968445114a3e9c0428740801310bc0548591081a0b14258849d095e03fc88b911302be403c2bb800904d2437a004c49d01fe3eac21784b1201e12bc88b80a90b2210340af82c52226242c40887e90072203c46d87cb0aee3a0c00a80ef00e223ec8cc8c8302ee05cc8618009009e411c34d879311662164108914707d23212108d383042219b49ea909284d33eac442800d01de0aea07fc42f01520b14258849d095e09a47d88f3f1f5a3acc2bb88fb1efa0a3c07f8f8b039a071a07fc49d1d660b147d6842f09623cfc47d8f7d04ee10bc24e84b11e7e0b147d684af1f6215dc75988fb1efa03fc485880f11b60844396851b1cb6485465b40ff8d362be407f83071edd0a3e79f81b5040a1a6c07f82779ede0c1c5fa4269885e02a42c8840d00260b14258849d04d2404479081cb038e081494580ef141a287c8ef83b9090d09a621784b1095e09a41478001039609da147c269095e10bc24e84b1015216442068013058a15dc14781c70396129416493f31fa10a3e21784b1063d09de18f81c684d310bc0548591081a004c258849d1d92072c2bd81c7040a470c69884451e2a1a6c19580ff05523baca058ee0815312c424e822d095e09a413b911d1e4616147d7803b2026072c32b869b102200343ed80ef015109de21784b1045a12bc134828f093a0b143bc82c704ee0b2607782c914710a9621782d2851f12c4134849d045a12bc16384af085e08b424e8269096212f4894828f054a13cc1948305243e32da194c4f3010219bc24588951106110422b82d2854b0a94888428f895e08b4134842f096212f424e828f1d9e0ca4798428f851e0c1418fd28b063d0a3e2c2828f01de0b4c2528a391faa0b5c149c29327d10a3e3378101051d0ca6080866f091e226c3f58998860b3ef400082ed8396071a134c49d045a10bc2578fb52246445433784b1202e040413484bd051f123c02f889a84d304041f8803b0ef2412479480530cae202444987bf0f6e45a483b808109e24fa4885425d9cbe1a743268429017602f406e876e810b013c0428d6c84274d340b88212845b182421784af093a12c425482c5045a09a416982ed18aa45ac3d9828f0ef213bc0b88c550c1209741828737000216044014305860a0ca4077837d06a60a0a194c9f91d950a3e25e828e863f03bc51c428f8c12) (ReplayFast.packedGroup 6 0x2ac45628aa302aa14548d582dd13ee1eb423c92e9159600cc935885d11de228442c83cf09ce13745648ac116761b04397804d0df22a0c2cc81470d8212ec353848502561304262812302b24e4c3f241c58f8e2f520e1c3b114e107063078a70837345ac27c41aba8864b6c1ad94570279013e21e919302f2013a0d0c4e70061065e44c8f4c830b1a442619419276a20ea0bbc1d505660abc780417385ba00a4107415d86ae11f40ae8bee82df0874541415f8f0a3a541a6830d0f290406034815a80df20ac425806e80b7016c16e80bd03de01843e387090cbe1a7c494948f2786264408084cd258214e202dc929235e016c21b805b1286189ca4793c3232a264423484670eb202fc9d780bd03de1c3c3b785b70bad016e2fc86250abe189c3a689431ce2523c9e19195135a26440af92fd100205bc110850f0b6a0b7c007805b231d05be8ca846b0eae24a4a4793c3135a2644049876f017a03d429284ba82bf4654a038e7308ce1dbc3ac93cb122d056e21484e30859052e62a8e4b291901e654a807908ee29a2093c7f900c50496356896f0725047e34880d082172d7c91c4105a4ae0a9c1578f6682034a8c2fd40ffa99203e615894ca81e31d1c0d040c9804200a42a394ae8173162411f408580ee0212054d4db05a502163b094ef17e9020e136843680ff09243868b1a80eb0b4c31f81d880e30084558406b8742080c10080450a2e051c0488e0129ed019e2b08559047d013e1f9851105523f5201cc45316ce14141518910806700b4018c2d3002f005c254849d0002392c31f8473044600c48aa850f0ef60014184916a8063000400b863f08e6392c0168a370ac2156430080310b2e08fa018c4af005a005c0008e4b0c7e11cc51b84a90012088c258821b03fe0b04300919127d203741148455248a1ecc56b89d920fe0dac1bb88f8805b005c16e8029095212c424e84af0012000421a840909ba101c27384e9005a00c48b68e4b0c7e088c10d822919960dbc0ff82e1006628dc1608601105225b401c83cb228a056a01cc377073a0a2ca898502806749bc16e80291686455405587c7273d00c60008009095e127425884a9002e10d426e84e709d200b420380310bea00cca528ab70c5100ce98f8829273e34c41e383768063139c00b82dd00020024257849d096212a421a84dd09d200b40188b9109ce0b7416d843509620024000864f22522a6421e879f00aa16742bd85c11c62232446780ef0f721f2c288841904c200cc03a403180020024257849d096212a400b843509ba139c274802d080e0b6419a86290bce0b7401487c7041217d446382db012a4f6442185fb0d7a00e40188699074244fc904886119d21f8c52392ab018a013c0788fb71f3e3ecc7d385850cde01542ce83fe809f03bc4698ac480730b6c42193d9012a17d4463860912da505410292ab018a0e8401c80ef01464ed41548ee10552095c75e4039a27e216c41188610fc60ad40788039009e095c080814b153625f2027cfad1f3a065c7d240399e763d0c0cb8f3c806308144b69296805b101c0168617006200e419a93f880730b64414828505ba00e416d93d91086028ca38403985ba0b6c142896d282a4bfc10283a127b2210c051894d10b220ac4288dc9185a188466d4031a7f6142c9fc939e805b392c4bd8292802f000400b8827144d00961b28edb08d9005e25484b1095e00240008017086a139c01294ad0c064a2c49b802112ce506401685f506ca33441d783ed03ba08ac493825503963e0c7bc8f5d0e6e17ac466402d81ce0fb40ee822b023e00b40e590bf21760a3477a402d9ef63de43248eaa804b002425484b1002e4a2c06684e7086a008424e84af00021dfc3c3850f004a50dc49b807f28320b5c55c85f50ec625b41d78254804b12a424e8009002e03343c3850f0efe1e34258928b080e10d42578001089a17f43c192fd0c8e00945b6940506ca034400d87870efe1d8c4b6828304f60bcc213401785a60004a56878d0042002400b8a5f15ad005e004849d095200041699437295a1e343bf8787002e12bc3018c5e802f019c06680130a1e1e0a00ac0b3137a1dba008c7070f6900260278065095200242588e568013005413e84a9010601940238001096200e403593af008e12bc0328083002212a403884b104ce00e420384e7002a005c7098001005a024c237800900620bac0428b9102063942042c0db0cce0dc2038c4e70ed60cd406d40098962005413e84a90106019402384af06460d84004876b066a13b2004c065008e12bc2588323095200e4008840709ce013c24e80831c262b8c000800901b6199c32f87c729e2164a004c32305c211bc0388b910c9e4e7c728923f065e037c004826f20be0322041c01500ff12bc0684065802a12bc0688001008e013c00582291c2600a400a8011030a07ec2578ae3093a1374203879d067e0ce419e836100e20cd44f286b10b760b3a00ac4af002a12c4192804709520194709804f15c60044902803109ce101c79c858300fe4ebc1418b550686409c333865f0b4614f43148905066501fe0238e13275e0bf4345830080cb005400082dd002e252c25784b10a65005600a8ae30505005600a8047009e002c114800100e2011c027800b00ca094c00a84af045207bc0fa800126ea005c3c0894b0642257a038c09908de)) (q (ReplayFast.packedGroup 6 0x64380810a80330014218875d04ce0062088c4b3050200142f1801d0822407c33e84ab09d202f42c18174821f187c30e86cb0eb103c60a787c881ab107c4a540d3849a088c06980d51b6207fa05fc241252a4eca03bc5590ad217e48374063803a018a038c2b30c81015e14592bb2915007603882dd00ee03c421b858f030a02c43b886271ce2250c49287650c1a18949a285bf0ea219f43ae94db09b238cc2688057069210b435b801d279604441814077895e01c616e862709ba02fc0c284e700ee250c058802100e2033452f81cd1a8247e4087834d231612320bac20502e90616068929d0eba0b74306875b0faa1d0c3b286bd0e060d4c010818481e30a0494e819b017e4a743a8874709720754010807705ba46bc13380f10b12139c351861129b61af40e241e18bea0f8c49b41c58b0606120cdd29d03361d443a384b903aa01dc6a080b1019a47e407883a904ce162435186ab24ea536c2fa83ed254d066e0ea929d016203348fc80f100ee35041d4802114be066c273810f09ba0d3410681c5254d07560ea929c81e34a7435b80f1253a01dc038819a81e34a74044875901e207f2038c0bf00e107560ea8071819a01c20eac75d017d07360cd80851275072e0108af2838b008453e41c3804224aa095c12b038d00962368643004a461421b41c1801210da0d1c57b167d067e09d850882fb158493f416b95c24fa20b3d4af05a5010602084b301a10596979920b261901667ba90a9213e016482941598c0a3ea20a6c7ad196105261898315097504de1588c50805b099c01641338cca096a091c229074900de01b8c7881371d9c04d411d877a048a08cc67d0531032e32e82e6818308dc112401f803a007a04cc1e30a25021e0f787d080e31d7406040578ad21e8a024c1e11bf900e61d583a680630bbc1a4402787960f1c1c583208003021c000802100921c740388c81004e0d547958bf500ae30ca013c00105ba1454043804900722c846408cbb00e20b4c389885d11422fd404486b7295a103c013811d006212142499179196900c601884ba804f021c16980010092145401c807105ba2c846408bf501121d0c22494ad0d6e32ec389885d0fe226bc0138cb50926108c01894e10975015e0448e84809300e49d38b2080730b4c0008039295a145404381a70f0e471416e89af170e1f5c04c81691a6212146998021186632d43bb88a510c6012465f83e51901012608c91ab190100e628a82d3010e000406c80490a7e26bc01c404990361e1c92a403985ba32ec12681a700ae103c16987d70892111c233883d01321de465a91c502ca1c2c61980390afa1b245e088a3009102669ba92ea8003145462a817305a6315401480870a7e150428a8a39197e14740e38001196a032c04c840f06a632041f3885d114215f4619813306c62fd2099c02b0c420da465e409981960b4c0148c55034e18fc97e84730296091c5e080c3043603846d88d4903fe028404c8b87026618246408bf525be0522099c005248a04cc13e9459015504ce8e78bf481970b4c0148c550002069c31f8033026605341c6941f0196112497e8473043608a40708d4903fe04a409b84d7000a016ca4e8dd0829b0b4c0148c55000200cc31f814d08e6091c11480e1025204dc3e385af293a13ba0a6c029000200cc06541338c7e04cc0a294fd01971de40944001834e18fc4b884931a6614343c2877b089252c46d884210e42528c0008832814f080c10094932931021e1f5853f0a82145465b8519038e021c0b98c54810f32dc4d782d301b201c4126803102b24fa49498c630e2e067c0e08c810872008416e8119049a0f9c43088570a02121405384c9034644d44d1871b0bfa021c268842307b6032c6d8875302f9029e01082dd023209340a68221014e047478d816b02fa395c4a580b302ce1d4c3a4874a8383008416e8119049a01c44d68b9f28961e5c08e814d014e32020acc81b08e211bc2d88e730cee093a095d529143d01765b88b9a805b2c043519396805700ac565805d158a0134563847700562b2c0268ac70382013455f9443158a04ac1428aa3049a00b406c92e110b6208c07b80a1056a29c2095c12b049a0564562804d158e11dc8e98abe82b30134563802b1596070402689670142130c5518ac500562b2c0268ac7125a056453d847d13ee093405a80b301b229c41d888210bfe2a7442d867711ca26f48c08ac3100a3a241dc81fb0dfd056616b812b809a510a016c02b03862b2a015cab1009a510c2738ac90256071c5628a71154601345638dad10c222e41d7802b24122b0c28a896315061c745388aa3009a2b1c09581c71b5a217445084e7159205644968089256e2ddc52c94ad08922b0420794e10982121401684ba825704ac0acc6b7150504ae4968a83077e0224095824d01b2474c52c80b501662bb4399412b809a259a091d2dd05ba0a649aa404d809a001455884e705ba048c03087b122d6028a091c04d000a2ac4273892b0b062b241a98033158a2a8c16e89f7125a2b2c26e8ac114e211e449083b1157e21749048c2d1142145497481a7028e10dca8b840f0156130435c8696809b2b1400282dd13ee11e455f863f03ae2b1455191ab05ba27dc3d68479157e055428a885d11de2ac449692e90416069c8d8804d0d22071448c8ac909ba4bcc560404d800a) (q (ReplayFast.packedGroup 6 0x9c74a80eb0e5500be02b8e491816505c01740578b7239cc034863f08ae0b74014815f0b86017ca57822301ba01ac02b8a7f1f0e3e243288f5e80d704ec9a3806a80bf0b742dc8e730b861de4268863f280e026c37d805f028e01aea0b8af30a99017e02b8f2b0a99002e333803f085e04a416c8bbd0016017c27482dd00521074104858f007e18fc2198785052e17dc6088061275249bc217806d012e026c02b806b18160c741778c87072a1caa036c2dd007e18fc219841d00520a5c93794af01ba0b7405e842f00c200a401f808b2a4e01b4095408b85ba0184014803f0b0601b6a708c8680bf0b74014841d001608242c7803f0c7e10cc3c28297085e04a416c8bbd00c2106c937840f0c1201b4a5780c3045203741a68b7305c2022c4b2934705de1c8c72480a10742025402f80a7024e325c63b92df179d029e015835b1a7e32645bd8c59113e39ac426838080bf00fc9ad805e811700fc16e80610c7e10bc20d812908660b645de800b083a00a43c2829704124ea4827806d295e086c1148b73069a06d42b9808b014e042c3ca81bf0a79042e01f842f02522ef41a691a1120212b401f935b0b0625fa045ce95078501b631f806100161e1416e8029083a08242c7803f08660a5c217812905b22ef404b88310bee1e14030803f181601aca7b91a1236605d408181f280d700fc017400b807e10bc09482d9177a10cc31f8c1100c249bc1ed82d50686002c2c7806d05ba00a4a57822301ba0e7c04594f700d5022e18e8321268e0f1a035cd6f00d501b6030842f086600fc04b819b03fa53dc035cc0b005f4d6c329400b807e10bc09482d9177a18fc1ed8347068610cc93782d5182201849d4841d08360b7401486290bf205f4a5780c30446086c1cf84e9012a079c3408201014e07146d8806b021a002c348802f04064d6c217806105ba505424f80a1007e10cc085820d005604f43b9814d03a2022c920817900da40040908fd8841b43cc78288fb1ffd082e9ad9068840700fc304924d027a48243a28c9884030e7c91a81ff851621e2086c029014e36c408683c283cf018401f842f0252145425584ad021a53dc0f341fd807e251a0fac5b9007e197c33382d9045d07760e2881a83b7261490e41d99902075665c81bb800248220d5c95d0cb1065e18a80d0832b53bc97b418380420b7475f860f1579057602880d082af2a1c0288e0a829308841a0862a82670ea49d194f6824f189c1388b9a82230084015410b85d20b7416c92ed095641548598ef3006a042c9de849f215e42c42f9808b09e6076c12f405f80be1d7485c872d026606d40fa83bf03ba44ec574405f832a41540938133078607d418790b903ba065482a811100be2222099c19513220e2c0999293288a052402d92468293040c8594133817a0b7431380bd003a264405083bb00b6491c17f4127824e42e418783ca824f04444448813024e195c0ee4127830608c2088c99100b642bc04585f32166055c22184f109e6116485890ad09962402087cacf08550416321881a81730ac478540a982ba286202ec6e701bd014602e80a900a216a40dd81d28153001402e83310e02017414080510966162c24f85a90ace158c2d581bb29624ff44ec84ee80bb10cc38080a900ba0d4c010802b0ba200142c5892b07a252b43c6864304fe172202ec0a9004202e400284330e02162c34885bd0986017464b8c932832267437594ad149223cc45c930d0a2a497428a8c93277e19fc1c8405d8152008426180b9000a10cc380858b0d2216f42908c2f10c233fc41d89c919f622e4a568a49243218b428a914124ba0172054c0050e021a442de80a925b61bac47a8863129e50848d58a468153001438084e9035500ee01d940e80c70eec9aa40558fe2228447780bf24b20154031406f80de2162031c7a1079e50c499686450d8215dc9c3859d0d2623243de87b9100e0af445d86330e2900fe019803f00c60bd201fc0a900c2041401f80a90066018c088827d0cbe199c2778127062a043a093c37307861ea45d8410f821e041401f80a90066018c088865f0cce0c4c1dc81490d1213348c785fb0b461caa087c03300c60d4c9584105815200fc32f82dd0052043c1b683c30d9a1ca401983a100c604ca01fc10506da049c01f80a90066018c08882d90cbe199c16e81d50e9e13bc17a89a925da065c185849f277a3da490f91a90bf613440a54197815200cc0318105007e0bd40ea8d490cbe065c23982d283ab04140a3803e832f0db4054803300c6044427782f51c0d0416019806317e900fe0548061015200cc03182d904fa001416e864f298e00fc9768d9d032d00fe054803300c600fc13e8005298e193c0208d9d170e04143dd8c79257d00fe0198063298e02a416e803300c609f4002864f01be00fc05e819794fe065c7c741c581c20f5c33c412780c202a60e280a9024e54ca0e2cc5501530074068858f124a250c30680a8833720145cf8396830b07dc2a483b3198905d609d8cce82cf1ebc4b78f10829f12ac06841118222092c32f82d3029e392c1f0895500b622a20a7c111029e197c12584e10e3207643e3414f8222092c1108223034e1e5c0b34133a85647b2088c06106d60d4c5ff410b8cfa02f205cc0051372042a00cc10b000a00640888bbf01721a841f741118266099a085c0050222) (ReplayFast.packedGroup 6 0xb4c08081c080ef053400c405b8032008416e948b0516016c03b8185026e4aa44b040778516522c00c8021011e02c403b878d0e8630c416b82ef0c0a0e62058c28b29161e1c39387290e8646cc003408f8516522c133808f0f0a1dec8a18e68811f522c145801900b6023c3a18021091226344028399073a0bbc06689ad16ca14b44b68e4e811f099c3c384670c86192c3578de505ee536a02dc28b2916099c010805b295a058c3c6878722b201dc3578a4880b7016c145948b00420b740c2843700a2178c733807880b70a2c16e81e1286e52b40b18d4f0f0e039200cc03302a6048400c8135011e0464058801d0c124d6c7799055092a00d416b805b215e05ec22b8da9108a22220bdc2dd197607dca3f8bc31246196a0a9c1352825048609a80e70242427c06b8b2b2141048609a8119003a182416e8cbb024216f48d7943703ee196c16b8bc282430464047805b286e057a00cc135023200643ae929c8033046400e80190aba0a0c16b812105d2039c84f8d7901ad04862c7801d28fe05ec2dc8683024104d608c80b1003a4d6c82a82a7170d023e08c808f0742001c00e8bf4811f046400e826b0042133c16b81190162007430482dd01ce32ec09a832d16f220b45a5863115aa023c1ac4135823202c49ad927282330464073935b216e3bcc13f8c67205d046616e811917324ccc1ae411982322e0c07980f505ae046c9b582d305ae0a0ca8a91dd2455046608c81350b9a483452b8a62826b04640a9932e823309fc0288a87026a04642e6920d0ad63d2a0bec2dd19d505d635b81cc82af0c6c36383c681fb03cc05a80fd002a35520a9c2dd173219547c0817f1ded049e010802b009e099208cc82d02fe0cb2083d017202a033c7a040d780664d6c77d407180e21c1203ac6a709dd01ce0b982dd1c75019e5c3807300ce3202039c075197d019e1d881d480ab181449f4049a5ba0ef408c876a805f09049d9885d10c60152003ca5f019a00bc0248007050602c400e82dd0b12014459681b700e616245af8067231647e431140738b12099c2e786c5140a15a48c54007809200bc003832500a20a0a003c02f000e12c40ab8072815f0ac41578f9880e705dc0738c830709001e0398049005e001c1418051064a12c405793331e1502be6ce8f13102221bc8f185811d5e1b8c0578f0505ae181476f4007805e0124073803504b250cc1418811000e014c028886f064a035c0bf91e309623d3a06bd04d1eae161421284b1208101ce024802f14be008407380730506014414181b101ae29bc1fa805e81af178c1324073809200bc14182d700e601f62f181d880e70ddc0398b4902e901ce8f88a5f004200c44954049805e039c01f804902ee057407f9249070901260ae8a5f019a012457382dd17320d8401f8353005e008407380d1024e0c5c07880730caa3b342c081531e863f140e781bd020e1ad410b807d01ad054e255868e80e744a412c88110f96054c7e380731d9d054e0e486d51d7201ce029807281e300fc04d80df0caa1b5439a8f0081af0f4c078402f81ae054c1b0802e82eb0fb48f885f4805f09fc06680d70b72054c52f804904ce05d400e91e1128e4cdca77819505de00bc05581fe82eb0b5c0ba8a5f01ae054c066804902f651fc1778b490aca4cdc02f854c82eb035c0b0c4e71a95054e16b8bbc81af09fc030815304fa297c066804905ba039c133827f02c205d4481854903ee11ec06b4175942652b20b0ca5f019a0124073816102c605f20b0c2dd1206060c2a4415384fa058452f80cd00920b7413386ef149205d413f89030a92054c0c1c183075e07da0c1c0e700be429a0a9c2dd0a92054c22e897903ee0b8466284d3054105d613f9337086d058613e816114be033402480e702ea02c42c4858f02fa317c0e9417d80be1a1c85341758d7200cc13f859482c300740b0858d23c105862ed843682bf0704169414d80420b7409b847a8297060c5374135826a42da09bc4e700f104d60738ef90c2640c2095c1cd287d049e1af8ae68007011400189bd0df9048e0dd8c80824349d4a6d410d80d216e40ad410b91ce537c3aa86bb067e1a32075c4470365038609d9204814f3e3c09b817e813700cc9ad90d6809b4b0c02640979ee20acc84c408b81160a7a04ac00b22d5022e23283c680ef0e84145948b09124f4c52a8b6a80df002c0dc406d801649b2035c00b0c4d017e6408f2b00be008462a405f9e5648cc0b0802103be0d4c02f800505b2491492d926504c60b845b9806b15ca01bc51f8c69164e2e2c5e2806d284d01be57292e110b2212c0378a2d142a27f41bf8a0a80df2b9402f847900de2b9c5c48b6f09a618fc4b98b8e80df4b8442c882b10c21fec45c806f15e22ed41ec8001247501be02f85a5018a18b415f8973050e31b411e8b0a80db0314037406b9e5648cc02f92451cfa2fd2005c66500be002c030c033086d017e16e802900160b4c31f84730066017c03095050245018601f812880bf0b74169800b0c7e11cc070803f00664bf40a582c100c21f1c0148077298a4ea493a812904f615bc959400b801600fc02b800b007e51fc0134057885e04a4017c13528fd002e01f800b004f00cc094400b80161de426885b91ce61f34002863f00c20b74014803f05b2199c0fa85fb18222ef42d1855b0b22163c14b8057005e)))) (q (q (ReplayFast.packedGroup 6 0xf2403a869101e20244999903f207a410476a8193204503c61a98c07098649ec07881d124821db461784f4812300fc9ad87dc809301cc1b083c306ce00fc140939f00aa07bc16c876f0f8205b46b780910216041403a400180020122051c0010145000e00181c48223000c0ee410f800208ea082c001193502a600080a880ff000403f4101800251da05bc003016d03f6000860681f7000c0d640f780022bd2055c0030155021e000808681eb0004166409980020262079c0031b6103c6000941481db000ca8e40eb80024e72073c00316850396000945681b7000406d40df8002315206cc00329f903560008f3881a7000ca7040d180022412066c00125fd02f600082da8177000451340b580024f62059c003251902c60008a2a814f0004709409f8002498a047c001275d022600085d6810b000c352407d8002286a03cc0011c7d01de001848080d3000c097405f80024b6a02dc0010175015600080bc8087000416f403180020942014c0030ae100860008a16803b000452040198002288200ac0011401003e0008a30800f000450640038052000600780030002001c020801909ba0d4c00a817d19d2323c0aa80d102ba1454911841f114d005600c84e7004200ac0018015192633ec08f8644802b006401084c309ce00ac0018353002a325c068815d0d22488c207801c802b008400c802b02a2003c0018001000e0104273835305ba0f3c290815510b2145453588a7031e069c3c980d5107610ec05f845f19c1003e003801901e6137427380210056003c209899d138226ec21d89c8801f00040018041016a008400a93c5001d001e000824d25d603dc48d803101a500060008111000603443488007008633ec649864519d2015400c400785ba257c16e81e1000609f4000815d01a200fc07381970d6e026c06b857b23ae0452000c0210056000400180d106a6071c0218c9724d6001c681404380061c0c06840078d6e302a000c1c70f4a090c003800301a21a441a98001261a059445b88b511de239437586e90086530402ac00302ba034420d922280871b7402187750f4a000c068869100aa195439f8cee80ab000c16e8c1506c2313a021c00301a20d4c35b920e8003001c00180d10d2205741a980010a3a1464911841d0836103c00e8cef19ce26ec35986a30ae2111ca6d401d8f4a131a003c00302ba001c0af840f00420b744b382d301a21a441a9870309ba20ec3d284c702f9001e001815d000600fc00e80430956071c259835305ba4fac70f80071d4a1b44a458655014d010e0668003007e0084068815d05ae09f4021805b00aa47f400383a906e62ec400c922300be045c1bb405f80060b740738b9915ce12cc078405580b60084267800301a2010c348827d05ae033452f835305ba0e840cb805506e60d4435e878d0e8650644be883a80b7000c35580d08063053c001401d81a2000a00cccb900060d4c00094c28007006427380030742076200cc00307420064010813d0246008400c826507da160c16b805b0056000c00e803100be0c34177806880bf00641f6803125d6033452f801d0042160c16b805b00060d343c2878d0e861814093923506324f1a018c021003204f41f6800300b6160ca8f80310aba03ec0e380d905ae046c0509517003a0e8416e91e100be0c6418786b7093e06340f681572616063c0768cf680bf365c2ae802100be08c43e184a10c6d017e06c82d7023603d4141855d0642052417782f30c9a147c4f680eb29b500c600e8021003209941f6858305ae016c015800304fe017c52f834900620c34034cb49009d017e010801900b60fb4a8f8583000610cc06c82d7023650dca56894b01261e343c380890f864d7407e932880b7008400183a1003224ac20a81a10246178c53b40038032008402d800300be027c495405f80060064010816e8007000c02d824d04ce0064010858305121b3c06c92eb1a3606649ba40038032008402d82670006044c05a80b305f625944de83ed0f1a1f5ca568aed083e01a45464003849a050c09889dd0166000a02dc05b00f201dc03e93d71a36017c00e82e50112099c00c802107da00ac45780d702f2001c06f949329c101f602d817500f3039402fc07700b6006402f80b103961b3c6f782670bb2173c215810f07f202140b3405f80ee016c00c80890356017a03bc05b003201dc03c805f020a1ab409540798032008403c84e714f901e600e805b00ee00640108d61125501de00c802105ba01dc2f1807914fa022421994ac80ef099c02f81050d5a04943d785d90b9e0734331405b8032016c03b807d0202023c2f18119020a0484010814a8243001c06b80e704fe40e457187f721b10416010934e811f023c080c07d0386006203ec07700b6035c00c8021020201ac03e810500be547c015817901be4784133800729c2024ca4984a10966536c3c384d4820b035c00c8021005605e406f81050bb6017a082c0d904ce0b749a4812129b60414179827f23e90486a8f826702421bbc8938a5e8243099c113844b29c101f602d807d011f1b7402d8077020201ac22b82670136284c141808f295a1d0c32a80070322296a08cc2dd0a62100c3a1410197ea039600c802109ce160a047c0e7030e151203bc077011e0a22058c2dd13d5023e00c808f07da178c169408f80320fb41418279000e) (ReplayFast.packedGroup 6 0x1ec404a807300160b6401382630082160c0668d150169010603e9193035e3bb40ed403f801a15ec017800503ae01cc13e8373064e00ec7768a45035d00ee005864f007500be00287b1012a075c039800d0016193c04280c7005e0b2c01f827d062644a42fa8899042900fe00287b1012a17d400281d7010a00bc1658073001a002c327919300e21b942a288d11026242c21e403b842a1db421e401d8006015a006c0670076001401f800d0002026c005801d008e029c8318674803b001401f800d0002026c005935b056243e2006c01d001a0014005935b1f2d007600680050016007499990f903ca3c22006c067001a00ee00185f4803b0b64025400d807e0074002800b008203fc16c838f00763adc026800d00f65374475829d06ea0ef41dc8387012e014c7dd86f10d75014e897933a809b001401d8eb700ce000c02086171f5212bc2178fbb1f424cec0f4880880770acc01f8005001609f403380030082185c00e81b5221e412c79680350102014c07784be803b001400582d900ce000c327801d000e012c0778f2d156a00ec2f58f190c2e3b92025c0050016193c7dc8eb71e2e17ac2f481591ecd007600281c70182003c01f802300160b64033800306a61e7c07f80f9050a181404583df10c221643fd882b003a2df423c94d919ba491c28a815480430acc75b401d8042372400e4041800a002c3cf403f807e019c00180270066001400584372456043427285f50146298a01fc0670006001402b81c08077160401d400f9926003c6408e630006039201ec06701bd00de07a810e806312a4074402f8016018a016c00b005900a6005811c804b002c9cf40238016491200fc12d0649005e043805480230304124801100fd00560058015002e10cc8d780250175005e00a84e7002a002c019806b002e007c3c2877d128600fc141802304e6020a011c00b0085007e005803f105e1d943ac80da802f032c005803f01fa0a0a00ac00b01bd000e27480028027002c327843d0f3e068c10a4003800a000c019801300162464074801500f253bc2c140158a2a01e4a77920e800700cc009851500160b649cf92450c7e000c48c801f0956126c0748595009654540f984d505e22544076401380160b6400189190c7e005c0118437081e106c009811100561814014800b0c9e013c21e81390f3e09f401b82148027002c48c8017004610dc20d800305b2130c31f866b0f324e7c92289730c9e004c40d9255045235240009515069a240425d830f0b0600ac08180148027002c48c8017004610dc20d841d081e0b6431f866b0f324e7c4b980030c0a00bc0098e4f1ca2000404c81e30252545453a83410b060e7c8f08321041602ac3488031241239aa018c4c300622eec1438c5c806344fc42e885b1142239441c9149154d004e02684c30056004c5cb402f802e002c0118919086e106c16c86050c7e107420780030cd625cc01780010132078c094951506821ac48f080ab005600c4014c04d005100c60158b83027a07441ad84f4805f002c9cf864f247e00bc02e81f11bc200ac19781790136409c01b827d040d00be0268a7100532e4c5bd80bf1735008e001842f22da002433c4017806618fc0058973002e00c49cf8003003e10dc02a896d00964adc224844701ce02cc2348076802f002c00b8f271e52033c02a8eb4802f015400589190c7e25cc01584c30cd61e64001864f020e05e401984dd002b004c67d89c3192633a40178cfc802705542a18c97191e0f1445b4003801624640368015004618fc00f80d30b06004c01480030f62193c00284b3095a005c353948b1eea42a484f8497013600f4291402380da004c01480030f621dec005864f01ba52bc9e8809d089222bc4b6852d1f1a418487382ad0bd615fc25890d4802700a400a800300da1dec00589190c7e06d402080130046037406c94af08364f4404e81470b0612cc258807502660162020c63f003e03ca014c63f003e524c079809e802b00cc03687b1027e04ec31f801f005241ac00a402982760104296401580da1ec4001813f02761dec31f801f08ae071c03280150052522c457831101f60e6a014c00b0c9e3e3486a90e7007a544c43540158c7e007c03687b10276071c032800308ae00a400a4065932a01060348449019100a609d814129150056005864f1f1a435487490e70cd20b8c01e840510d6062404d8869014a429430a87bd0dca152a001c00500160b6400a800300da1ec43bd877d0c7e007c25984b10b2a54542e29517095a03744a894af005212840b584d51d250056036863f003e004c3d880d3028a0f2a001c06d0016246431f801f062600541b983130f620f2c0f581f900820f0c31f80f30006044404e87c10d610056189806d0f620a6a008c24500290006024827d00aa00fc0fd80110002022405d401180ca0124021827d0502034402a81fb00220c5438183c32462137424f931f038220942164011809200440048055008207ec25d806509ba00fc14085950092010c04780d103c60704a1e8689093202ec20e80aa80cb037c024c28101a200fc02487b3293a01bc8b5863d02b60702024c06500ce012435383151d4501260338281007e034416c8049020245ac3cc808d020a382c1b0924504fa08a41a8819d018601540fd8367064e4e7c039864f074202840e080990836)) (q (ReplayFast.packedGroup 5 0xc1c2817701f24f8c40f88c910321f2c43d8bf71d02174c8b181a91bae002c2178fa2802310cc00e400d8caa3a02005c015015d001600a80211e59000e001800d08e2001a001c005002a26dc0018055004a002c13e800704e6004418c804f005613a401e401187961aac00c4003802e09f400280510022002c13e800500a226dc00f80930ede004c001801b0f0a1dec3a48783016e1ca435c83c28037014400180230ea6006a011c50707b61bcc0c0401f803e09f40028015136e067c01584b3009d007e2558004801709f40028015136e37841bb90270126016c02a804500ba05e401584ab01c1001613e800b04fe024c02d804500aa023c4db802300f207bc00b80130022007c3bd8005288a0c849a187ef1a6214d2005c015136e01c4012827f0f3e1b9421e800b1532167427d400b936e005413f802500e21e7c37281610015009613e9192803f007c0024023864a001200ec00725fa0032001c003006d006e0018e168033000c0544017800603f2009c00301ed004600180f4801f000c075400d800602ea005c00300bd001e0018042800b0354001c00500ce0184001801d00cd000e033800d0c9e09f4008800f0006001c1899129113200342bd800d000a002c327890b1022202c43787bd0b824e1c0098b25208615e421790408027033c8f18f51085e3d3a003c003001e004c00c801a8007000c008827d00ce00342bd864f000d003e001801104fa019c006864f009215ec003c007021228ea003c00d001615ec3279039006a242c408880b10de1ef48f185c1206610bc645400380ce139c033800300661a9a001c005001e019c0018017000e0e841a9802505b200c4259849f263e008c185948b01c61aec473820480470e841cd81a5130e2baa003c039297611e4058800680330064002800f1e1e09f40338003001a002c1b983270066382c01d85f48037004c002827d0032019c001800f00460dcc4278bb102d200cc35382d1086d00662748066802f019c00180b4802300cc008401389ce019a008d35b000a019c21b800b00060b640068f0b019e3abc0088edf11ce158406885f5085a02e46c0801701ad004615585f4801f001400787b100dd003e00287b1012a17d4273802f000a075c31e862d0f620254011846500160b640078171019a02d405e87a702e6004c14293c111d600a400d801127fe12d458083a1227e21644158dc90586031400c401380e60034002800b06ee1d7c03886e5232609f425691290025003e0b9802f000a075c039800d0016003c05680290596464c13e83730af60c9c01d400f804e071c1d7800e804f00140eb802d007e00bc00281d70c5a) (q (ReplayFast.packedGroup 3 0x3e62001c01500064d6c8204009800e0adc077855280030014001800b000e0adc00a80091c16000404d80d721b2004c81c4005a6b6000c1598017000a3d3c7538f55085e12bc01a8f511eb236d435f88d0800b001c9ad82b30b02005c15b8015000a3abc0068f96800b005c2c082b3000e0adc2178019000a3e8401a9172803319547408a3b12123ac200bc00126b6002c00182b3002e3d340049032802f002c06b809b0af6001c15b800c8003000c000828280170054008800b0012005c9ad80b8802f004400a800b0012382c00382b700060ac49ad904121f200d48b893e28027062c9f1400b800e0adc1d082af002a) (ReplayFast.packedGroup 1 0x1e800f002200cc0008005002a458c003800326b643e2003c005002a4d6c7854003802a382c00382b700064f8c00488191be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34967 : (runProg 6 (evenMask 217) (s34967,get4 s34967 0) p34967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7131,(R u1 Z3 1)⟩,⟨Z720,(R Z4764 u112 112),Z720,Z720⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5551 u26 26) u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6344,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,Z7577,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4969 u26 26) u36 36),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,Z7792,(R u1 Z415 1)⟩,⟨Z1285,(R Z5116 u96 96),Z1285,Z1285⟩,⟨Z2321,(R (R Z5815 u38 38) u102 102),Z2321,Z2321⟩,⟨(R u108 Z3111 108),(R Z6837 u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4386 u26 26) u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1469,(R (R (R Z5369 u86 86) u96 96) u112 112),Z1469,Z1469⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6072,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3251 127),Z6979,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,Z7296,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4818 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5598 u36 36) u96 96),Z1808,Z1808⟩,⟨(R Z2800 u102 102),Z6464,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z247,Z3719,Z7634,Z247⟩,⟨(R Z1072 u86 86),(R (R Z5002 u36 36) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5741 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2995,Z6710,Z2995,Z2995⟩⟩,⟨⟨(R Z481 u42 42),(R Z4034 u112 112),Z7850,(R Z481 u42 42)⟩,⟨(R Z1338 u82 82),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5869 u112 112),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6871 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5404 u86 86) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2606 49),Z6128,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3268 63),Z7006,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7360,(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R (R Z4868 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R (R Z5619 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),Z6534,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3767,Z7665,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),(R (R Z5023 u38 38) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2210 u44 44),(R Z5762 u36 36),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6736 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4146 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1381,Z5190,Z1381,Z1381⟩,⟨(R u40 Z2469 40),(R Z5968 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3200,Z6897,Z3200,Z3200⟩⟩,⟨⟨Z683,(R (R (R Z4606 u38 38) u102 102) u112 112),Z683,Z683⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5464 u36 36) u38 38) u102 102),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6242,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3323,Z7057,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7440,(R u65 Z126 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R Z4917 u112 112),(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z1989,(R Z5662 u96 96),Z1989,Z1989⟩,⟨(R u88 Z2892 88),Z6578,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,Z7720,(R u79 Z344 79)⟩,⟨Z1235,(R Z5075 u86 86),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5793 u38 38) u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3082,(R Z6787 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z544 79),(R Z4263 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1422 84),(R (R Z5341 u86 86) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2530 113),(R Z6025 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3223,Z6936,Z3223,Z3223⟩⟩,⟨⟨Z704,Z4698,Z704,Z704⟩,⟨(R Z1628 u24 24),(R (R Z5521 u26 26) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2692 84),Z6284,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3394,Z7108,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7148,(R u1 Z9 1)⟩,⟨(R u15 Z726 15),(R (R Z4788 u86 86) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1753 106),(R (R (R Z5556 u26 26) u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2753,Z6416,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z212 1),Z3670,Z7593,(R u1 Z212 1)⟩,⟨Z1027,(R Z4978 u26 26),Z1027,Z1027⟩,⟨Z2096,(R (R Z5715 u36 36) u96 96),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7812,(R u1 Z426 1)⟩,⟨Z1317,(R Z5127 u96 96),Z1317,Z1317⟩,⟨Z2341,(R Z5828 u112 112),Z2341,Z2341⟩,⟨Z3119,(R Z6845 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z607 108),(R Z4428 u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1479,(R (R Z5374 u36 36) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2568 113),Z6088,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3255 127),Z6984,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z7306,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R (R Z4829 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R Z5603 u96 96),Z1814,Z1814⟩,⟨(R (R Z2804 u86 86) u102 102),Z6482,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,Z7641,(R Z269 u38 38)⟩,⟨(R u18 Z1082 18),(R Z5007 u96 96),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5748 u96 96) u112 112),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3002,(R Z6716 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4072,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1343,(R Z5154 u36 36),Z1343,Z1343⟩,⟨Z2384,Z5890,Z2384,Z2384⟩,⟨(R u127 Z3166 127),(R Z6879 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4548 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R (R Z5414 u86 86) u112 112),Z1508,Z1508⟩,⟨(R u113 Z2621 113),Z6138,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),Z7013,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7393,(R u65 Z70 65)⟩,⟨(R u15 Z768 15),(R (R Z4873 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,(R (R Z5623 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3793,Z7683,(R u15 Z314 15)⟩,⟨(R u88 Z1158 88),(R (R Z5027 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2215,(R Z5776 u36 36),Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R Z6742 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4168,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1388,(R (R Z5316 u86 86) u96 96),Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R Z5990 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3210,Z6917,Z3210,Z3210⟩⟩,⟨⟨Z688,(R (R Z4614 u38 38) u102 102),Z688,Z688⟩,⟨(R Z1551 u86 86),(R (R Z5475 u38 38) u102 102),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2679,Z6250,Z2679,Z2679⟩,⟨Z3327,Z7067,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7449,(R u65 Z130 65)⟩,⟨Z936,(R Z4939 u86 86),Z936,Z936⟩,⟨Z2016,(R (R Z5668 u36 36) u112 112),Z2016,Z2016⟩,⟨(R u88 Z2903 88),Z6590,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u40 Z357 40),Z3849,Z7729,(R u40 Z357 40)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5083 u86 86),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6792 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4274 u36 36) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1429 84),(R (R Z5348 u86 86) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2534 113),Z6030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3227,Z6944,Z3227,Z3227⟩⟩,⟨⟨Z708,(R Z4718 u112 112),Z708,Z708⟩,⟨Z1659,(R (R (R (R Z5533 u26 26) u38 38) u96 96) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,Z7115,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7160,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R (R Z4795 u86 86) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,(R Z5563 u26 26),Z1782,Z1782⟩,⟨(R Z2774 u38 38),Z6440,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,Z7611,(R u65 Z226 65)⟩,⟨(R Z1044 u17 17),Z4983,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2108 u42 42),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7817,(R u65 Z446 65)⟩,⟨Z1324,Z5136,Z1324,Z1324⟩,⟨Z2345,Z5854,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6854 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4464,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1483,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1483,Z1483⟩,⟨(R u113 Z2573 113),Z6096,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),Z6990,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7341,(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,(R Z5607 u96 96),Z1847,Z1847⟩,⟨(R u63 Z2815 63),Z6496,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3756,Z7646,(R Z273 u38 38)⟩,⟨(R u18 Z1094 18),(R (R (R Z5012 u36 36) u38 38) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5752 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3007 106),(R Z6722 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,⟨Z1361,(R (R Z5160 u38 38) u102 102),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5918,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,(R Z6883 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4556 u36 36) u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,Z5438,Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z6156,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),Z7026,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z7422,(R u1 Z90 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4905 u86 86),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1920 u102 102),(R Z5648 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u40 Z2862 40),Z6556,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7689,(R u15 Z320 15)⟩,⟨(R u88 Z1165 88),(R Z5047 u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2223 108),(R (R Z5783 u36 36) u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),(R Z6747 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4176 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R (R (R Z5329 u26 26) u86 86) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R Z5998 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,Z6923,Z3214,Z3214⟩⟩,⟨⟨Z692,(R (R Z4620 u38 38) u102 102),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5494,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2683 84),Z6260,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3352,Z7076,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3641,Z7460,(R Z162 u20 20)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4943 u38 38) u86 86) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z5674 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z6598,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3861,Z7739,(R Z374 u24 24)⟩,⟨Z1264,(R Z5092 u36 36),Z1264,Z1264⟩,⟨Z2295,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2295,Z2295⟩,⟨Z3099,(R Z6818 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z565,(R (R (R Z4280 u38 38) u86 86) u102 102),Z565,Z565⟩,⟨(R u84 Z1440 84),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2540 113),Z6042,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),Z6968,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,(R Z4735 u86 86),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5540 u26 26) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6314,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,Z7119,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7170,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4813 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R Z5580 u26 26),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u38 38),Z6456,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7630,(R u65 Z237 65)⟩,⟨Z1064,Z4990,Z1064,Z1064⟩,⟨Z2135,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2135,Z2135⟩,⟨(R Z2987 u26 26),Z6702,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3988 u86 86),Z7840,(R u65 Z452 65)⟩,⟨Z1333,(R Z5142 u96 96),Z1333,Z1333⟩,⟨Z2352,Z5860,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R Z6860 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4498 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1495,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2595 49),Z6108,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3264,Z6999,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,Z7351,(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4859 u36 36) u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z5614 u36 36),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6520,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3762,Z7651,(R Z295 u102 102)⟩,⟨Z1141,(R Z5018 u36 36),Z1141,Z1141⟩,⟨(R u106 Z2182 106),(R (R (R (R Z5757 u36 36) u38 38) u102 102) u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3011 106),(R Z6729 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z497,(R Z4128 u86 86),Z497,Z497⟩,⟨Z1370,(R (R Z5164 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,Z6891,Z3195,Z3195⟩⟩,⟨⟨Z677,(R (R Z4592 u38 38) u102 102),Z677,Z677⟩,⟨Z1532,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1532,Z1532⟩,⟨(R u113 Z2636 113),Z6166,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7432,(R u1 Z101 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),(R Z4910 u96 96),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26)⟩,⟨(R u40 Z1978 40),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2876 40),Z6566,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3817,Z7695,(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5053 u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2235,(R Z5787 u36 36),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z6778 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4186,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,(R (R (R Z5336 u26 26) u86 86) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R Z6016 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3219,Z6931,Z3219,Z3219⟩⟩,⟨⟨Z696,Z4646,Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5512 u26 26) u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6272,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3375,Z7097,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3647,Z7486,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z4955 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z2039 40),(R (R Z5679 u38 38) u102 102),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2930 49),Z6618,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z3868,Z7766,Z406⟩,⟨Z1273,(R (R Z5105 u26 26) u36 36),Z1273,Z1273⟩,⟨Z2303,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2303,Z2303⟩,⟨(R u108 Z3107 108),(R Z6827 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z579,(R Z4307 u86 86),Z579,Z579⟩,⟨Z1456,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1456,Z1456⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3247 63),Z6973,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z716,(R Z4747 u112 112),Z716,Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5546 u26 26) u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6336,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,Z7125,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z7133,(R u1 Z4 1)⟩,⟨Z721,(R (R Z4785 u26 26) u86 86),Z721,Z721⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5553 u26 26) u38 38) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),Z6346,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,Z7578,(R u1 Z206 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R (R Z4970 u26 26) u38 38) u102 102),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5709 u36 36) u96 96),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u113 Z2947 113),Z6657,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3878,Z7794,(R u1 Z420 1)⟩,⟨Z1286,Z5121,Z1286,Z1286⟩,⟨Z2329,(R (R Z5816 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u108 Z3113 108),(R Z6838 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z4388 u26 26) u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,(R (R Z5371 u86 86) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6078,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3252 127),Z6980,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z7297,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4820 u26 26),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1809,Z1809⟩,⟨(R Z2801 u86 86),Z6470,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z255,Z3722,Z7637,Z255⟩,⟨(R Z1074 u86 86),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2169 106),(R (R Z5743 u96 96) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2997 106),Z6712,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4038,Z7851,(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1339 u82 82),(R Z5149 u36 36),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5871 u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6872 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4522 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R (R Z5408 u86 86) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2607 49),Z6130,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3269 63),Z7007,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3577,Z7368,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z765 15),(R (R Z4870 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),(R (R Z5620 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3769,Z7674,Z300⟩,⟨(R Z1153 u24 24),(R (R Z5024 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2211 u44 44),(R Z5763 u36 36),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6737 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z502,(R (R Z4154 u38 38) u102 102),Z502,Z502⟩,⟨Z1382,(R (R Z5313 u26 26) u86 86),Z1382,Z1382⟩,⟨(R Z2477 u44 44),(R Z5970 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3201,Z6898,Z3201,Z3201⟩⟩,⟨⟨Z684,(R (R (R Z4607 u38 38) u102 102) u112 112),Z684,Z684⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5465 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6244,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7441,(R u65 Z127 65)⟩,⟨Z917,Z4919,Z917,Z917⟩,⟨Z1990,(R (R (R Z5663 u36 36) u38 38) u102 102),Z1990,Z1990⟩,⟨Z2896,Z6580,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z346 79),Z3843,Z7721,(R u79 Z346 79)⟩,⟨Z1247,(R (R Z5077 u86 86) u96 96),Z1247,Z1247⟩,⟨(R u108 Z2276 108),(R (R Z5794 u38 38) u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3084,(R Z6789 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z545 79),(R Z4267 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1423,(R (R Z5342 u36 36) u86 86),Z1423,Z1423⟩,⟨(R u113 Z2531 113),(R Z6026 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,Z6937,Z3224,Z3224⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨Z1629,(R (R Z5522 u26 26) u36 36),Z1629,Z1629⟩,⟨(R u84 Z2693 84),Z6286,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3397,Z7109,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7150,(R u1 Z11 1)⟩,⟨(R u15 Z728 15),(R (R Z4789 u36 36) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1758 106),(R (R (R Z5557 u26 26) u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2757,Z6426,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z213 1),Z3686,Z7596,(R u1 Z213 1)⟩,⟨Z1031,(R Z4980 u96 96),Z1031,Z1031⟩,⟨(R Z2104 u42 42),(R (R Z5716 u36 36) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7813,(R u65 Z434 65)⟩,⟨Z1318,(R Z5128 u36 36),Z1318,Z1318⟩,⟨Z2342,Z5829,Z2342,Z2342⟩,⟨Z3124,(R Z6846 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z610 108),(R Z4432 u36 36),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1480,(R (R (R Z5378 u36 36) u86 86) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2569 113),Z6090,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),Z6986,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7331,(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R Z4838 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,(R (R Z5604 u96 96) u112 112),Z1815,Z1815⟩,⟨(R (R Z2805 u86 86) u102 102),Z6484,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,Z7642,(R Z270 u38 38)⟩,⟨(R u18 Z1083 18),(R (R Z5008 u96 96) u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5749 u96 96) u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6719 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z486,(R Z4080 u96 96),Z486,Z486⟩,⟨Z1345,(R Z5155 u36 36),Z1345,Z1345⟩,⟨(R u106 Z2393 106),Z5891,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3175,(R Z6880 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),(R Z4550 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R Z5415 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),Z7023,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3589,Z7395,(R (R Z87 u68 68) u82 82)⟩,⟨(R u79 Z785 79),(R (R Z4874 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1913,Z5630,Z1913,Z1913⟩,⟨(R u127 Z2852 127),Z6546,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,Z7684,(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),(R (R Z5028 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2217 108),(R (R Z5779 u36 36) u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),(R Z6744 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,Z4170,Z506,Z506⟩,⟨Z1389,(R (R Z5317 u36 36) u86 86),Z1389,Z1389⟩,⟨(R u49 Z2514 49),(R Z5992 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩,⟨⟨Z689,(R (R Z4615 u38 38) u102 102),Z689,Z689⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5476 u38 38) u102 102),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u84 Z2680 84),Z6252,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3328,Z7070,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3635,Z7451,(R Z139 u68 68)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4940 u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2019,(R Z5669 u36 36),Z2019,Z2019⟩,⟨(R Z2906 u104 104),Z6592,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u40 Z360 40),Z3854,Z7730,(R u40 Z360 40)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5084 u86 86) u112 112),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5804 u38 38) u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6812 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4276 u36 36) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1434 84),(R Z5350 u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2535 113),Z6032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3228,Z6945,Z3228,Z3228⟩⟩,⟨⟨Z709,Z4726,Z709,Z709⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5537 u26 26) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6302,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,Z7116,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7161,(R u65 Z20 65)⟩,⟨(R u15 Z736 15),(R Z4797 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1785,(R Z5565 u26 26),Z1785,Z1785⟩,⟨Z2775,Z6444,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3697,Z7619,(R u65 Z227 65)⟩,⟨(R Z1046 u17 17),Z4986,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2110 106),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2966,Z6692,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3886,Z7837,(R u65 Z447 65)⟩,⟨Z1326,Z5137,Z1326,Z1326⟩,⟨Z2347,(R Z5857 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6855 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4466,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2575 113),Z6098,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),Z6991,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z7343,(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R Z4853 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z1852 108),(R (R (R Z5608 u36 36) u38 38) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2820 63),Z6500,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z275,Z3758,Z7648,Z275⟩,⟨(R u18 Z1095 18),(R Z5013 u36 36),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6725 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4116,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1364,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5942,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3189,Z6886,Z3189,Z3189⟩⟩,⟨⟨Z669,(R Z4572 u36 36),Z669,Z669⟩,⟨Z1516,(R Z5439 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6158,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3295 127),Z7031,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7423,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4906,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5649 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u40 Z2865 40),Z6558,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3810,Z7691,(R u79 Z328 79)⟩,⟨Z1171,Z5049,Z1171,Z1171⟩,⟨(R u108 Z2224 108),(R (R Z5784 u36 36) u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),(R Z6768 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4178,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,(R (R (R Z5330 u26 26) u36 36) u86 86),Z1394,Z1394⟩,⟨(R u49 Z2521 49),(R Z6006 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3216,Z6928,Z3216,Z3216⟩⟩,⟨⟨Z693,Z4630,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5509 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2685,Z6262,Z2685,Z2685⟩,⟨Z3353,Z7078,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3642,Z7475,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R (R Z4948 u86 86) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2028 u104 104),(R (R Z5675 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2926 49),Z6600,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3863,Z7745,(R u88 Z382 88)⟩,⟨Z1265,(R (R Z5093 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2300,(R (R Z5808 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u108 Z3100 108),(R Z6819 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z567,(R Z4282 u86 86),Z567,Z567⟩,⟨(R Z1443 u96 96),(R Z5355 u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2541,Z6043,Z2541,Z2541⟩,⟨(R u63 Z3234 63),Z6970,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z713,(R Z4737 u26 26),Z713,Z713⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5541 u26 26) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6316,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,Z7120,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7171,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R (R Z4815 u26 26) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R (R Z5581 u26 26) u112 112),Z1796,Z1796⟩,⟨(R Z2779 u38 38),Z6458,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,Z7631,(R u65 Z238 65)⟩,⟨Z1069,(R Z4991 u96 96),Z1069,Z1069⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5730 u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6704,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z455,(R Z4006 u96 96),Z7841,Z455⟩,⟨(R Z1335 u82 82),(R (R Z5144 u96 96) u112 112),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2358,(R Z5863 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6861 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4510,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1496,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2596 49),Z6112,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),Z7000,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3560,Z7352,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z761 15),(R Z4862 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,(R Z5615 u36 36),Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z6524,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3763,Z7656,(R (R Z296 u86 86) u102 102)⟩,⟨Z1142,(R Z5019 u36 36),Z1142,Z1142⟩,⟨(R u106 Z2187 106),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3013,(R Z6730 u68 68),Z3013,Z3013⟩⟩,⟨⟨(R u106 Z498 106),Z4132,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1371,Z5166,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5959 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,Z6892,Z3196,Z3196⟩⟩,⟨⟨Z678,(R (R Z4598 u38 38) u102 102),Z678,Z678⟩,⟨Z1533,(R (R Z5460 u96 96) u112 112),Z1533,Z1533⟩,⟨Z2645,Z6168,Z2645,Z2645⟩,⟨Z3319,Z7035,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,Z7433,(R u1 Z103 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R Z4911 u36 36),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26)⟩,⟨(R u40 Z1980 40),(R Z5655 u96 96),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2881 u24 24),Z6568,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7696,(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),Z5054,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,(R (R Z5790 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3068,(R Z6781 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R Z4255 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,(R (R Z5337 u26 26) u86 86),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6018 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,Z6933,Z3220,Z3220⟩⟩,⟨⟨Z697,Z4676,Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5517 u26 26) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2689 84),Z6278,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3378,Z7103,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z194,Z3649,Z7487,Z194⟩,⟨Z969,(R (R Z4957 u38 38) u102 102),Z969,Z969⟩,⟨(R u40 Z2040 40),Z5686,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2932 49),Z6620,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,Z7767,(R u1 Z408 1)⟩,⟨Z1274,(R (R (R Z5106 u26 26) u38 38) u102 102),Z1274,Z1274⟩,⟨Z2314,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2314,Z2314⟩,⟨Z3108,(R Z6829 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z582,(R Z4310 u86 86),Z582,Z582⟩,⟨Z1464,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1464,Z1464⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6064,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3248 127),Z6974,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,(R Z4757 u96 96),Z717,Z717⟩,⟨Z1712,(R (R (R Z5547 u26 26) u36 36) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6338,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,Z7126,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7136,(R u1 Z5 1)⟩,⟨Z722,(R Z4786 u86 86),Z722,Z722⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5554 u26 26) u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6348,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3666,Z7584,(R u1 Z207 1)⟩,⟨Z1023,(R Z4973 u26 26),Z1023,Z1023⟩,⟨Z2083,(R (R (R Z5713 u36 36) u96 96) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6660,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3879,Z7804,(R u1 Z421 1)⟩,⟨Z1287,(R Z5123 u112 112),Z1287,Z1287⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨(R u108 Z3114 108),(R Z6840 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4418 u26 26),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1471,(R (R Z5372 u86 86) u96 96),Z1471,Z1471⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6080,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3253 127),Z6981,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z7304,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R (R Z4822 u26 26) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,(R Z5600 u96 96),Z1812,Z1812⟩,⟨(R (R Z2802 u86 86) u102 102),Z6472,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z261,Z3724,Z7639,Z261⟩,⟨Z1075,(R Z5004 u96 96),Z1075,Z1075⟩,⟨(R u106 Z2170 106),(R Z5745 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2998,(R Z6713 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4052,Z7852,(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1340 u82 82),(R Z5152 u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2380 106),Z5878,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),(R Z6873 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4534 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5411 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2609 49),Z6132,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3270 63),Z7010,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7369,(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R Z4871 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5621 u38 38) u102 102) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),Z6537,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7676,(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z5025 u38 38) u102 102) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),(R Z5767 u36 36),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3035 63),(R Z6739 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4158,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1383,(R Z5314 u86 86),Z1383,Z1383⟩,⟨(R u49 Z2509 49),(R Z5978 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3203,Z6899,Z3203,Z3203⟩⟩,⟨⟨Z685,(R (R (R Z4608 u38 38) u102 102) u112 112),Z685,Z685⟩,⟨(R Z1549 u96 96),(R (R Z5469 u36 36) u112 112),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6246,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3325,Z7065,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7442,(R u65 Z128 65)⟩,⟨Z934,Z4920,Z934,Z934⟩,⟨Z2003,(R Z5664 u36 36),Z2003,Z2003⟩,⟨(R u88 Z2898 88),Z6586,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z349,Z3847,Z7727,Z349⟩,⟨Z1248,(R (R Z5078 u36 36) u86 86),Z1248,Z1248⟩,⟨(R u108 Z2277 108),(R (R Z5795 u38 38) u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3086,(R Z6790 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4270 u86 86) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1424,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1424,Z1424⟩,⟨(R u113 Z2532 113),(R Z6027 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3225,Z6942,Z3225,Z3225⟩⟩,⟨⟨Z706,Z4706,Z706,Z706⟩,⟨(R Z1630 u24 24),(R (R (R Z5523 u26 26) u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2694,Z6288,Z2694,Z2694⟩,⟨Z3412,Z7110,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z7151,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u102 102),(R (R (R Z5558 u26 26) u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2766,Z6436,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z221 65),Z3689,Z7599,(R u65 Z221 65)⟩,⟨Z1032,(R Z4981 u36 36),Z1032,Z1032⟩,⟨(R Z2105 u42 42),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,Z7814,(R u65 Z437 65)⟩,⟨Z1320,(R (R Z5129 u38 38) u102 102),Z1320,Z1320⟩,⟨Z2343,Z5830,Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6848 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4436 u38 38) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1481,(R (R Z5379 u36 36) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2570 113),Z6092,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),Z6988,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7332,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R Z4839 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5605 u96 96),Z1817,Z1817⟩,⟨Z2806,Z6490,Z2806,Z2806⟩⟩,⟨⟨(R Z271 u38 38),Z3746,Z7643,(R Z271 u38 38)⟩,⟨Z1086,(R Z5009 u96 96),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5750 u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3004,(R Z6720 u68 68),Z3004,Z3004⟩⟩,⟨⟨Z488,(R (R Z4086 u38 38) u102 102),Z488,Z488⟩,⟨Z1355,(R (R Z5157 u38 38) u102 102),Z1355,Z1355⟩,⟨(R (R Z2398 u102 102) u112 112),Z5914,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3177,(R Z6881 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R Z4551 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5417 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6148,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3274 63),Z7024,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7397,Z88⟩,⟨(R u79 Z786 79),(R (R Z4875 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),(R Z5639 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,Z6548,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3795,Z7685,(R u15 Z317 15)⟩,⟨(R u88 Z1161 88),Z5034,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2218 108),(R Z5780 u36 36),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),(R Z6745 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨Z1390,(R (R Z5327 u26 26) u86 86),Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z5994 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3212,Z6921,Z3212,Z3212⟩⟩,⟨⟨Z690,(R (R Z4616 u38 38) u102 102),Z690,Z690⟩,⟨Z1553,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1553,Z1553⟩,⟨Z2681,Z6254,Z2681,Z2681⟩,⟨Z3345,Z7071,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z146,Z3637,Z7452,Z146⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z4941 u86 86) u96 96),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z2024 u104 104),(R Z5671 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6594,Z2912,Z2912⟩⟩,⟨⟨Z364,Z3858,Z7731,Z364⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5086 u86 86),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2288 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3096 u44 44),(R Z6814 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1435 84),(R (R Z5352 u86 86) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2536 113),Z6038,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3229,Z6960,Z3229,Z3229⟩⟩,⟨⟨Z710,Z4730,Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5538 u26 26) u96 96) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),Z6306,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3432,Z7117,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7167,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R Z4803 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R Z5574 u26 26),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2776 u38 38),Z6446,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3701,Z7628,(R u65 Z232 65)⟩,⟨(R Z1048 u17 17),(R Z4987 u112 112),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2115 106),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2976,Z6696,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),Z3978,Z7838,(R u65 Z449 65)⟩,⟨Z1327,(R (R Z5138 u36 36) u96 96),Z1327,Z1327⟩,⟨Z2348,(R Z5858 u112 112),Z2348,Z2348⟩,⟨(R u63 Z3139 63),(R Z6857 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4470 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1492,Z1492⟩,⟨(R Z2593 u82 82),Z6100,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3543,Z7344,(R u18 (R u1 Z38 1) 18)⟩,⟨Z758,(R (R Z4855 u96 96) u112 112),Z758,Z758⟩,⟨(R u108 Z1858 108),(R Z5609 u36 36),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2821 63),Z6504,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3759,Z7649,Z284⟩,⟨(R Z1100 u24 24),(R Z5016 u36 36),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2179 106),(R (R (R Z5755 u36 36) u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3009,(R Z6727 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z495 106),Z4118,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1366,(R (R Z5162 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5954 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3191,Z6889,Z3191,Z3191⟩⟩,⟨⟨Z671,(R Z4588 u36 36),Z671,Z671⟩,⟨Z1520,(R Z5444 u36 36),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z6160,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7032,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,Z7424,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4908,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨(R u40 Z2871 40),Z6560,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,Z7693,(R u79 Z331 79)⟩,⟨Z1181,Z5050,Z1181,Z1181⟩,⟨(R u108 Z2225 108),(R (R Z5785 u36 36) u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3061 127),(R Z6769 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4180,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1400,(R (R (R (R Z5331 u26 26) u38 38) u86 86) u102 102),Z1400,Z1400⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6013 u68 68),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3217,Z6929,Z3217,Z3217⟩⟩,⟨⟨Z694,(R Z4634 u112 112),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5510 u26 26) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2686 84),Z6264,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3357,Z7080,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3644,Z7476,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z4950 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2029,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6606,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3864,Z7755,(R u88 Z393 88)⟩,⟨Z1267,(R Z5103 u26 26),Z1267,Z1267⟩,⟨Z2301,(R (R Z5809 u38 38) u102 102),Z2301,Z2301⟩,⟨Z3101,(R Z6825 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z573,(R Z4294 u86 86),Z573,Z573⟩,⟨Z1447,(R Z5361 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6050,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),Z6971,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z714,(R Z4740 u96 96),Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6326,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,Z7122,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7172,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R (R Z4816 u26 26) u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,(R (R Z5583 u26 26) u112 112),Z1797,Z1797⟩,⟨Z2781,Z6460,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7632,(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R (R Z4993 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5731 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6706,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z459,(R (R Z4014 u38 38) u102 102),Z7842,Z459⟩,⟨(R Z1336 u82 82),(R Z5146 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2364,(R Z5864 u112 112),Z2364,Z2364⟩,⟨(R u127 Z3153 127),(R Z6862 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1497,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2597 49),Z6120,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),Z7003,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,Z7354,(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z4863 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R Z5616 u36 36),Z1886,Z1886⟩,⟨(R u127 Z2837 127),Z6526,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3764,Z7658,(R (R Z297 u86 86) u102 102)⟩,⟨Z1148,(R Z5020 u36 36),Z1148,Z1148⟩,⟨Z2189,(R (R (R Z5759 u36 36) u38 38) u102 102),Z2189,Z2189⟩,⟨Z3018,(R Z6733 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,⟨Z1375,(R Z5188 u112 112),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,Z6893,Z3197,Z3197⟩⟩,⟨⟨Z679,(R (R Z4600 u38 38) u102 102),Z679,Z679⟩,⟨Z1536,(R Z5462 u96 96),Z1536,Z1536⟩,⟨Z2647,Z6234,Z2647,Z2647⟩,⟨Z3320,Z7036,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7434,(R u1 Z104 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z4912 u38 38) u102 102),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u40 Z1983 40),(R (R Z5659 u96 96) u112 112),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2886,Z6570,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7703,(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5056,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5791 u38 38) u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3071,(R Z6782 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4259 u26 26) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5339 u26 26) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),(R Z6020 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,Z6934,Z3221,Z3221⟩⟩,⟨⟨Z702,(R Z4694 u112 112),Z702,Z702⟩,⟨Z1625,(R Z5518 u26 26),Z1625,Z1625⟩,⟨Z2690,Z6280,Z2690,Z2690⟩,⟨Z3380,Z7106,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,Z7488,(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4966 u26 26),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z2050 40),Z5700,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2940 113),Z6622,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,Z7768,(R u1 Z411 1)⟩,⟨Z1282,(R (R Z5111 u26 26) u112 112),Z1282,Z1282⟩,⟨Z2318,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2318,Z2318⟩,⟨(R u108 Z3109 108),(R Z6835 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4327 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1465,(R (R Z5365 u86 86) u96 96),Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6068,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z6976,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z718,(R Z4758 u36 36),Z718,Z718⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5548 u26 26) u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2738 113),Z6340,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,Z7127,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7144,(R u1 Z8 1)⟩,⟨Z723,(R Z4787 u86 86),Z723,Z723⟩,⟨(R u106 Z1752 106),(R (R (R (R Z5555 u26 26) u38 38) u102 102) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2750,Z6410,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z211 1),Z3668,Z7587,(R u1 Z211 1)⟩,⟨Z1025,(R Z4977 u26 26),Z1025,Z1025⟩,⟨Z2095,(R (R Z5714 u36 36) u96 96),Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6662,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,Z7805,(R u1 Z424 1)⟩,⟨Z1315,Z5125,Z1315,Z1315⟩,⟨Z2339,(R Z5824 u112 112),Z2339,Z2339⟩,⟨(R u108 Z3116 108),(R Z6844 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4426 u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1478,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1478,Z1478⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6085,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3254 127),Z6982,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z7305,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R Z4823 u26 26),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z5602 u96 96),Z1813,Z1813⟩,⟨(R (R Z2803 u86 86) u102 102),Z6480,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z268,Z3733,Z7640,Z268⟩,⟨(R u18 Z1081 18),(R Z5006 u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u106 Z2172 106),(R (R Z5747 u96 96) u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3001 106),(R Z6715 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4059 u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1341,(R (R Z5153 u36 36) u112 112),Z1341,Z1341⟩,⟨(R u106 Z2381 106),Z5882,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),(R Z6878 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4538 u96 96) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5413 u86 86) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3271 63),Z7012,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7384,(R u65 Z68 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R (R Z5622 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7682,(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),(R (R Z5026 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2214 u44 44),(R (R Z5775 u36 36) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3036 63),(R Z6740 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4160,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1387,(R Z5315 u86 86),Z1387,Z1387⟩,⟨(R u49 Z2510 49),(R Z5982 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,Z6900,Z3208,Z3208⟩⟩,⟨⟨Z686,(R (R Z4610 u38 38) u102 102),Z686,Z686⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5473 u38 38) u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6248,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3326,Z7066,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7443,(R u65 Z129 65)⟩,⟨Z935,(R (R Z4938 u26 26) u86 86),Z935,Z935⟩,⟨Z2015,(R Z5667 u36 36),Z2015,Z2015⟩,⟨(R u88 Z2900 88),Z6588,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z353,Z3848,Z7728,Z353⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R (R Z5079 u38 38) u86 86) u102 102),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5802 u38 38) u102 102),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6791 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4271 u86 86) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1428 84),(R Z5346 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2533 113),(R Z6028 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3226,Z6943,Z3226,Z3226⟩⟩,⟨⟨Z707,(R Z4710 u112 112),Z707,Z707⟩,⟨(R Z1631 u24 24),(R (R (R Z5532 u26 26) u36 36) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,Z6290,Z2700,Z2700⟩,⟨Z3417,Z7114,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3493,Z7159,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z733 15),(R Z4794 u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1765,(R (R Z5562 u26 26) u112 112),Z1765,Z1765⟩,⟨Z2768,Z6438,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3690,Z7604,(R u65 Z225 65)⟩,⟨Z1038,(R (R Z4982 u38 38) u102 102),Z1038,Z1038⟩,⟨(R Z2107 u42 42),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,Z6672,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7815,(R u65 Z440 65)⟩,⟨Z1321,(R Z5134 u112 112),Z1321,Z1321⟩,⟨Z2344,(R Z5853 u112 112),Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R Z6852 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4448,Z618,Z618⟩,⟨Z1482,(R (R Z5381 u36 36) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2572 113),Z6094,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),Z6989,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z7333,Z35⟩,⟨(R u79 Z754 79),Z4848,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z1846 108),(R Z5606 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2814 63),Z6494,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3747,Z7644,(R Z272 u38 38)⟩,⟨(R u18 Z1093 18),(R Z5011 u96 96),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5751 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3006,(R Z6721 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4088 u38 38) u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1356,(R (R Z5159 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2401,Z5915,Z2401,Z2401⟩,⟨Z3183,(R Z6882 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4554 u36 36) u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R (R Z5421 u26 26) u36 36),Z1514,Z1514⟩,⟨(R u113 Z2624 113),Z6153,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),Z7025,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,Z7412,(R u1 Z89 1)⟩,⟨(R u79 Z789 79),Z4878,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),Z5640,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,Z6554,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3799,Z7687,(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),(R Z5043 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2219 108),(R Z5782 u36 36),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3051 127),(R Z6746 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4174 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,(R (R Z5328 u26 26) u86 86),Z1392,Z1392⟩,⟨(R u49 Z2516 49),(R Z5996 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3213,Z6922,Z3213,Z3213⟩⟩,⟨⟨Z691,(R (R Z4618 u38 38) u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5479 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2682 84),Z6256,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3351,Z7072,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3639,Z7459,Z152⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4942 u36 36) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z5672 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6596,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3860,Z7732,(R u40 Z366 40)⟩,⟨Z1262,Z5089,Z1262,Z1262⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z5806 u38 38) u102 102),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R Z3097 u44 44),(R Z6817 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z562,(R (R (R Z4279 u38 38) u86 86) u102 102),Z562,Z562⟩,⟨Z1436,(R (R Z5353 u36 36) u86 86),Z1436,Z1436⟩,⟨(R u113 Z2538 113),Z6040,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3232 63),Z6965,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z711,Z4733,Z711,Z711⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5539 u26 26) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2713 49),Z6310,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3433,Z7118,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7168,(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R (R Z4804 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R (R Z5577 u26 26) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u38 38),Z6454,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,Z7629,(R u65 Z233 65)⟩,⟨Z1063,Z4988,Z1063,Z1063⟩,⟨(R u106 Z2116 106),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),Z6700,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3980,Z7839,(R u65 Z450 65)⟩,⟨Z1330,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1330,Z1330⟩,⟨Z2351,(R Z5859 u112 112),Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R Z6859 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4478 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),Z1494,Z1494⟩,⟨Z2594,Z6106,Z2594,Z2594⟩,⟨(R u127 Z3263 127),Z6998,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z7349,(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4858 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5613 u36 36) u112 112),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u63 Z2824 63),Z6512,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3760,Z7650,(R Z294 u86 86)⟩,⟨Z1129,(R (R Z5017 u36 36) u112 112),Z1129,Z1129⟩,⟨(R u106 Z2180 106),(R (R (R Z5756 u36 36) u38 38) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3010 106),(R Z6728 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z496,(R Z4126 u86 86),Z496,Z496⟩,⟨Z1369,(R (R Z5163 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5957 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z6890,Z3194,Z3194⟩⟩,⟨⟨Z676,(R (R Z4590 u38 38) u102 102),Z676,Z676⟩,⟨(R Z1523 u26 26),Z5449,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2635 113),Z6164,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z7033,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7430,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4909,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z5653 u36 36) u96 96),Z1977,Z1977⟩,⟨(R u40 Z2873 40),Z6562,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,Z7694,(R u79 Z334 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5052 u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R Z5786 u36 36),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6777 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4184,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1401,(R (R Z5334 u26 26) u86 86),Z1401,Z1401⟩,⟨(R u113 Z2525 113),(R Z6014 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3218,Z6930,Z3218,Z3218⟩⟩,⟨⟨Z695,Z4638,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5511 u26 26) u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z6270,Z2687,Z2687⟩,⟨Z3359,Z7081,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3645,Z7484,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z951 84),(R Z4951 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2038 40),(R (R Z5678 u38 38) u102 102),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2929 49),Z6616,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3866,Z7765,(R (R Z401 u68 68) u104 104)⟩,⟨Z1268,(R (R Z5104 u26 26) u96 96),Z1268,Z1268⟩,⟨Z2302,(R (R Z5810 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u108 Z3105 108),(R Z6826 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z576,(R (R Z4298 u86 86) u112 112),Z576,Z576⟩,⟨Z1452,(R Z5362 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6058,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),Z6972,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,(R (R Z4742 u38 38) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5543 u26 26) u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6334,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,Z7124,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,Z7295,(R u65 Z26 65)⟩,⟨(R u79 Z746 79),(R (R (R Z4817 u26 26) u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,Z5593,Z1798,Z1798⟩,⟨Z2790,Z6462,Z2790,Z2790⟩⟩,⟨⟨Z244,Z3718,Z7633,Z244⟩,⟨(R Z1071 u86 86),(R Z4998 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5739 u96 96) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2992,Z6708,Z2992,Z2992⟩⟩,⟨⟨Z470,Z4018,Z7849,Z470⟩,⟨Z1337,(R Z5147 u96 96),Z1337,Z1337⟩,⟨(R (R Z2369 u38 38) u42 42),Z5866,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6870 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5396 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6122,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),Z7005,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3572,Z7359,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z763 15),(R (R Z4864 u36 36) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),(R (R Z5617 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),Z6532,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3765,Z7663,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R (R Z5021 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2203,(R (R (R Z5760 u36 36) u38 38) u102 102),Z2203,Z2203⟩,⟨(R u63 Z3023 63),(R Z6735 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4144,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1377,(R Z5189 u112 112),Z1377,Z1377⟩,⟨(R u40 Z2468 40),(R Z5966 u68 68),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3198,Z6895,Z3198,Z3198⟩⟩,⟨⟨Z682,(R (R Z4604 u38 38) u102 102),Z682,Z682⟩,⟨Z1545,(R Z5463 u96 96),Z1545,Z1545⟩,⟨(R Z2668 u36 36),Z6236,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3321,Z7056,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z113,Z3617,Z7436,Z113⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z4916,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R u40 Z1984 40),(R Z5661 u96 96),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u88 Z2889 88),Z6572,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3832,Z7719,(R u79 Z343 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5074 u26 26) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3073,(R Z6783 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z543 79),(R Z4262 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5340 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),(R Z6022 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3222,Z6935,Z3222,Z3222⟩⟩,⟨⟨Z703,(R Z4696 u112 112),Z703,Z703⟩,⟨(R Z1627 u24 24),(R Z5519 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2691 84),Z6282,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3392,Z7107,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,Z7567,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4968 u26 26) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5704 u112 112),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2943 113),Z6624,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7784,(R u1 Z414 1)⟩,⟨Z1283,(R Z5114 u26 26),Z1283,Z1283⟩,⟨Z2319,(R (R Z5814 u38 38) u102 102),Z2319,Z2319⟩,⟨Z3110,(R Z6836 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4334 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1468,(R (R Z5367 u86 86) u96 96),Z1468,Z1468⟩,⟨(R u49 Z2547 49),Z6070,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),Z6978,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R (R Z4759 u38 38) u102 102),Z719,Z719⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5550 u26 26) u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z6342,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7129,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34967 ok34967)
