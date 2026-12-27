import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s22351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080983768276009050) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 136351656640566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 135804116164807) (lf 8117333079141820743688) (lf 135804116164807) (lf 135804116164807)) (lf 2056431)) (node (node (lf 9740061028098951421958) (lf 8855364976076177129488) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11289920813158002606098) (lf 136354475212896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 843877) (lf 9002893894868871446548) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 720655664502898824) (lf 1015832) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516151) (lf 891817739512496148) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 1098971775351783466) (lf 7181262891) (lf 7181262891)) (lf 3293523)) (node (node (lf 10477894764999764770828) (lf 954855485616947240) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8781650092016033906830) (lf 882810542673657912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724936103172250681428) (lf 136352529055768))) (node (node (node (lf 1335435) (lf 1116971880478343184) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 1117005965339246650) (lf 11342766217) (lf 11342766217)) (node (lf 8120967193) (lf 990866690986868744) (lf 8120967193) (lf 8120967193)) (lf 8657838145)) (node (node (lf 5033517067) (lf 131948911755288) (lf 5033517067) (lf 5033517067)) (node (lf 2007189) (lf 9150593984532266614870) (lf 2007189) (lf 2007189)) (node (lf 1892515) (lf 101158828245028) (lf 1892515) (lf 1892515)) (lf 3244337)) (node (node (lf 14161191059) (lf 1117015860944044056) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 107758515421220) (lf 1728707) (lf 1728707)) (node (lf 16175177963) (lf 945857082320945200) (lf 16175177963) (lf 16175177963)) (lf 3162467)) (node (node (lf 1269911) (lf 8265096200508301541416) (lf 1269911) (lf 1269911)) (node (lf 133605361361107) (lf 990900776048754758) (lf 133605361361107) (lf 133605361361107)) (lf 7986667575) (lf 11678277678))) (node (node (node (lf 10000343173) (lf 8855193839290336739344) (lf 10000343173) (lf 10000343173)) (node (lf 1941645) (lf 116556554731584) (lf 1941645) (lf 1941645)) (node (lf 53332555817045) (lf 7231952416195958210572) (lf 53332555817045) (lf 53332555817045)) (lf 3244301)) (node (node (lf 79174300680324) (lf 963865983540641816) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968320663) (lf 860288693024784392) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876165) (lf 107757508788260) (lf 1876165) (lf 1876165)) (lf 3522875)) (node (node (lf 14295408787) (lf 123151745286172) (lf 14295408787) (lf 14295408787)) (node (lf 15503909063) (lf 860285396503117862) (lf 15503909063) (lf 15503909063)) (node (lf 16040911055) (lf 990902974870536240) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 4362346513) (lf 116559910174766) (lf 4362346513) (lf 4362346513)) (node (lf 51132995625029) (lf 1099000919389798492) (lf 51132995625029) (lf 51132995625029)) (lf 16712130745) (lf 1335360))) (node (node (node (lf 11208351879) (lf 1080943082922786832) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 117661971955796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 6789167512429386874900) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 7600842263877932630150) (lf 8321974296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279021593) (lf 860288693293219852) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711999657) (lf 990883183661023270) (lf 16711999657) (lf 16711999657)) (lf 3211591)) (node (node (lf 1677893641) (lf 1008923970718318620) (lf 1677893641) (lf 1677893641)) (node (lf 1053962173398212802) (lf 105015708942384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 990893079265935416) (lf 7852679219) (lf 7852679219)) (lf 10938974232)) (node (node (lf 1368103) (lf 9150666020136072118318) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 8117233999950018412552) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227553884) (lf 15033720928)))) (node (node (node (node (lf 155659) (lf 1117024659922944112) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 9150593966940080570422) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951382) (lf 891787497708060680) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1958111)) (node (node (lf 11342520455) (lf 8855401004873196158992) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 16644014200) (lf 16308920467) (lf 16308920467)) (node (lf 876647) (lf 8117513229723985657876) (lf 876647) (lf 876647)) (lf 3424553)) (node (node (lf 87970662170760) (lf 1117005965339246616) (lf 87970662170760) (lf 87970662170760)) (node (lf 11806208975238511067168) (lf 990873288258060308) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906726059) (lf 7453376411968333201450) (lf 15906726059) (lf 15906726059)) (lf 3391835)) (node (node (lf 10478164982626875768844) (lf 1116985074618204200) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 62128917192721) (lf 909834889686761540) (lf 62128917192721) (lf 62128917192721)) (lf 136905641320661) (lf 1597468))) (node (node (node (lf 7158066364012550996100) (lf 9663905808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 14227767360) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357961242) (lf 666609713886167052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303889133792)) (node (node (lf 13624254603) (lf 819747494782369816) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508531) (lf 9150666047623862812768) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990851) (lf 5369102372) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 14161240211) (lf 136347764326424) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 12818448420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211047) (lf 891820483057057840) (lf 7584211047) (lf 7584211047)) (lf 3195245)) (node (node (lf 1564823) (lf 8855446054063609479208) (lf 1564823) (lf 1564823)) (node (lf 120410953375891) (lf 990902981514461258) (lf 120410953375891) (lf 120410953375891)) (lf 16712130743) (lf 100066497396790))) (node (node (node (lf 13221666949) (lf 95667175669776) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 1080987063388209216) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718605853) (lf 882782498147827724) (lf 68725718605853) (lf 68725718605853)) (lf 3375377)) (node (node (lf 3154255887) (lf 100059450884120) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 909801897895477256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 120952453726244) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 3691192343) (lf 13825064988) (lf 3691192343) (lf 3691192343)) (node (lf 1630405) (lf 909832139229970470) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 120952453726256) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 15033704592) (lf 131953073193006) (lf 15033704592) (lf 15033704592)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284664) (lf 119857706909760))) (node (node (node (lf 13356032135) (lf 963849490866372624) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 136353669906516) (lf 35737416622097) (lf 35737416622097)) (node (lf 778319) (lf 882786895388868628) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 44531361898509) (lf 117653516058648) (lf 44531361898509) (lf 44531361898509)) (node (lf 136901614297257) (lf 1004423672578670604) (lf 136901614297257) (lf 136901614297257)) (node (lf 16175112361) (lf 7453313359374526644262) (lf 16175112361) (lf 16175112361)) (lf 3162443)) (node (node (lf 84626873552489231146975240) (lf 783718698434543656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8634058124478159274122) (lf 12818448432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 990899676335702084) (lf 16443662547) (lf 16443662547)) (lf 10939269144)) (node (node (lf 88858040197222780681601030) (lf 1116992771199549494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117112149942421) (lf 828737101985251336) (lf 117112149942421) (lf 117112149942421)) (lf 1056863) (lf 16644333688)))) (node (node (node (node (lf 1204357) (lf 819734300642705424) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 116553870213178) (lf 31338833174537) (lf 31338833174537)) (node (lf 8120885333) (lf 990866690986606600) (lf 8120885333) (lf 8120885333)) (lf 8658067577)) (node (node (lf 11342585993) (lf 9150666003643397701648) (lf 11342585993) (lf 11342585993)) (node (lf 12416606357) (lf 8265105231896812109908) (lf 12416606357) (lf 12416606357)) (node (lf 1892581) (lf 91262686642212) (lf 1892581) (lf 1892581)) (lf 3244331)) (node (node (lf 1812111379) (lf 1080980466318344216) (lf 1812111379) (lf 1812111379)) (node (lf 96718788228421268019740704) (lf 1098983322371915796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 891810587452260400) (lf 16846250155) (lf 16846250155)) (lf 3277149)) (node (node (lf 221199) (lf 119858042454056) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 990899676537126980) (lf 1728595) (lf 1728595)) (lf 16712114405) (lf 11274616867))) (node (node (node (lf 4630585349) (lf 1116971880478375952) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 16107044928) (lf 11745452171) (lf 11745452171)) (node (lf 121510733439131) (lf 76971182948364) (lf 121510733439131) (lf 121510733439131)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 963862685005709336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 860264503768612872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852630117) (lf 134148203610148) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 15944596496403) (lf 954858784151683100) (lf 15944596496403) (lf 15944596496403)) (node (lf 1026937276495052932) (lf 120959097602084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927727) (lf 1062957271447273520) (lf 7449927727) (lf 7449927727)) (lf 3482023)) (node (node (lf 1318945) (lf 11677466670) (lf 1318945) (lf 1318945)) (node (lf 8929188018558074372242) (lf 120959097602128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781943) (lf 1008906383028650038))) (node (node (node (lf 2617319431) (lf 8855220860888101011472) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 136347764326464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718556701) (lf 81367081975828) (lf 68725718556701) (lf 68725718556701)) (lf 3522833)) (node (node (lf 9731956871) (lf 954863182198259736) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 1062924286098661384) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892519) (lf 1062970465587003428) (lf 1892519) (lf 1892519)) (lf 3547567)) (node (node (lf 12282159239) (lf 15033171996) (lf 12282159239) (lf 12282159239)) (node (lf 13289160840) (lf 1004423674323501094) (lf 13289160840) (lf 13289160840)) (node (lf 13577380161132323242032) (lf 1062970465587003440) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3408255)) (node (node (lf 417827) (lf 8855392014166615818286) (lf 417827) (lf 417827)) (node (lf 6241820693) (lf 7453115184498247565320) (lf 6241820693) (lf 6241820693)) (lf 8255135803) (lf 13825761358))) (node (node (node (lf 22541129293831) (lf 113259361976336) (lf 22541129293831) (lf 22541129293831)) (node (lf 62126769446953) (lf 131955757547606) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827023) (lf 1062930883168043028) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 44533509398541) (lf 8322023448) (lf 44533509398541) (lf 44533509398541)) (node (lf 67623924949035) (lf 81370236092436) (lf 67623924949035) (lf 67623924949035)) (node (lf 2040049) (lf 990883183661285414) (lf 2040049) (lf 2040049)) (lf 3457359)) (node (node (lf 6107389979) (lf 8264925063722461151272) (lf 6107389979) (lf 6107389979)) (node (lf 131405532717255) (lf 120952655151152) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 9002956971651933814852) (lf 16846315731) (lf 16846315731)) (lf 1597464)) (node (node (lf 96218610196615) (lf 1008906378532094006) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704470204565) (lf 747672308155727880) (lf 134704470204565) (lf 134704470204565)) (lf 974959) (lf 1597564)))) (node (node (node (node (lf 1204359) (lf 954842291477086224) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 14362001466) (lf 31339370061833) (lf 31339370061833)) (node (lf 8120885273) (lf 828737103596027912) (lf 8120885273) (lf 8120885273)) (lf 8658034801)) (node (node (lf 2885787659) (lf 229400) (lf 2885787659) (lf 2885787659)) (node (lf 16443138197) (lf 8855446078252865290324) (lf 16443138197) (lf 16443138197)) (node (lf 1876131) (lf 990883183660941348) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 5570453523) (lf 1117010363385823256) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 6375735332) (lf 680003) (lf 680003)) (node (lf 1639371844329750628) (lf 882806686598234160) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3473761)) (node (node (lf 1319063) (lf 11275305000) (lf 1319063) (lf 1319063)) (node (lf 102158438020455122562727954) (lf 1098986074036666436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147479) (lf 1008898686447255592))) (node (node (node (lf 2483200005) (lf 7600815242275805528080) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 963886874261880896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675162) (lf 882782497342357516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 1206973497100812292) (lf 819750793317302296) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 74773166325768) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564517) (lf 101160438923300) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 10182981046451145187346) (lf 1116992771199516700) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736550504384708614) (lf 134153237332004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 990900775847247920) (lf 16175194319) (lf 16175194319)) (lf 3252619)) (node (node (lf 6509830173) (lf 1080959575597252654) (lf 6509830173) (lf 6509830173)) (node (lf 6241820755) (lf 1098993770618060882) (lf 6241820755) (lf 6241820755)) (lf 8121147509) (lf 117658683621434))) (node (node (node (lf 9597689991) (lf 7822239221555506102288) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 123159127523406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123160135155924) (lf 990873288056274964) (lf 123160135155924) (lf 123160135155924)) (lf 3326229)) (node (node (lf 13892706443) (lf 100063880069144) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 105012755988492) (lf 66524279136281) (lf 66524279136281)) (node (lf 15503777959) (lf 882796790993518630) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 13745439023113) (lf 963883575726948380) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175328513094792527882) (lf 990896932791222314) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17248952557) (lf 7748515317645549535288) (lf 17248952557) (lf 17248952557)) (lf 10939293754)) (node (node (lf 1315073083908046852) (lf 8855401021365870575662) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327672045637) (lf 666607514057605128) (lf 64327672045637) (lf 64327672045637)) (lf 70926889558125) (lf 14362632278))) (node (node (node (lf 79790579942186610048679940) (lf 123154966773776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11216124835161333678120) (lf 131956025983066) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 140752589668572) (lf 7748461254658811691028) (lf 140752589668572) (lf 140752589668572)) (lf 3227941)) (node (node (lf 82209907429036952849072140) (lf 14630469656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11585104751532957843482) (lf 81370236190740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117024664420122792) (lf 909820588183650346) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3244369)) (node (node (lf 15944730714125) (lf 100066832859176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1071978770998051014) (lf 134153237332016) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 1098999263142838352) (lf 2007157) (lf 2007157)) (lf 123156241842200)) (node (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098995421161226388) (lf 8117315064743311228936) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105591) (lf 1117009268907638868))))) (node (node (node (node (node (lf 155653) (lf 1080987066810892384) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 12214829110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211661586583) (lf 801715503818473480) (lf 118211661586583) (lf 118211661586583)) (lf 2056383)) (node (node (lf 9740061028098951421956) (lf 8855391997673941401616) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11289920815357025861650) (lf 15033401440) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 876645) (lf 9002902902068126203924) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 720655664502898824) (lf 963883575726948376) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516143) (lf 909832138022010900) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 7231952432688632627242) (lf 16040960235) (lf 16040960235)) (lf 3342675)) (node (node (lf 10478164982626875818004) (lf 963862685005905960) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 62128917192783) (lf 945860937456959544) (lf 62128917192783) (lf 62128917192783)) (lf 13724918087124272316500) (lf 10939219996))) (node (node (node (lf 1597579) (lf 79173158895632) (lf 1597579) (lf 1597579)) (node (lf 12416524425) (lf 1008923970718318650) (lf 12416524425) (lf 12416524425)) (node (lf 1549291054145634328) (lf 8707854069482969071624) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17249018097)) (node (node (lf 9597722763) (lf 136347495137304) (lf 9597722763) (lf 9597722763)) (node (lf 134152768077972) (lf 1008923972597448790) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990891) (lf 107756703318052) (lf 1990891) (lf 1990891)) (lf 3309873)) (node (node (lf 12013723795) (lf 123153624596504) (lf 12013723795) (lf 12013723795)) (node (lf 1459221260487139394) (lf 108864469516324) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175177957) (lf 990893079265738800) (lf 16175177957) (lf 16175177957)) (lf 3309923)) (node (node (lf 1269903) (lf 9150539916047970631720) (lf 1269903) (lf 1269903)) (node (lf 120410819158163) (lf 1004423676470984774) (lf 120410819158163) (lf 120410819158163)) (lf 16712130803) (lf 13087653934))) (node (node (node (lf 13221568645) (lf 9150341744470226436112) (lf 13221568645) (lf 13221568645)) (node (lf 15839084684) (lf 1008923970718318656) (lf 15839084684) (lf 15839084684)) (node (lf 68725987057755) (lf 828739302619283468) (lf 68725987057755) (lf 68725987057755)) (lf 3260685)) (node (node (lf 1171471) (lf 1008901980485435416) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 828737104602660872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443613413) (lf 1062957271447273508) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 14295408773) (lf 131948912050204) (lf 14295408773) (lf 14295408773)) (node (lf 14430036103) (lf 860288695038050342) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 1062960569982206000) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 6509830161) (lf 117659421818926) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045651) (lf 1099008064269221996) (lf 64327672045651) (lf 64327672045651)) (lf 17249018101) (lf 548928))) (node (node (node (lf 13355835527) (lf 1116971880478621712) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 119860995244116) (lf 35737416622121) (lf 35737416622121)) (node (lf 794719) (lf 7453250299084138692628) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 1187857) (lf 524312) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242289688) (lf 882810539720867852) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892521) (lf 1062940778772693030) (lf 1892521) (lf 1892521)) (lf 3227975)) (node (node (lf 3825410069) (lf 1080987063388209180) (lf 3825410069) (lf 3825410069)) (node (lf 981897982089117834) (lf 107764957872176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 1098979471933440056) (lf 7718199347) (lf 7718199347)) (lf 92369915805720)) (node (node (lf 30239724216359) (lf 1080959576402952238) (lf 30239724216359) (lf 30239724216359)) (node (lf 134705007206611) (lf 9002677715489687502856) (lf 134705007206611) (lf 134705007206611)) (lf 14020088513050675347548) (lf 15033983072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 79166716444688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 9150666024534118629430) (lf 22542605918217) (lf 22542605918217)) (node (lf 1108007568553853078) (lf 909801896485978120) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1958079)) (node (node (lf 92918464454789) (lf 9150548910053085855760) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945163411) (lf 7896161339924160348238) (lf 133602945163411) (lf 133602945163411)) (node (lf 942183) (lf 9002956945263654748180) (lf 942183) (lf 942183)) (lf 3506473)) (node (node (lf 87970662154376) (lf 113258019799064) (lf 87970662154376) (lf 87970662154376)) (node (lf 11806492703664705568816) (lf 1004423673115541524) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040943819) (lf 7748542331546732412970) (lf 16040943819) (lf 16040943819)) (lf 3473755)) (node (node (lf 270363) (lf 113260972589096) (lf 270363) (lf 270363)) (node (lf 1513271053890756686) (lf 909834883244310596) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712114419) (lf 117660831105052))) (node (node (node (lf 872488965) (lf 927820693310242832) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 14362001472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 104576584825608357357895706) (lf 666609716033650700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162371)) (node (node (lf 11476787339) (lf 92363272028184) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 1117024657305698416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990819) (lf 115454224236580) (lf 1990819) (lf 1990819)) (lf 3309875)) (node (node (lf 14161436819) (lf 11274616860) (lf 14161436819) (lf 14161436819)) (node (lf 11953940565910645915652) (lf 6375997476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 909834881834975280) (lf 7584211023) (lf 7584211023)) (lf 3244397)) (node (node (lf 1564815) (lf 9150593959243499175976) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 1004423676739420234) (lf 133605092909203) (lf 133605092909203)) (lf 16577880279) (lf 12215148598))) (node (node (node (lf 882786900221427845) (lf 7822203192758487072784) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 61026184060967) (lf 1117015860944044096) (lf 61026184060967) (lf 61026184060967)) (node (lf 68725987057749) (lf 9002893890470824935436) (lf 68725987057749) (lf 68725987057749)) (lf 3440913)) (node (node (lf 5301739535) (lf 100059853537304) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 945830694914506760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1958119) (lf 129749620490276) (lf 1958119) (lf 1958119)) (lf 3473729)) (node (node (lf 5838675991) (lf 14227767324) (lf 5838675991) (lf 5838675991)) (node (lf 13356277897) (lf 105014501179430) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946257) (lf 129749620490288) (lf 62129856946257) (lf 62129856946257)) (lf 3539325)) (node (node (lf 303139) (lf 136351119769646) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 630578717843881992) (lf 64327135158293) (lf 64327135158293)) (lf 2056315) (lf 123156241842240))) (node (node (node (lf 7305658333200028598407) (lf 1008885487811166224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 14228095060) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843423) (lf 81369229557780) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 26939175854089) (lf 123151745286168) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622825) (lf 1062926485121916940) (lf 16711622825) (lf 16711622825)) (node (lf 2040037) (lf 828753596270444582) (lf 2040037) (lf 2040037)) (lf 3195211)) (node (node (lf 3959660571) (lf 95668786282536) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 6375997488) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1062957271447371844) (lf 16443662515) (lf 16443662515)) (lf 286744)) (node (node (lf 88859811120685952419553314) (lf 12214337590) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 134704470319253) (lf 882780298319003656) (lf 134704470319253) (lf 134704470319253)) (lf 1007735) (lf 16643981379)))) (node (node (node (node (lf 1335429) (lf 79169132363792) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 131948912050234) (lf 31339370061861) (lf 31339370061861)) (node (lf 5839167513) (lf 1062924286098276360) (lf 5839167513) (lf 5839167513)) (lf 8658067569)) (node (node (lf 756683911430455428) (lf 1116971880747565072) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16443187379) (lf 8855401042256591503444) (lf 16443187379) (lf 16443187379)) (node (lf 1925349) (lf 828753594659684388) (lf 1925349) (lf 1925349)) (lf 3260715)) (node (node (lf 3422724115) (lf 1117009263874179096) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 105014500835364) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 97861903990832) (lf 15772246187) (lf 15772246187)) (lf 3318163)) (node (node (lf 778267) (lf 123156577386536) (lf 778267) (lf 778267)) (node (lf 50033618214931) (lf 1004423676336767044) (lf 50033618214931) (lf 50033618214931)) (lf 16712114389) (lf 11275624488))) (node (node (node (lf 1409392645) (lf 6420223621556246741008) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 16643981376) (lf 15772016811) (lf 15772016811)) (node (lf 138003407855819) (lf 747674507178983436) (lf 138003407855819) (lf 138003407855819)) (lf 3285391)) (node (node (lf 1155085) (lf 1008898681950502936) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 860268901815189512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693637) (lf 882806686598234148) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 15944596496389) (lf 1080959575597105180) (lf 15944596496389) (lf 15944596496389)) (node (lf 1630279) (lf 122610311200804) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 1098986069003108400) (lf 7449731119) (lf 7449731119)) (lf 3539313)) (node (node (lf 2214830105) (lf 954858784151830574) (lf 2214830105) (lf 2214830105)) (node (lf 8929206032956583854226) (lf 122610311200848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577650871) (lf 1080963977066709046))) (node (node (node (lf 4764803079) (lf 9150368766067990708240) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 116562057658446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839492374438441861204) (lf 882786895388770324) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3178773)) (node (node (lf 11745239183) (lf 1008906378532012056) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 1098983321566609416) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911047) (lf 1099008059235991588) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 14429642887) (lf 16107044892) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 1062954526560845862) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 1098999263142838320) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3441023)) (node (node (lf 1368227) (lf 9150539919346505515054) (lf 1368227) (lf 1368227)) (node (lf 7852433477) (lf 8117197971152999383048) (lf 7852433477) (lf 7852433477)) (lf 16846315739) (lf 13826023502))) (node (node (node (lf 22541129293829) (lf 116557896908816) (lf 22541129293829) (lf 22541129293829)) (node (lf 62125695639569) (lf 136353804124246) (lf 62125695639569) (lf 62125695639569)) (node (lf 1843297) (lf 1098959680723877908) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 44533509398537) (lf 13825064984) (lf 44533509398537) (lf 44533509398537)) (node (lf 11584834533905444192282) (lf 860278798225293332) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16712081577) (lf 8707854085975643488294) (lf 16712081577) (lf 16712081577)) (lf 3490127)) (node (node (lf 14698111123) (lf 8855220874082240544808) (lf 14698111123) (lf 14698111123)) (node (lf 113813078204559) (lf 122610311200816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 8707854102468317904964) (lf 16846315699) (lf 16846315699)) (lf 116561319460888)) (node (node (lf 127005338443943) (lf 1080963973643763766) (lf 127005338443943) (lf 127005338443943)) (node (lf 1098999269653364932) (lf 6789149491433807593480) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 974943) (lf 963886881576763476)))) (node (node (node (node (lf 1335431) (lf 963849490866044944) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 15033172026) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8120967253) (lf 8117396129536604045320) (lf 8120967253) (lf 8120967253)) (lf 8658034753)) (node (node (lf 5033271307) (lf 113254932381720) (lf 5033271307) (lf 5033271307)) (node (lf 1515669) (lf 9150593983432754987092) (lf 1515669) (lf 1515669)) (node (lf 1925351) (lf 93461709930532) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 10134659219) (lf 1008926169741606936) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 105015306240036) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868458) (lf 891813885987192880) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3490145)) (node (node (lf 1319055) (lf 8265069178910537269288) (lf 1319055) (lf 1319055)) (node (lf 120410953392339) (lf 1098986069003329604) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447) (lf 1080956280485314600))) (node (node (node (lf 4630683653) (lf 7822176171160722800656) (lf 4630683653) (lf 4630683653)) (node (lf 1400973) (lf 1008922871206674496) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029609626) (lf 76971183046668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293449)) (node (node (lf 1206980094170578948) (lf 95661806960664) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135802102669479) (lf 860278797419986952) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 990893079265738788) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 10182981044251920580612) (lf 475164) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14430101703) (lf 134148203995172) (lf 14430101703) (lf 14430101703)) (node (lf 16175194287) (lf 1062958370958917680) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 2214797329) (lf 1116988373153087534) (lf 2214797329) (lf 2214797329)) (node (lf 5704933445) (lf 1062970471157170268) (lf 5704933445) (lf 5704933445)) (lf 8121131065) (lf 131952334995514))) (node (node (node (lf 10134560903) (lf 9150404794865009737744) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 131955220676686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034196186) (lf 1098959680723779604) (lf 15034196186) (lf 15034196186)) (lf 3375385)) (node (node (lf 11745222791) (lf 4295442456) (lf 11745222791) (lf 11745222791)) (node (lf 35737953443865) (lf 76972189581324) (lf 35737953443865) (lf 35737953443865)) (node (lf 16712081639) (lf 891803990382477350) (lf 16712081639) (lf 16712081639)) (lf 3293509)) (node (node (lf 1677910037) (lf 1008919572671741980) (lf 1677910037) (lf 1677910037)) (node (lf 12175328519691862294538) (lf 1004423674591936554) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 8707746009480191049784) (lf 140753663541484) (lf 140753663541484)) (lf 1335363)) (node (node (lf 1315106069458231330) (lf 9150548926545760272430) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132995510293) (lf 666607514862911496) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366109) (lf 14362894422))) (node (node (node (lf 9739988966106397196292) (lf 131951059927056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795094032) (lf 136354072559706) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709958095008) (lf 882786896194338836) (lf 123709958095008) (lf 123709958095008)) (lf 3260709)) (node (node (lf 82209907429036952849072136) (lf 15033171992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564735) (lf 860285395295158292) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 93463857463338) (lf 1925227) (lf 1925227)) (lf 3342673)) (node (node (lf 51129237069845) (lf 9150404808059149271080) (lf 51129237069845) (lf 51129237069845)) (node (lf 999912930287337614) (lf 134148203995184) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 1099008059235991632) (lf 68727597867093) (lf 68727597867093)) (lf 123158389325848)) (node (node (lf 6715398561535624495238) (lf 117659958689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098999269653250196) (lf 765686706665242632) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2105583) (lf 1008923975214694486))))) (node (node (node (node (node (lf 90119) (lf 1117015863829921888) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 9150512902146787754038) (lf 1384489) (lf 1384489)) (node (lf 1108007568553951430) (lf 828737101985349640) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023663)) (node (node (lf 92918464454791) (lf 9150539902853831098384) (lf 92918464454791) (lf 92918464454791)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 942181) (lf 990873288056635412) (lf 942181) (lf 942181)) (lf 3309863)) (node (node (lf 79724123619464) (lf 1008919572671741976) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564855) (lf 945860935041040404) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 828755795293700138) (lf 16846266603) (lf 16846266603)) (lf 3178841)) (node (node (lf 10478164982626875817996) (lf 1008898681950699560) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 53331750412305) (lf 990896933730746424) (lf 53331750412305) (lf 53331750412305)) (lf 13724936101522781798484) (lf 10939269148))) (node (node (node (lf 1335443) (lf 783705503086903312) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 1117024657037197370) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794139) (lf 9003001974662858768392) (lf 1794139) (lf 1794139)) (lf 17249018081)) (node (node (lf 10403029131) (lf 8321728536) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 9150666042126304673878) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 108856349163556) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 14161207443) (lf 1117024657037197336) (lf 14161207443) (lf 14161207443)) (node (lf 1459212463387459588) (lf 111063492804644) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131957302051044) (lf 1062950674377408560) (lf 131957302051044) (lf 131957302051044)) (lf 3342691)) (node (node (lf 1564827) (lf 8265105207707556298792) (lf 1564827) (lf 1564827)) (node (lf 133604958691475) (lf 1062958370959122502) (lf 133604958691475) (lf 133604958691475)) (lf 16712130791) (lf 1116988376039227438))) (node (node (node (lf 10000375941) (lf 783705503892357136) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1080981565829988416) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 9002839847275296391180) (lf 53332555816989) (lf 53332555816989)) (lf 3293453)) (node (node (lf 1140973579) (lf 1080959575597105176) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 882810539452432392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676933) (lf 1098986069003108388) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 116558232961156) (lf 136347495432220) (lf 116558232961156) (lf 116558232961156)) (node (lf 127008023109831) (lf 882810541465698342) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 1098989367538040880) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 6510092321) (lf 119858445107246) (lf 6510092321) (lf 6510092321)) (node (lf 51132995624981) (lf 5460866824533992112136) (lf 51132995624981) (lf 51132995624981)) (lf 16712114361) (lf 1597504))) (node (node (node (lf 11208417415) (lf 9664200720) (lf 11208417415) (lf 11208417415)) (node (lf 26941189333009) (lf 123159530176596) (lf 26941189333009) (lf 26941189333009)) (node (lf 778331) (lf 801722100888240148) (lf 778331) (lf 778331)) (lf 3440925)) (node (node (lf 9346855575561) (lf 113254932676632) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 882782499154460684) (lf 12416639145) (lf 12416639145)) (node (lf 16712081637) (lf 1098969576328527910) (lf 16712081637) (lf 16712081637)) (lf 3260743)) (node (node (lf 3825475609) (lf 1117024657037197340) (lf 3825475609) (lf 3825475609)) (node (lf 1053955576127045770) (lf 107758515421232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 9002956965054864048184) (lf 16577896691) (lf 16577896691)) (lf 100066497314840)) (node (node (lf 56628003282983) (lf 100059853570102) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510330785941) (lf 747672307484622856) (lf 121510330785941) (lf 121510330785941)) (lf 14020102025498824900700) (lf 16107462768)))) (node (node (node (node (lf 1106053) (lf 756683904919994384) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 1116992771468492854) (lf 31339370061863) (lf 31339370061863)) (node (lf 9076798001593970114710) (lf 74772159791112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445859000902036996286)) (node (node (lf 9731907717) (lf 8855446040869469945872) (lf 9731907717) (lf 9731907717)) (node (lf 1089971177395601554) (lf 9150548944137946316878) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942187) (lf 9003001981259928535060) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 1204243) (lf 963886874261880856) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 1062954525352886292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 828760191729549360) (lf 16040943787) (lf 16040943787)) (lf 3490139)) (node (node (lf 270351) (lf 116559507521576) (lf 270351) (lf 270351)) (node (lf 1513262256791076880) (lf 945863686705791044) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16443662549) (lf 783718705078321192))) (node (node (node (lf 1409359877) (lf 1008885487810871312) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 14630469696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439179) (lf 76969035464716) (lf 121510733439179) (lf 121510733439179)) (lf 3187075)) (node (node (lf 11476885643) (lf 11274616856) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 12818571300) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 120952453464100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326259)) (node (node (lf 7748434236364146507923) (lf 95661806960668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15369674949) (lf 115461539381284) (lf 15369674949) (lf 15369674949)) (node (lf 7584210991) (lf 107757508788272) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 1826959) (lf 95661807058990) (lf 1826959) (lf 1826959)) (node (lf 133605361344659) (lf 1062960569982378058) (lf 133605361344659) (lf 133605361344659)) (lf 16577880247) (lf 13087719478))) (node (node (node (lf 1105927) (lf 7895990169053459496976) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 1117024657037197376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53332555767837) (lf 990868890010124300) (lf 53332555767837) (lf 53332555767837)) (lf 3457297)) (node (node (lf 5301985295) (lf 12214255640) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 990866691188293640) (lf 1515577) (lf 1515577)) (node (lf 2023655) (lf 134148203872292) (lf 2023655) (lf 2023655)) (lf 3506497)) (node (node (lf 12282159251) (lf 14362001436) (lf 12282159251) (lf 12282159251)) (node (lf 1630345) (lf 945860936248999974) (lf 1630345) (lf 1630345)) (node (lf 62129856716849) (lf 134148203872304) (lf 62129856716849) (lf 62129856716849)) (lf 3359103)) (node (node (lf 319523) (lf 11677958190) (lf 319523) (lf 319523)) (node (lf 6241820741) (lf 6789032397843495747592) (lf 6241820741) (lf 6241820741)) (lf 8389615707) (lf 131952334995520))) (node (node (node (lf 1122313) (lf 1080943082922835984) (lf 1122313) (lf 1122313)) (node (lf 62125695688721) (lf 119861129461846) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 945837291111579668) (lf 1827035) (lf 1827035)) (lf 3440927)) (node (node (lf 26939175837705) (lf 131948912050200) (lf 26939175837705) (lf 26939175837705)) (node (lf 136351858475176) (lf 1098983321835044876) (lf 136351858475176) (lf 136351858475176)) (node (lf 16711983273) (lf 8707691956389057855526) (lf 16711983273) (lf 16711983273)) (lf 3244363)) (node (node (lf 6107144219) (lf 7822203205952626606120) (lf 6107144219) (lf 6107144219)) (node (lf 44535523139655) (lf 115461539381296) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 1098986069003206724) (lf 16577880275) (lf 16577880275)) (lf 1335320)) (node (node (lf 88859811084653856798556166) (lf 927841584031465526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134705007206597) (lf 74772159692808) (lf 134705007206597) (lf 134705007206597)) (lf 1007727) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 9663873040) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 136347495432250) (lf 26940786647049) (lf 26940786647049)) (node (lf 8120967255) (lf 1098953083654111240) (lf 8120967255) (lf 8120967255)) (lf 8658067553)) (node (node (lf 1138699) (lf 100059182235672) (lf 1138699) (lf 1138699)) (node (lf 1466517) (lf 9150548947436481200212) (lf 1466517) (lf 1466517)) (node (lf 1990885) (lf 882796790993436708) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 5570207763) (lf 1008923970718318616) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 105014769303588) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 945853783786012720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)) (node (node (lf 86441664369572614215221262) (lf 131952670539816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020456222141603906) (lf 1062957277017636932) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1117027414004498644) (lf 11274838056))) (node (node (node (lf 2483134469) (lf 756683906530738192) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 1015872) (lf 15771984011) (lf 15771984011)) (node (lf 120410684874907) (lf 801717702841729036) (lf 120410684874907) (lf 120410684874907)) (lf 3293443)) (node (node (lf 15944059559947) (lf 1080956277062172696) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 666607518017028104) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693605) (lf 891813885987192868) (lf 7315693605) (lf 7315693605)) (lf 3211577)) (node (node (lf 46731190542357) (lf 100059853537308) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027664488512300269574) (lf 129755190755364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 108857020432432) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 2214830097) (lf 963865983540789294) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 1004423677276291154) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9150697582724241866934) (lf 10939269178))) (node (node (node (lf 2617368583) (lf 819734301314039824) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 117661569302606) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890978005) (lf 81369229459476) (lf 123709890978005) (lf 123709890978005)) (lf 3277077)) (node (node (lf 13892722831) (lf 1080963973643681816) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 1098953083654496264) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040911015) (lf 801731996492890150) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 14429905047) (lf 16643981340) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519692063694914) (lf 1098983323579875366) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323012656) (lf 1099008059235991600) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506559)) (node (node (lf 1400995) (lf 954858786836348974) (lf 1400995) (lf 1400995)) (node (lf 5704818709) (lf 8707493781512778776584) (lf 5704818709) (lf 5704818709)) (lf 16846250203) (lf 14228414548))) (node (node (node (lf 22541666164741) (lf 117657408552976) (lf 22541666164741) (lf 22541666164741)) (node (lf 62126769446929) (lf 14362312790) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510321745) (lf 7231952420594004721684) (lf 6510321745) (lf 6510321745)) (lf 3178789)) (node (node (lf 82208726765350394861289480) (lf 14227767320) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11585104751532957909034) (lf 860280997248581652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1974441) (lf 828755793683021866) (lf 1974441) (lf 1974441)) (lf 3178833)) (node (node (lf 14698111115) (lf 9150368779262130241576) (lf 14698111115) (lf 14698111115)) (node (lf 131405532717199) (lf 129755190755376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 9003002007648207601732) (lf 16309182643) (lf 16309182643)) (lf 117658683621400)) (node (node (lf 100616656707719) (lf 1116992771199598646) (lf 100616656707719) (lf 100616656707719)) (node (lf 990909030104334484) (lf 7231871349203642138632) (lf 990909030104334484) (lf 990909030104334484)) (lf 115457138689183988937637950) (lf 1008922875703066708)))) (node (node (node (node (lf 1597575) (lf 1008885487810838544) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 16107044922) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6510256153) (lf 9002893888271801679880) (lf 6510256153) (lf 6510256153)) (lf 8657969249)) (node (node (lf 2885804043) (lf 119852807454744) (lf 2885804043) (lf 2885804043)) (node (lf 2007225) (lf 9150666041026793046100) (lf 2007225) (lf 2007225)) (node (lf 1990887) (lf 909820588183601188) (lf 1990887) (lf 1990887)) (lf 3457327)) (node (node (lf 10403094675) (lf 119855089664024) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 105015708942372) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 909828284765110320) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3514795)) (node (node (lf 1564833) (lf 8855364989270316662824) (lf 1564833) (lf 1564833)) (node (lf 133605092925651) (lf 909835982755938374) (lf 133605092925651) (lf 133605092925651)) (lf 7986896951) (lf 95662008434734))) (node (node (node (lf 4630814725) (lf 7895963147455695224848) (lf 4630814725) (lf 4630814725)) (node (lf 1941675) (lf 1080980466318344256) (lf 1941675) (lf 1941675)) (node (lf 9224371956382669815962) (lf 990868890009862156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 9731940491) (lf 11677319192) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 74771018940424) (lf 100617327796375) (lf 100617327796375)) (node (lf 1941733) (lf 1062950674377408548) (lf 1941733) (lf 1941733)) (lf 3440955)) (node (node (lf 10182981046450943836164) (lf 524316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15503843527) (lf 860280998456541222) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 1098987168514752560) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 4362346521) (lf 95665833639982) (lf 4362346521) (lf 4362346521)) (node (lf 7852433491) (lf 1062972122370768988) (lf 7852433491) (lf 7852433491)) (lf 13872528070710259515448) (lf 136350381572154))) (node (node (node (lf 11208302727) (lf 79169132642320) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 136353267253326) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832845012) (lf 747678905225494548) (lf 14832845012) (lf 14832845012)) (lf 3424537)) (node (node (lf 13892706439) (lf 475160) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 860278797688422412) (lf 66524816023593) (lf 66524816023593)) (node (lf 1974503) (lf 91264834207782) (lf 1974503) (lf 1974503)) (lf 3342661)) (node (node (lf 3825410071) (lf 1080977167783411740) (lf 3825410071) (lf 3825410071)) (node (lf 129207314800843) (lf 1062942977796333610) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 9002893914660080746552) (lf 1990771) (lf 1990771)) (lf 10939924496)) (node (node (lf 10773348921001831055364) (lf 8855446057362144362542) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045589) (lf 7231790284410349322248) (lf 64327672045589) (lf 64327672045589)) (lf 14020102025499227619436) (lf 14631067738))) (node (node (node (lf 9740061023700435124228) (lf 136349106503696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 14630748250) (lf 1466419) (lf 1466419)) (node (lf 1153045214564941984) (lf 7748515297854340235284) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309861)) (node (node (lf 79724190736521) (lf 16107044888) (lf 79724190736521) (lf 79724190736521)) (node (lf 532543) (lf 860288693830090772) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 990885382684278826) (lf 7315742795) (lf 7315742795)) (lf 3162451)) (node (node (lf 51129505521685) (lf 11274764328) (lf 51129505521685) (lf 51129505521685)) (node (lf 1071978770998050958) (lf 882810542271004722) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329300565) (lf 9003002015344788996178) (lf 68727329300565) (lf 68727329300565)) (lf 131952334995480)) (node (node (lf 8486322024707362447522) (lf 123157516910646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1761367) (lf 6789167505832317108232) (lf 1761367) (lf 1761367)) (lf 2105535) (lf 1080981569252753494))))) (node (node (node (node (node (lf 155655) (lf 1117015865977405536) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 8855392018564662329398) (lf 26940786663461) (lf 26940786663461)) (node (lf 999917328870719638) (lf 882780298319101960) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023615)) (node (node (lf 9731907719) (lf 8265105194513416765456) (lf 9731907719) (lf 9731907719)) (node (lf 16308953267) (lf 16107143280) (lf 16308953267) (lf 16308953267)) (node (lf 827459) (lf 1098959680724140052) (lf 827459) (lf 827459)) (lf 3375401)) (node (node (lf 87970662170764) (lf 1080977167783411736) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564847) (lf 945837291984273428) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 9002839863767970807850) (lf 15906726091) (lf 15906726091)) (lf 3359067)) (node (node (lf 10478164980977407000588) (lf 1080956277062369320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62127843434513) (lf 891820491177246788) (lf 62127843434513) (lf 62127843434513)) (lf 13724936103172250566740) (lf 1335324))) (node (node (node (lf 1597587) (lf 79169132396560) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 13825065024) (lf 1400875) (lf 1400875)) (node (lf 67626206978123) (lf 666609713080860684) (lf 67626206978123) (lf 67626206978123)) (lf 17248952545)) (node (node (lf 11476770955) (lf 783718697226534936) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 9150593986731289870426) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925283) (lf 111055640854564) (lf 1925283) (lf 1925283)) (lf 3195187)) (node (node (lf 12013756563) (lf 131949717749784) (lf 12013756563) (lf 12013756563)) (node (lf 1459221259480481796) (lf 111057050353700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 1098979471933243440) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 1237135) (lf 9150548923247225389096) (lf 1237135) (lf 1237135)) (node (lf 133605361377491) (lf 1098987168514957382) (lf 133605361377491) (lf 133605361377491)) (lf 16712130775) (lf 100066497347638))) (node (node (node (lf 13221601413) (lf 783705504295010320) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 1117010363385823296) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398294557) (lf 7453367388276404027404) (lf 51133398294557) (lf 51133398294557)) (lf 3326221)) (node (node (lf 1140973575) (lf 1116988373152940056) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 882780300131205128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547845) (lf 115454224498724) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 1237015) (lf 8322023452) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 891817740720455718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 115454224498736) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 15100813457) (lf 123156980039726) (lf 15100813457) (lf 15100813457)) (node (lf 64327135158341) (lf 630578717038575624) (lf 64327135158341) (lf 64327135158341)) (lf 17249018041) (lf 117658683621440))) (node (node (node (lf 13355901063) (lf 954842291477413904) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (node (lf 778327) (lf 828743699055116308) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 26939175854093) (lf 116553870213144) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622839) (lf 945860934504169484) (lf 16711622839) (lf 16711622839)) (node (lf 1974501) (lf 7231952430489609371686) (lf 1974501) (lf 1974501)) (lf 3293511)) (node (node (lf 3825410057) (lf 6715398561528040243240) (lf 3825410057) (lf 3825410057)) (node (lf 1053962173196812426) (lf 5369225264) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 945863679390908484) (lf 16846332147) (lf 16846332147)) (lf 10939219992)) (node (node (lf 56628540137479) (lf 12214288438) (lf 56628540137479) (lf 56628540137479)) (node (lf 134704470319301) (lf 74770012209160) (lf 134704470319301) (lf 134704470319301)) (lf 1056891) (lf 16107724912)))) (node (node (node (node (lf 1138821) (lf 783705503086870544) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 524346) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510272597) (lf 945830694041813000) (lf 6510272597) (lf 6510272597)) (lf 2105473)) (node (node (lf 11342520453) (lf 9150593946049359642640) (lf 11342520453) (lf 11342520453)) (node (lf 1515699) (lf 963883578277150798) (lf 1515699) (lf 1515699)) (node (lf 106994141370981130044981282) (lf 9003074038853966594068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195179)) (node (node (lf 1543675923) (lf 1008922871206674456) (lf 1543675923) (lf 1543675923)) (node (lf 11806492703664705503264) (lf 1062930883168428052) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846250187) (lf 882803388063301680) (lf 16846250187) (lf 16846250187)) (lf 3539291)) (node (node (lf 778273) (lf 117659019165736) (lf 778273) (lf 778273)) (node (lf 1513271053890756624) (lf 945863680263340100) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 136905641205973) (lf 92369916002344))) (node (node (node (lf 2483101701) (lf 1080943082922541072) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 15033172032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139091) (lf 828739301008506892) (lf 138003542139091) (lf 138003542139091)) (lf 3195139)) (node (node (lf 13624500363) (lf 954855485616750616) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 107764958093380) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876069) (lf 129749620228132) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 1220629) (lf 11677319196) (lf 1220629) (lf 1220629)) (node (lf 14295801989) (lf 115455096930340) (lf 14295801989) (lf 14295801989)) (node (lf 7449960495) (lf 990899676335603760) (lf 7449960495) (lf 7449960495)) (lf 3457393)) (node (node (lf 8191210140627507527822) (lf 1080959575597203502) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056162730178) (lf 1098989372571549770) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577781975) (lf 963870386754863158))) (node (node (node (lf 1543577607) (lf 8264925050528321617936) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 131949717749824) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725987057693) (lf 747678904554389524) (lf 68725987057693) (lf 68725987057693)) (lf 3490065)) (node (node (lf 9731956875) (lf 927841584031383576) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 1004423672310235144) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892551) (lf 1098993765584617508) (lf 1892551) (lf 1892551)) (lf 3522881)) (node (node (lf 14429642899) (lf 14630469660) (lf 14429642899) (lf 14429642899)) (node (lf 1613961) (lf 990896932522786854) (lf 1613961) (lf 1613961)) (node (lf 62129722499121) (lf 1062964968028782640) (lf 62129722499121) (lf 62129722499121)) (lf 3383707)) (node (node (lf 352291) (lf 8265096203806836424750) (lf 352291) (lf 352291)) (node (lf 7852499029) (lf 7305541231908302716936) (lf 7852499029) (lf 7852499029)) (lf 8389615675) (lf 136350381572160))) (node (node (node (lf 13745036271623) (lf 1116971880478670864) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416572945) (lf 123159664394326) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827031) (lf 990873288056373268) (lf 1827031) (lf 1827031)) (lf 3473695)) (node (node (lf 44531361882121) (lf 136347495432216) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439015923739) (lf 105013292859412) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876137) (lf 891803991053746214) (lf 1876137) (lf 1876137)) (lf 3342667)) (node (node (lf 3959644179) (lf 7895990182247599030312) (lf 3959644179) (lf 3959644179)) (node (lf 100949364644900102929432590) (lf 120959097602096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 8117513256112264724548) (lf 16577880243) (lf 16577880243)) (lf 548888)) (node (node (lf 100617059377319) (lf 954863182198341686) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510330671253) (lf 990866690986508296) (lf 121510330671253) (lf 121510330671253)) (lf 1007711) (lf 1335420)))) (node (node (node (node (lf 1138823) (lf 927820693310210064) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 14227767354) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510272537) (lf 7231952413996934955016) (lf 6510272537) (lf 6510272537)) (lf 8658067521)) (node (node (lf 1812045835) (lf 4295196696) (lf 1812045835) (lf 1812045835)) (node (lf 2007219) (lf 8265123246295321624660) (lf 2007219) (lf 2007219)) (node (lf 1876163) (lf 91264834125860) (lf 1876163) (lf 1876163)) (lf 3326251)) (node (node (lf 3422740499) (lf 1080981565829988376) (lf 3422740499) (lf 3422740499)) (node (lf 614467) (lf 12818186276) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 990889780730806320) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 1319067) (lf 136350717116456) (lf 1319067) (lf 1319067)) (node (lf 102158438002440724053245970) (lf 1062957271447494724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023543) (lf 963862690173468712))) (node (node (node (lf 4630618117) (lf 92368640737296) (lf 4630618117) (lf 4630618117)) (node (lf 129204361715851) (lf 1117005965339246656) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191345281055680184474) (lf 828739301008605196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326211)) (node (node (lf 15944059559941) (lf 1116985074618007576) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669491) (lf 105012487553032) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 909828284765110308) (lf 7852564549) (lf 7852564549)) (lf 3277113)) (node (node (lf 10182728842672787832836) (lf 12214255644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027736546106338197510) (lf 129749620613156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 945864778902454320) (lf 16175194343) (lf 16175194343)) (lf 3309941)) (node (node (lf 4362346525) (lf 1008901980485582894) (lf 4362346525) (lf 4362346525)) (node (lf 1744981) (lf 1062964968028889170) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 1335354))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 119860592590926) (lf 131403384971431) (lf 131403384971431)) (node (lf 123160135155924) (lf 945837291111481364) (lf 123160135155924) (lf 123160135155924)) (lf 3293461)) (node (node (lf 11745222795) (lf 1116992771199516696) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 860268902083624972) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781927) (lf 828753594659766310) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 963870385950048390) (lf 1015836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175256455500754599946) (lf 882810541734133802) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 882806687403638840) (lf 16175194349) (lf 16175194349)) (lf 3539327)) (node (node (lf 1466531) (lf 8265105211006091182126) (lf 1466531) (lf 1466531)) (node (lf 7852433429) (lf 9002641686692668473352) (lf 7852433429) (lf 7852433429)) (lf 68727732084845) (lf 14228676692))) (node (node (node (lf 22541666230281) (lf 119856431841296) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215908654132681310224) (lf 123159932829786) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 106390194929471084095471648) (lf 828743700665794580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195173)) (node (node (lf 82209907356971112272592904) (lf 14362001432) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11585104751532957909018) (lf 105013292957716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2039977) (lf 882798990016774186) (lf 2039977) (lf 2039977)) (lf 3211601)) (node (node (lf 119857170497674) (lf 819747495453573160) (lf 119857170497674) (lf 119857170497674)) (node (lf 131405532684431) (lf 129749620613168) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 9003074065242245660740) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117660831105048)) (node (node (lf 100617059360903) (lf 100063880151094) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098999269653364884) (lf 747672310303211528) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105595) (lf 1008922877850550356)))) (node (node (node (node (lf 1204363) (lf 1080943082922508304) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 16643981370) (lf 12416524455) (lf 12416524455)) (node (lf 8120868889) (lf 8117477194329896861704) (lf 8120868889) (lf 8120868889)) (lf 8657969217)) (node (node (lf 2885902347) (lf 123151744991256) (lf 2885902347) (lf 2885902347)) (node (lf 16443187349) (lf 8855446079352376918102) (lf 16443187349) (lf 16443187349)) (node (lf 1892547) (lf 97859890708516) (lf 1892547) (lf 1892547)) (lf 3506479)) (node (node (lf 12013707411) (lf 1080987063388209176) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 107764957872164) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868452) (lf 101160438923312) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3539297)) (node (node (lf 1826977) (lf 7896161319033439420456) (lf 1826977) (lf 1826977)) (node (lf 118211795902611) (lf 945864779774967878) (lf 118211795902611) (lf 118211795902611)) (lf 7986798647) (lf 11677319203))) (node (node (node (lf 9463472261) (lf 8264898028930557345808) (lf 9463472261) (lf 9463472261)) (node (lf 15906201741) (lf 1117009263874179136) (lf 15906201741) (lf 15906201741)) (node (lf 1810525) (lf 1098955282677366796) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 9731940485) (lf 954858784151683096) (lf 9731940485) (lf 9731940485)) (node (lf 135801968418983) (lf 105012487651336) (lf 135801968418983) (lf 135801968418983)) (node (lf 2007269) (lf 1098979471933243428) (lf 2007269) (lf 2007269)) (lf 3506491)) (node (node (lf 10182981046451145187332) (lf 116553870213148) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 13893165191) (lf 105014500917286) (lf 13893165191) (lf 13893165191)) (node (lf 16040943791) (lf 111056043720752) (lf 16040943791) (lf 16040943791)) (lf 3539321)) (node (node (lf 6509830169) (lf 113261375242286) (lf 6509830169) (lf 6509830169)) (node (lf 5704933397) (lf 1098999268176199772) (lf 5704933397) (lf 5704933397)) (lf 16712130805) (lf 10939760698))) (node (node (node (lf 13355786375) (lf 9664151568) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 13825441870) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034196180) (lf 765693303735009300) (lf 15034196180) (lf 15034196180)) (lf 3490073)) (node (node (lf 13892968591) (lf 136347495383064) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 105012756086796) (lf 66524816023577) (lf 66524816023577)) (node (lf 2040039) (lf 945847186716229670) (lf 2040039) (lf 2040039)) (lf 3162439)) (node (node (lf 31337759285257) (lf 1117005965339246620) (lf 31337759285257) (lf 31337759285257)) (node (lf 120410416439435) (lf 105015306240048) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 945857082321141816) (lf 7852679251) (lf 7852679251)) (lf 13087408144)) (node (node (lf 1315106069256880132) (lf 9150593962542034059310) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135043605) (lf 666607517010395144) (lf 64327135043605) (lf 64327135043605)) (lf 14020102025499227619420) (lf 14631329882))) (node (node (node (lf 9740061028098481635332) (lf 9664692240) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439284424723) (lf 131956428636256) (lf 32439284424723) (lf 32439284424723)) (node (lf 140752589668512) (lf 8117450179329202356244) (lf 140752589668512) (lf 140752589668512)) (lf 3326245)) (node (node (lf 88520417976457) (lf 16643981336) (lf 88520417976457) (lf 88520417976457)) (node (lf 516155) (lf 882810540257738772) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 1062942977795948586) (lf 7315742763) (lf 7315742763)) (lf 3277139)) (node (node (lf 51129237020685) (lf 11274813480) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998018190) (lf 990896933328093234) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681444) (lf 9003074078436385194076) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 136350381572120)) (node (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839151175) (lf 7453250292487068925960) (lf 5839151175) (lf 5839151175)) (lf 2056439) (lf 1117010366271782998))))))
set_option maxRecDepth 524288 in
private def p22351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17d23a6c7510be91c963aa85f48e471d4c2fa47218e9a17d2247c721091d19ce392848e8ce31c8c24741958ce20652337c66f032919b633981948cd719b40ca46378cd60652005c637001518d631a800a8c5f18bc005462b8c56002a0efc1cb0962077a730c04907de0cc2179c2ff05e50bde17f82f685f30bfc17c442988ca10a21b7c46906dd0d5e18b835686b70c5c1ad4355862e0d521ccc3190731309e1ea8c269c9f0c6c727447f88d611fa716c1d31c59360e18d8d829c73075471c4e35864238d26eac6211ba937c618f8df09bf715d46fd4ddd863e37726d9c3131b6536f625a8dbc9bcb0c7c6f24dd1862a37426edc46d1bb5368e1838da284b70c1c12d4261860e09821c0c4710701397e18f8d8286630c6c1984369863e0da21b1c31f06c50d8618f836086f711c41bd437988e20de21bfc47106fd0b1618282c485930c1416442cb860a0b2a100c1d3040107f60e981fc8407074c10143b586420ed20fdc1d303f51036237840c881711bc205440988de1022161c30505850b1e18282c6851b075c146423983aa08e21a3c31d068d0d9618f836486cf0c7c1b343b386420eca202c46f0809101e2378406887b11b421e443988da10e221bc46d086d10ee236843a88f711ac23d447988d611e223ec46b08f9393618e8e4c875f0c841d74dad88de36b26dbc3051b6d147e0e9851e9cbb012464e473d821201840ff465d8e7a197272dc4d104011a2639e86888d631cf43584e5980ee301272bc5831cab0ca436d87369ca7044c4bd46878d321a1a728c6570e6d393e26283309c9b01a426c83469c97036c06b802886530c4c1944e49877a0f5c1e98c7c9c8f0c1c0698da29c8b06dc721c16b030525de1e58d6e922b060c334c6d10cd1232e20f841b0822245229bc5370a6a12b239dc73d0e750b5e16b88cb11560b4c45448cb85be0b644bb42d785c20b5c16e88ca9c83134427c4e3f80ba01040494e1399020efc6b84d7d991a35d41e48d7c92f70c4c01d813b1c260ca246bc97b11ad38f623785af0682102a71dc955089a2a0271cc31f0a2612b271bc4ff0132123c11687250d2f1b0c34b497b9c6e0b6c168897a9c6f262416a89f491af235c45b82cf11dd38d609083b29c67005400e80929c6301040a28e2f8032024a716c05d04010ebe236846f075d38ae26b84d50c190a060e882809c5309b44dd43b1864204841d84e2786420ec231dc7130c75389669e8d4506da3532711c1d309a207f2710c0c904a5097e183825e9c3f096c2a1c5430a7e12b270ec1cf013208ba23fc62708fd2f365e68c0501de30da5e6c0f101e62f32630cc6702c230125fecbfd02c2318270dc6130bbd386601b832b89660caa36dc7130db5385e08a8039079636bc70acdab0275195e38986569c271b7432cc6c30cb1363626c8d8c9c231cc439785549c1f14b4181826d01920942706c6170619382e18984b3064d382637586749c0f15841eb811302760a0408586529c0b071c6f44e038b82171c3064e0182c20f5c09d4dff814208b2352c23104660d9a085c7410d490416085819b020935de0b08c68908f099c13888469987330c25c84b51aed330e66184b11989325610a820f192937f6651820b19b135ee6fe8d6b096e35ea6fec4b1096635b26fdc12b07690ac618082b09bf318e436a4df7881e105c47a4dd585fa37526fac031064d37ce18e806301be0d1a6f8c0a906c537be1c4838310e11a663a78698820706740d581029bdb31441058c5c9bd71c5c331c7490cc537a606981089bcf32a466e820b181907fe0e981fe9bcb02a41b24d8d83a636326f1c50f06ca0d8401085d30959378625f85c509f1377e0c880f886fb11c406f837c9bbb02a41b34ddb8ba60e8421c4dd988c607146ea84771baf1b3438dc71d0e3537560e283109ba70b6c16a89ea9ba3132402b83389b9f082c6e6cd891b9701f46e4c6770c731d0c31c4dc78a76156a6e2c51b1b871cac33c4dc1805603bc05c4dbf8bb60f742c24dbd839600d40ef4dbb89fa14626dcc1cb03bd36d636b872b8e721caa346cdb50d1918ce31987350b0936de2d98155058d1ba63748db58e821b4a0eec037039e12ec0ee4db3896e00ec1ef832a9b6315642ab860c9b5f12e40ef4dad8b6605542044dab8cf6195639686548c7b1ba43a0863c9b5316fc2e1860c9b4f14e42ad4da58336066412f86050591368e29d825e9b4311ac23f4d9d863e367228fc4d1043e0ae403282008a37147c241851a9b3f13f428e4d9d8a2602bc1b2411d823a046c0d7437d8a8a0df212ec30704b9366e238854507013666238837c8dcf1c4c3734d95869234d236fc7410dd118b631686de993b0c6c6ca46ff89fe13f464e46eb8e821a32318c6310dd51b8627f8d988d4f18cc37f46318c621b82341c6830e861a9a6ccc7270a39365e30985549b2b131c1f8833084b30c1c12c468f8d061d0c34746818e821a02348c7390d211936398864c9b27053c0a980289b2305440a680289b1f032413480fa9b1b01a4100430f85fa0c3a042c085011600a248cc41d0836103c48c4d8b91fe2a0420b8a729b13072c0ee484584d609d44224d8780c201940d74d8584d609d44294d83808e0cc2613c3bb079a3222192c31307aa0c925e2cd83178a00ac0178c26978b360c5ec80351789360e016803300722f1a6c0c1c50619) (q (ReplayFast.packedGroup 6 0x10641cb4f53860a04ae095857505193d3e28385249e9713046c14b3f860a15742af828d02562d3259ecb1315e60a845aa84b905363d2c5a98b1316862cfc10981db0cf21cac59e8f529e973d3c14a8b4105422d542b08b1309720a6c6dc867b0e5a3d542c183b704823d2c020814502420ef45a64f4b967e2d0c1128f4a9eab0a845aa829b0b762d0a7a7cb13005e00f45a4cf4f15752cf627f8b4916793d4e28c854f16953d460ec864101713d3e1a78b4493e7293416c89f29e9b0b4c1688e51827639442c14f4b95ba06ac0ce8abb020203b410c88348177026405d4b49860e13ec27e8239015e2d2270ec4ff1c39190632086789e93020c0778b4a9e8f00e409d8dab1b113d162b18119072d3d0e2fe86070b913d066dc85831e7f1cb433d4f3d8ac2160a79dc215167d3ce62b48e348e430bfc2e787209e6f1b3c2fa4f35807a3cce1918ea11b113cc60ea81d304b50eae1d5840c9d6f15cc75b4f2f8b9e1782796c289025a15a41514ed58052392c76a4f2b807207620f9c25d04be08cc0f984ac9e5317e42054f279b42066c6cc4f25805e085c25c8f2380fe3c866e48d889e3f18942e44e6d9cda0c4278ec16b0b9e0bda78dc615088611da78cc44f03093c5e35886bc9e2b12ec1944ed982d63b647564f139b2200a414282c69e23364c2054f0f8b360b642de4f0d85b205242cd82b29e17106420f8a909e130bfc2e7852b0e413c1e0aa840c9e0b110c4524f038842362a094c129024a06ba780c3a308b53bfe1cd84049dfb240422788989df705040144ef9933225f4756892a9def05240a589fa9deb2a0447d841f14c93bce1c18a5c9de3151406f837e9ddf0be4775830e9ddb0be4775c6bb0d8d3ba60488108885717442154ee78382383c30f86990d8a0c4276cced90309377e0da864f0cce377a326c0db03ee097a07cc64d01f119961cd840881d705ac17f81b501d6060407380ed0cd619740b440eb8cca198432e863701d605a276ec5451db93b9676c81829dc7053416147198de21c62770c1550815385e30a8e169dbf149c7394edd81be097a76dc5f70bf610ec0d18d989da317e42fd8ed09db3199c35f474b82d6173c3a581849daf19a42ef4ed584620972769c1a308753b3e0f7825b04b218147674ed183de097c767c1a705913b361cd8dac9caf037c72b4ecb8172191c36e4ec9808e393a02cc04100b200a2763c05901253b160d181089d87071c23f4e67838a399a760c30f030a3afe33386cc9d7b3a841944ebb83363682326c64d0cdd3ae62d5860c9d6f15bc3064eb58a660942759c51104713ac630b830e9d5f113c30a84769d5b05ac2e782f89d57185c754c30f1d4f1784752c7350d8d3a8e0f782c9034e368a739c0c3032239ca750c67f0db9022e04580bf02093a7e6c882c89d3b02440824e9b83c20aca74cc24102093a5e29184ac9d2b02fc05e80289d2710f421d839b08bd3a461c482751ccd14a6085848f0502167c29487209d1f01140604e8d81a20422745c52d04d639c439985528e971784334c6690e953a2606a8108885705c42154e87867a12b2742c05d03fd385e70b84769bbf377c0c24e8389a207fa740c16d089239fe2e6842a9cfb12d46de8dc30a3939ee19d837a9cf304d40c14e7786760dfc73ac605081539ce17c822704b939c60db8e6f8c3e0c3a736c64f0d9939ae069825c9cd3034c72d4e678c420c3c6ebcdd708ed1cce36787329ccb071c23e4e63838e368272dc53b04b9395e2a2825c84a714cc1294e37980e0f4c60a465181f619442aa4e218d4e1b6270fc5cd0851385e2f087350e2d016602c805b035d384e31a86708e4b065439246518ca21cca706c53906fd381e00b80929c0312dc72b4dff8692102a6fec33b081537d606580fa9bc7328c25b8cb09bb314ec12d46c18d821c7a6e7c22705f136fe2ef84b10bc136be0e78e369b4b074c72d4d8f860e387a6c0c1d11c0d32560178dce91af39247094847992a37f23abc02d1c011d562588dbe8ea70bf46ec4751860638823a7c2d711ad1d2613988468e8f0bf470647438396385a195c31306551d061898df48e7314046ff46a5863e1a92398c19d1b491c7601c8dae8e270c7c6f141d983960762188c2fd0621094618182508457073c115422f839e08ba116c1cf04591c360e08d8e88ef118c23b4339862a0ce2159c301056507ae0e681ea83db07340f641e9839a07a2129c30304a50936181824c86b30c5c1ac42f585fe0bd2127c303049d076e0e581da8507074414146d185fa3602186c2fd06190c2e17e830a86130bf4184432786260c9a192c03b06490c8e1898322872f0c641cb4335862a0cd219bc315066d0e5618c839488571194215466d8da219b2367c6d10d9d1b0636886c08ca31b4432841958e3a0652333c71d0ccd1bce38e86f28d871c74386464f8e3a193a32fc71d0cbd002e361800a8cff1b0c33f46478d86191a356c6c30d5918d638986348c8b1c4c32247018e261c02397c7310e5d1bc639886f08d3b1cc434e47358e921d1a384c7490e111aee3a486ba8e431d3c39046378e9e18da383c74f0e0d1ae63a786b88d5f1d3c357472d8e5a1cd2388c72d0e211ade39686b68df31ce437c46ed8e721bb2350c7390d41190639c86408def1d0c37b46b58e861ad2247c741091d18ae3a0862a8dfb1d0437e45f58eae) (ReplayFast.packedGroup 6 0x121e1cb8f53060a2c7c59c856b051a0a640868b2d15de0f2401d84b3090a121c35b81cd05262b6459a8b1d1f2a2c545a986530dfa0e642128af3164a0284315805100ae2adc1a68b22872f3d4c35b8397097612e45c68b9905260a645c08aff041200e45608f2b0cfa195c559c3bf16a50e5e7a986b7052a3d5c01e8ab316022b9c56b83c9072e2bb41498f9f15c10e5e7ab829515662c0456b8f5315ce00f41cb86b7040e2b7a580cb010d6e2c142db8f8b1f42081c5c1829316f13e861ea8f349f1700f47a9830507be3e2c6c4867b0e5a160c2ae8f3305193e2e01e86b7039a081c7d2871c960b3d4c58283b707920f7c5dc84bf0ad61652582cb0517063cd2799c011003e03025c1cfa10d6d2cfe1948db50a312cf618282ec960b0c14176803d040a3cca580cf53160a2c0457e829316220f1c57b803d0d6e081c7994ad3800a07a2559cf57052a2acc5698b019ea62c1435b8209007a362433e86db07760ca2569c6b7156608247ab803d1b1219f436d8b3d07aa2b0435b803d04122cfc6c44ac1821a3e2a559cf57052a3e9c071803d1ea62acc5808ac115a60f7c7994ad38526038c7a986b717723ea45694ac18d6e2e0c5608fa987923ea2580cab3007a3d4c5808b8307923cca580cf53052606a42fe819d0c0e088c20483f91b422c021cbc3971b112c061ea899f1342105c4574ab39ea606a43038b0515fa0a4c58883c71f562acc111840907f2267c1a68b009f573d4c582829316220f1c07186b71f5301447c14fa78d6e081c57b86b7040e3e9c5bc829316c13e9e35b8207007a3d4c6dc8fa5872e2db27abc2951eae2bfa7d1c20716c50e5e2af83cb022a19d433e867b0dfa195c3968397027610642c14f578d6e2d8c10380391ea62e346c4867b0e5a19d437e81151f460f2c2af8f570e853e8e14b8b989f43081c1048b609edb0c1c7b64f9f84123cca7cec3d307762ee27cdc67d0db60f541944f9996ae3e5e1238b629f2b0c1c2848f6c9f27076c558cdc30a3100ae558803100562b8a558cac5006e2ac2318c63106b102ee34a864501753e46136827511753e3e6e48f2a9c4f15a47134f8b822a3e2a7c6cd890cfa18ec7b8c1671ee13e2e1828f53051a15ac5dc4f898226045458d8f5316593e1e6fc83289f0b026404d8b571ed22e227c1c031065237e403e4f818dce19c2346c68d064d3dfe24d85249efb04643154f7b898616547bcc4a30a49047e182811f05193dde13a826d13653dd626185949ee71b642b0872d0b05394e1ef8e529ee3014c03f4f6f8ad204841f58e269edb029c11c4f6b813202e27acc03d1eb236227b4c3071ecf144c05782389ec70ff45378f0311ed3d261fe88f7084229ba589c50106b11ade35b8f4916253d8600683309ebf09d413689b09ebb23fc5a7cb4f14012c0658283ff16013d262fe819d1b420c141838e2309ee0ff26c5c865109209ac43d43fd87fa362c20a841911f52d3e16882d914652c4e35b8b1303520c143038307081628ac4fd8e2311ee06f416884f714e60c1430386b7162606a420589fb1456186c5a6cf0d0d5e1b1418643398672122c1cb488f872e1b9635386e4910f106421088869117222c4108417111d2d2e23480cd0329204640882d310252d1e0b0807e8c6b18d433e4b45851a0a8a589c305060e1364034820295e7141c6ee46b78d6e2bcc5898b450bfa06747a4847d169601245a781a90c0e3d7419883e9169a102423a8a6f07fe0d245a34f5d962613045a24d9f896a36e46e18d9e9693005c0604b139e922d3c35b8af316260f645a44b1396262aee01e84bb15753d265898f49168a3d6e25d803d1b723d6633e86db064d3d2635b8b4315e53cee33a867d0cf21b7c322872b06b202e41c385189d7b3afc0c14b5582ce01fa5a4c2a116a92d0e2608e6095773af46dc46b78d6e2aec5a44b41885a377255dc6b715763d6a56ec0a10a020d6a55dcf61162600e479d867d0c761adc1ea8b45128e2b7414e8b43069e2aec10b8f488d6f3d7458980391e7619d433e867b0216195c396813d02763d6435b8f6116a92cfe33e865716a51ade35b81b7167e16142c1861705be0c345a186c9051e1ac45a08f0d05013d6658980391eba3cec33e8657027612ec5a2834f1eb13cee58980391b7212ec5a2834f15762c4c79d8f2a96a7058c09d4b4987ae2d5259ec3df0651251e2638f5e8aff19ec396857e8d6f2cf47ae8b1300721adc24284bb09722d145aa8b4916a604f432986fd1ec62d3c2fe819d127e251c1f3847d169a250422183989ec70fb449f4b5396922c4c35b84b516a612e45aa84bb168a2cf47b18b4f07da28a27b1c17f04822b725a4cb49076e17f40ce8f63169e368422f4f6388a228d25a4cb3d1692225a7adc3d1169d1ade7ad8b5516262cf401c8db90cfa195c7ae86b71ec204ea35bcf5b16aa2c4c59e80391b7219ec35b867d0cae3d745a48f63026d3d962b48594969305841ea8b489ec70edc25f8b3d162604d414e8b43077e0f545a68b450ad216542db82e3042e0d3c55d4f61853a058c5a14f5f87da360a7adcb3f16262cf401c8db90cf61cb433e865707ae3d6a59fc561167e2d027adcb3d1eba0c147ad89ea9ebb04540898b4d1ea62d027adc583162600e409d8f5b05b22d0a7adcb1300720c142c1813b0b6e0bb41118f5982c22aea7abc5831eab))) (q (ReplayFast.packedGroup 6 0x19a6334818285eb173c17a4e858842265a39ece850e79061e09a81869f53108440a4f2182aa0b2a785c4731e15269e20b89a68d0b1a143ce4dd7832e10e2505c2df05a2282a368c14f07650ac60a482b08c5f18e431746218c42375c36840799e4201e2549c41715253e9e0aa82c895832b0433a479d89921e727d2c1991b411c260db87468c831c243634189806a3dac3208d88830f061c0c581889f470f7c55d4df39c9a37cc12c4fa195522494552c417154920e642088391f3f0e0c41f4f9b80ca08025f2c219041a2f927ccc6e715393e5e3738925153a10745544f9591de292c20e8a3e9f2701a40ff4b4d8c3606f45a646e78dce247c20d89108dcf108420f8a988d1f166c0a4872480b7017402d82ca83db1a3c0f646858d0a1b9c6e84f8b805a2faa7c4c1a702013db632285289eaf034c12c4f5580760f7c2b08e009e9b044c5a94f49896a3e4a1cbc035072d3b567988ed483e7150c0f94f0388e63c0a79fc037064d3c660dc8f189d17187c7454ee187a63b82754c4cb1d51246646589189e7700d46c44ee7807236225a5c30316953a4613a8ee68387070c7484f3989763cea72ac1511ca90eae2d583aa9d6306dc7584eaf83723aba70cc3131c311ce60e787388da3188436843eb87d63ce279dc03d064d3c560cb81a3020d3c2e4c5838513253c1e04c8f0589fe08b2770c4b706513b0621683669d6b16cc77042b18b360ac238cc0a7014609721b7c4770e320dba754c503097a12b2031c063035d39560fa82c89c9f0b9c17581fc8eef1adc1058207157d1dd63ba877709592a860db81c1037a202a402c5b71e911ffe3ff84171009246648c89211232104c5504e118a7a12b2704c6011b311d4e31087529bf7032c1c3852b06dd32560e38106971b0b4c168892097070db452d4b538ac20a025a8c3ff1e891c760e5871d1c121ce259fc4c71b052cb66d58b14956704545594b298796160a591cf3f1b112c5601c813a962301447914b0580a23252580c0b304852bb61b68aec95ff01247274afd96a239345d143af875e0eec5da4afb88da11c46f847238e761c8a57ac46b08da116a579c4211e152bb602b84c9066d2a362108a8c8ddb1bb41ac4ae787ce0eba569c6330db1144e2628e6086d311b423880af0a260da2192c6550db20c92491c38311f9247613a8ad28bbb3a942ee488b9116248c48d844f1239248e222844912452b860668eb495b30e0c52a4ad788de11c452a4ad38c3e14ac0e08387155f0c44556ce110d95275675285de875f15a41d74931864237ea468c50706c122e630b85cd1d51227627e84b3167d222e44e8f05113d221e443888a8ca7195c38086528f3b015c0f6448789a2121a3aac09b09fa3cea321c6550c851cfe47a842114c91ab60e5871c8ce7126c0ff46618a260d9a2ecc239048514a604d80b886b3026c27e8358890f0ad410043979c2a36f217dc5b31e0d0a0e1038d8884f310b471a41e9807a3c5204ec00b072e121c1db800b021a1adc5be8ae315fe07a415382ab055a2e0439f8241172a1ab401c810d16fa044c571823b16ae36e433e8657027a04ec0d986790d4219ec3968675021613fc55786b7039a0bec1838561050616143aa82ef05e21764339818516c602743ce8661040e14a413c473f89721ab614e8b9883d31adc7d1803902261adc39f81e8890f002c24386ac8d0712e42b08d89050207ae085867483d307a433a8d89090a1204140868303d507a6340810b03d11cfe11d8f988d5b2b8c11d8b57021a2df457f81130d6e073418388b90e7e1ab446889b3053a2e64120871d172a24c44ea8675036e176c085867291a308ec5ab8f970d6d1cfe11d8b5715fe1adc182830707ae1cfa45cc23b16ae2bfc35b8305060e158439fcb99053a2e045b182a702c6091c45c46ad95fe1adc1828b81054e1ab2243c00b072f04341cb84868d5b058c46846a79d621a5e31b86c4872f2aec1cb8abb0d2e0f5435383d316211a9e25d803d0d6e0a741208db915fa2c3457b8675054e082427f82470dd61a04569822c8d4706dc760469784760f5457a467385020a0c15382ef030a3afc3a3448b897600f46dc448795ae00f425d8f9b1b710e5e1ea8afa84931b3c39f411f85061ab4339409d8d6e0bec124824b0e49015630d83108017043458f811f163a2c6c1cb829b053a2bbc59c8561096e00ec1898ad9155a1adc120823b166a2c5458b84ff048e02743aa800b0dba0ca2005c1130d6e0bec32c86970d5a002c09e813b04560a040b581b30292015204ec03b1ca9015631b86610309002e0e6809d00aa002a1cbc29b053a0a2657783df1671047e08f8ad883d307ac2458280823f2c5c5948b1b0d6e0a9c30585fd060a090459a855b0a9e27fa086c397021a0a5c59c410d872e3d4c2438ad9163e07a408f8aef060a0a340868b2d078e157c144858300761a8c36c83288d4700ec32a86a70ca73d5409d428980760f1c72a41e983d2090459a42778c56194a0f4c1e91f1209da0f4c1e904ef0a5457741e989463db458a828909523d4c59681d70d6e0784183828f163a2c5c106824704ee07a401f8ab7044a057c45342779eda2c5427f8095045a2b8434a41e98d6e3db458a8247041a00ec1e3855f005201340608ae101c61a1435181e91e9a09da570c6db1b652b0634081ec890f0e5c24384b7163d) (q (ReplayFast.packedGroup 6 0x402621084150ee905de21881769de73bcc1e983d518e5400e10e8ffb8d121b221b0c50b06c126964d589a5083222ca724cca9157634b254cceb51ec5235e46b8e4907aa0eec6454a9395262a627fbc26313913fc602e8f509fcf1804302840d0e67068421c47298e66265228dc6f70e52146a490c2dd12413f96069810089ab107c47d41fd89aa07f2549ca931222245e2078916952710745494fd7916a22ac13588a6934f269c45b84151161269e21089a69f87104c4d24979915a25fc1688978872f044c1cb473393260e0c4c545539cde1ccc2a94b1381422c4a245cea109153eae02b8e129f43299c532838314a51ff64c7841711591e6610a8dca8f2f1df43fe841710051d8e3b18797082e1e627ccc8ad132e0b7c4bf4f95842e2fc27c8cabb180d1a4e39686929eef00bc03d8dc91b713db625c8d549ea313540ff4de39bc612e425d8d329acb3d441ef83c91ac93d466ae83cb1ab125ee003897a9de734cc1eb8c689cf301141f284569c77157c2c24e2984ce22ea5fbce291c762fdc5f64e3b8422085c64b4e2999d632e41058c189b1714f46ee8c2297ef08245fb48cf85a6233a66dc05300a2336a6c2c0991ea133be01c8bdc991312d46c44b8d8966330a579c05300a233ba494c50d0a8d227e44f8928955b0b7c47d4a958c3e2ab473849ed888a298a4a0c16b0d45228e16c89ec9117222c45148e79f2a3f944734929a0162502445c2df1115234e5c6892905be234a506cc89078e31fa49cc61f0621244e25d8f5891cf239c475490f85a60b7c46645538c3e154a473c41b11cd06063338180921b2a5420b89128aa3187c2a887331cdd232e57988cb121a243a44fd00b037a06dc44f45e18b9e05ac2f046698b9a05b422484288bc319a42f048a392720b444514a09812208924f4c25704491b0675786c11d592786332845a92532e3450448df91be0b444f446099de62a1211cc92905a22832056c3a108bd02ae30586090a1a08e405680ab035d26f64f08275137935ee62180ed183135ce7b6867c949f114473c4a4988322132522c03f018127467bb89d11479278e0de81b3104d27864de826913c5274613489d09107219c441826b1095277628185248e97153c3a5482584d620924ecc33b1d69034606884f5111b22346c5492d84da24b24deca4f04da26f2444c891101e216e210888890ab0e24518481190b6204416f82d910a9216e437882105a2216a1b7c61506dd22367af8869946209a44e4484d911a21a4426488993b22222446c88d04da09a452249d993ba09d47cc488d936a09d44ec48899af62232434c86904d622224eeca4904d22772448c8911ae6293413489e09ae7361471448919ae62242407ce3b1f22204c135880e9f3309b44db4e3b91da207c13488c49af7213c135886a9ae736144374cf38c0a3f0c70849db882e276a5a4c4211fcd2aa600980210181236e0068b48919318043028faa912b13f47a4488b912e0b4c44a480991b60b4c46440d1812203423e7c61f061902b6056900e8f4b20243e7826b0f491b9e30d830c81a3034430586010c1218146d880d10a06132c2a38ee9038e3f443028dfd13ad115e090814481a3041405e8fd1011617ec73184f501c618144eb8fbd1c7a102c204833b06863f5c7fd8547094e3a541d4839f08ae0cc42ca8ff1043e034222bcf990dce2aa420e900881a3115c068888b1c763f94210841f04d6273a552cfa1154a35cc48f4aa58842106454f49d799e62a944eb90031ae7105448b4aa599e62aa4552900899e733cc4eb9003082a23a413588c093af108420c89d699e72aa480484171fed134e269834699e309ac4e54c2381aa0dea068c0d10a9e35cc6798cd1184612ec58240d19af630846648b0519e101ae068806a9b9b014c505c02f1b99235646a82d311d927ce50589f29b9700bc6e581d89fe30c7430282251caa01a47f8500b838a404271dce3b201540460dc81bf112d395672a8f12a01f143411c4f8983323e22806c0d102a201aa804d00912493fee2488ffaa01728fc13589d2a01323bc13588c6a00f23f4802c26b1179400e48f88eb04d6230a788cfbd1e210a2e0eb84ad05163a527e8c1991fa1250647581b312813fb62b58feca00307541214ff793b609ac52349d79fee275a7ffc5470a1a090a7feca31145e0e0c5134ffb8926151a1d2c6010c0a12a42bb83a500513fc630586010c1217ec7f84ff98a160d92554caa9149609ac4ef4ff7953e09ac5214ff5814a028c0d74f0b9e1620da7f9c04907d20cc27f8ce2b0405243620a890c9d8b065c7624fef86420c6c1f94fed9f760fe27f2c4211fc93f3e0cc8fce9fd7051c1654ee981aa3ba27f4c199058d3f9e20c89d69fcb107c51d4fe388d21c827f0c0af06c93f7e20a89829fbb0a1c7e94fdb97ee085464b4fd983a608927ebc49d0946151a075c469029203aa7eac19908113f4e16382c502a207fa7e8c1a702113f3e0d381069f9b0e742044fcb83a6075c1624fc9899613e27e3c4511f8b3c740b58ee49f870cec7d74e118a8238427e0c0911c093efe17281ef050e0b127dec321063a10127ddc1d7064215d42564e75833239d27dcc287058d3ede2fd86050b160b9c2e44fb58ba205c42144fb383aa074c7ab4fb184fa15da7d7c39d08093eb6256839d1b591b4620586d108093eae21e81a10819) (ReplayFast.packedGroup 6 0x1bd402f8467074611547f7847908f63b6c0cb819b06ba376c1bf87d91d0d0e8e2338a60864716dc02c86f502de119c2fd847908aa12ba02cc46708c62b2456d8ac902de1bd4191805915962b5202cc32315921bd402f846708c601641d1831d06760cfc19e87fb1522114c1f983f906e610fc0978aa312c210d41af81431df510d623384630ff6063c6cc8a230c0a38447d88fc487470164564846308ce2b9202cc32315921bd402f846108ce118c1908aeb06a22bc43fd8a9107460e84708837906fe0d7c21a842d033606ac02c83fa95d72b24233846315b70cec537432395921bd402f846708c60c6c56d8aeb06460cec19f87fb15220e8c1d0832f005238441af80d91b310c8e18d846708c62bc43fd8a9107460e8419783e11c22158c1bf835f06452bc61d3839b0fea2ae2575c46708c62b241a48ae5919229ba56dc16f00be1bd456481dd06922b561bc837b0c0a069c6fe85d483bb0edc1988049079e077421683d7077a2c1a568c04906612b360b9802895970f4c1e783bd172210b45c74ac988c611a452c4ab99c220de41bf835d034e405c2564ab58342069c704843c86e7068c1b9843c9193101c20281a70c0a0dfa3aac1390b4e3f52388cea706191bde23486f68df73afc18646f58dea1be6232846714d91bd623486d70dea0cec37bc46514ad1bd623484650dea36842fc85fb0dee102a37ac46908ca06640cd840b0c0a1bd237bc1a70deb0dfc52b46d788c6119453b46d586f20dec30281a708191756233846314dd158e1bc837b0c023b4a28dc7551b7912be5398a750af62982245c8c906f1114e2e985d509590f1e29c8d98872b33c4542438d81aa0dfa1c5c013004a05121abc4cd0b5612b21aaca5f0af6297219ac04701520302191c0dd005107761eb8b088243141c256405f898212f4090805f02de11a42318b9703ba0c8c37a8ad507150c8e24986df0dfa0d545c58b4116f62e3a0eec05f03ba2b9213cc5bb1e81077602f8b9708d2118c0ee838d0df619fc6de8b2083bb017c5cd412180be05bc25e8b971722176c5b2846908c6153c28d838a815f0cec1a8405f82de125402f84bd03ba1b4c36e81210dbe19fc0578ad115720d5401e86f915922b2c21684530d5a2ad2057c6d50dee1b4c36f8493095e11a42318031078e02bc1aa838d01de122c56d8b2f16822c9a0eec4af0e822b4455c803d1c15048636c871102422b4456683d903b904861e986d90e2212bc05781dd0dae03cc5b840af966e2cec0798b7680bf05bc0578495095e11a42338357009a017c1e983230da61b6431686df0dfa1c4419a8355072a07745cf8b9d174209e4090445387ca38d21abd013024201041ab427987ca09e21abc4ef01250486057846908c604845788db30daa1bdc1c5854f16310776232846308a5048605785630a9e3ce436e867f0d5a2be2057d013095e2cdc01e83c71e721b4c36e86df0cfe18b425e8bb7174a02bc3568b0e815f126424b846908ca01040908029012a0d5c5d680a9015e2bac5ae81dd040a024a5d2c46908ce013402f833517490f1e1e38f58a0270f4c07184af0dad3d661948e21072b1194233855f07292cde25e8b368daf11a4231838d0dae0c8a5bdc55f08ca119c5bd4b9b81e22d925bdc3bd07292b562a78b648df3119423383c70abe1be419544538bb6114a37cce210729188605180a91b310d56234846509fa0d520b7cf5915aa11a423186210dc61be40b7838c8c433d6456a8621173611a42338b7a9eb318841a78b9a96f70d245bd4ba78c4e11e25bdcba700a60cd259dc46908c63ce436b838c8c432dec59d84bb08d2118c79c85630daa1bdc1c682731eb1158e2348463202505be0798b7a813f1bac04f822f02de18aa140c56305010a0e25d82828387113c0e141c5838a188280dc3050b52183274bc5211d2d19860578660a03317ec1bf4d879b0e080a80bc5af08153d0625c8f409dcb05ac7728eac8adb15c42b6860ca02b16ac30685710819035e06b825ca0273ce436b838a871f0e3c36bc6f90dad40462b385650c19094e0668252a01f14cc0f187508b4b16942d184ac93a307044e84f2d8382032c30f852b070e1942777c5a71b570cec6fe81a706fd18f6294863d06b1274673680fa930f09d449c497392fa09c450e496986763bc21d6c52b01961942041c5a7081502061d6843c8003020c00080809083189423c469b8d3625cc4208269130d220e6a983cd1a6520d64e88882906703bc61f469b8d3609d413588328d3725a4136883485f33cc40148e4b00ba097a128c1c1061d04de6d58136831b12a42558f2d0051062e30085f70ab504fe30f852d027e09440c681911ddd04fe34d86990d761b1417c818b1cdd04e63128da0800704fc0018138a01712f424d85051c0613e2804c1cb0416014431ac63503b12e3628b8b8c93c706ec4f14fcd8b563f327dcc5ad1f713efe2d68fbe85630b641584faf8b563eba770c0311dc13e9e25a8f3a9f3318947314f938b663e9a750c4d91f250eae0a783aa823f074408f4653822a194a486c27104d625aa3ffc90d15090c9e6928d19186e328425983271d4236f216ecf9905ba1ffc51942dd85ba0b844714327864e3ce401b8c2e9b6b36d41914a9b87a62aea486ca7f084223f23ffc2db11fd1dfe4868a9a8ef31de43ff877e8ef340243bc84190ff5)))) (q (q (ReplayFast.packedGroup 6 0x265221ac4352001122625e84710a49120601a851a82df12040b78a73082623fa0b7c41102dd120647a8a61083229a2238c49b092613e2230c4a1093213e221ac4a709321492206ceb51d423e4a191c3070c4e14ec30642c38b520b1a0f6c285058500ae5b186b703da2b141078323013a0a6c01541ed88c200ac1118434805700ac5ca8b1f096a07b4191809d021a2df45ab84ff16c6103435b8b81054e076c33a82a10dd6042c5cc822d00122d4a21ac1ed064602740868b7d16c6103435b8305060e259c153829b17010c8e0f6802b160107b658f8b6304762b8c0f680ed158a1184191802b172a1adc7d386750d021e7421a41ed83da11865b186b7040e2c7a191cb630d6e0c14191826303c627aa191c3071ece2e240158b9504762b8c27e8b6303da09b458f84b515623e9a0f6c23b15c60c1c7b38b8900562e5458f8fa7006a35ca015cb630d6e08f45ab840d03da2b14028820f04822b8c0158323163d07b65b1823d081a2d5c35b824115c62c7c0f68035040e2e2439c86eb0cea07620f6cf69163e00d47c286b716c607b402b8435869a2e1a0f6cb570d6e103410381ec881b1adc1238b56875f0b3c0f18cd686d313fc28e41ad929629ac2278a6480fb01f4599419f8c8604ea05cc1cd1f5501f67ad8b9306922e8c20680b915f62eac5d9807d08e22e0c5d9819f09162ef20cfcf5b172602e45d98afb175611c4764834917460db456b83ff176a0fa4585816111e501f67ad8b93035a11bc0cf807d09722f041a78ae7069213d45678bb316e604245da8ba3042a03cc1ff883c80fb0da45d983af159e00bc21a8d890cfa18ec03e80f316e50ebe7ad848886d33d6c5c9834f09022b3a05ccae9006a2ecc2308b9309760ebc19486dd0c8e12bc05c8f6b01362d6c1b48baa88c3118420644af81e22dca245c54f16e512261a78b92875f0edc1e983af1781120e7658740890308545b9446195d200d45b9821501da12045d5809b017210d4230448188da11c41b48b5b031212d44688bbc88c318fc31c807c886b11bc238805100a62bf2206c34f159d0e8e25c8b231c750e6608a83cb0abe0e621bac4c51e9d0dce02380c0864702640f6c323090612040f6822c864736240ee867509121bac11641dd9582362207cc0c901f1064e2d38404831f163c2c484ac80bf15a41f3859480b3016402f86f680b3016425f837300be01642f784690326063c2f4846706ea159c2b483a312b2077422a8322874701642b2837312c20e8a0eeca8f151615e40ee890286eb119c2f4818f032611a42f7805900be0dcc1ba83a3073629521d1c5e9031e064c23485ef00b2017c2bc83a314be23cc0ee8a528747017c234894886eb0dd40cb8579074611542ca875515162a3c48181dd12b10e8e21c85f708f10dd623d813908aa16520bac17515990dce564805f80be0d142ea805f0c4e119c1b983a314e228ac53a80590af217bc0c785e908ce23dc16f83750bba1b9a1d1c37300be18942338a7286eb01642bc85f3031e17a42a7843486e70d1402f4371838e11ea191c439032e11ea02fc0590da2017c2b4832306761b5202fc059097e017a191c40d06ea12bc368405f8da210341b983a300be118423183230fea0e6c1b8437386420c7c18e848a864738441918ab908a612b41ae8d9903560dcc306440d86ea1b441d1805f00b2119423185ab152d0dd61d186d70da20dd419d856286eb1b441d1805f08c61fec0d18375081a17fc3eb84388ff71b441d1805f08c60cec1bf8fe70faf0e6c53246f988a612b41ae843a8deb3cac01c81131c291b462ea83a388f21b441d184550df10e8e368805f07451b466d08199033639da2d5c3e306e112be216837086ef06746d0416f883e23da02fc05f08ce12bc47b805f00b217bc0c9818f0bd2119c4a6857903b9017e02f819b034e05bc1bb8da108ca118c55384338b4e37f21bbc16f08ca118c1bb841f12350dde75d805e82df017c1bb840d08660dcc1bc835d0b5e016423184bf02dd10d61888249849216f2219c37700be103446483738bfe10041b9440d8356069c230860d06761034219837886ef017c0d3860506ee102a1aac499095616520eec4511dae293a02fc05900be07741aa856906e30cec46443558c0a0edc19d86d082430c7c261812080bf017c0eec33b06fd05be18f8569085a12b423c87e080bf016425f805902de15a43028fbd0a7a150402f84ac82df1814464840906e22ad202fc46300be06646d087e080bf18146fe405982de017c37a805903ba1fec6d0819b06aa16ac21a8e7a8b570d5402c87fb1b4206740cd81990dea11e422a81dd00be11843eb87d5064616ac3028e11074e10222d5c4530c1a36642d5835d09590d5602c86f50ff611e422a846914a601643fd8da10332398c0ee816f08d20d54041834d069213dc23488f310e2262c03b83d3158d1fee37a805903ba17e44b087fb08d2294c02c87fb0c4a05bc234835492c31154332819908f51fee0ee83458bf617e46d54323893a12841a28ab883bb0164233832303ba189453941dd88d2119c52a80590dea11e422a846714c201646d0819b0dea398c02f816f08ce12bc0ee8acb06fa366429c884d0326063c2338a2b129a23dc7588ebf149d07760ee834906f50c8e0b783230af612be2338a74886b0774565432388d2119c52a832300b2) (q (ReplayFast.packedGroup 6 0x5425643618e123a942f140d79b3a1b5c1b080d6893312ac24c84a709421de24c3c03910cf15847a047b183ae074c1738b0a823f044c2b0811e8f5f0b3c3b2c7650f5e105c3d8480783ae074c43347f1892a1fc23b0c1b70ec1008e29680228f9b12cc584478d8f9a1e3228dc2070a350a0e01e82828eef09d479645ab84ca403a191c7770b5507b6235832282e705340f6408182e602023fcc05916d51fde02c8b2a8fe7005412287a11c951a3e180868e874b12ac1d247f1893a3fb23f6c0351b091f9e6c5838c8fc706cc52747df85a22d323edce571be508462548c91194208445f347d18fc20e0c3e847cd8f42098c13387cc855f0abc0ca47cb805e40223b0c1bd0ec1092e2cd8149060611940b881950d1e1acc12582b28f1711fc22d42f184c606dc75542ad81661e2a155c2f105560ab439247c78f961da420b87c68fa7032c4e846a382da1a8a1fac1c107e91e863d087a39f66074c0ea8dd9155210d23c5c51720011e262e78eaa8ef70ac478b8f1c8bcf06ec03b81688bcb17941dd83bf18e9179663c83d51ab1178e2f285e70bc51dd65598f568ee715147fc475f8c122a023a4c4d1044238b2317c52b0c5d1d0e0548e8e8d6b18e463746a79a8e3534635874319510c2e30b89d5061502e626480b88d371d2434d46779352288c567462f8c3e2aba2a9cab7157113b625e85248953146c27644a58dbe2c4a24fc6b50ced0c8617e816d0d4d0c762d482c8863718bc03f42fb85be06f44c342f5844e09f417a402783c2094a00ec2df0e11005618d8321003a0c7400a80270ee5005618e801515f60bea18ec01d06420c6c00a831d080e06647de85f908fa1dec57d8807083e009c3fb4497984e31fc1df8d6e87eb14ac2a94015803a0c6c1908015004f0fcc15083f4802b1d7c3c584a5093e125c2548775003a009c18d801506421fcc0a28135184e31fc3c0c3b918f91d7e00e875f160e2104593475f964610643f645558e763c3a18fcca11226346217dc41d0f01008e30f826b0aa9007601187e30039008e00e8b2f164a1fb200ec7db0f120c747de831f0642101c0d085ff087a116c013801d004600540f582fb03660c747de8605063e0c8420381a7070206842ff843d060206642fc8afb0fda1f7c3e987f108ca05b430885cd08fe398c3f3875f0f46032c34747f78ff21fda3c0c41b0f011f8e013801d004600543f1841703d52c967cc8b24965f10645914b27964e1fdc3b9c7f90ee52c9e20784130ef5094675e8250964b0c6c18e835109ee38ca17dc31d06420bea591c027003a008c00a81ea9643082c1038c02830706dc0b68182963f16a478f4b19842e246a587ceeb1e392c2e2d482c496130db479f86e98dd20d6257ec02f096a2ac46c4474189661d023d1c52d0a561e8c57e87d28ca317fc2fb85c884e7186406583870a5609cc32847ad8576080217dc2fb0f592c1e18d83210b260fca57ec545063a0c7c06f838095f7169c7de47f98842105c57d87f90b4e1fca57dc4171f7a1fca57cc0df1b352bc66c68edc95d721e41378a2e95d311444a84acf959e26524f0c9e108bd2b9e2618acc95cb26e44d8826510c92b8e44e8b2495af2b5c41b479b9d26116a3c7c44f0372385a3c6c79b0f1a09ac3c74adb8a0614143064ad792fe09a44b54ad589223dfa567c549135209d441b4ab7956e09cc1388812907b203420c883c959b150c256850904b92b1e20d8ac692b3256443e4ab9957222d2565c5030a1239aa564c8b31356107c4d04ac7915e10844d14ac19dba3fe45604a2384e209bc43d49a990ca288c4bf499d933a0e144d44933905e09a4499484d909a224420c880e958b11ec23c819b0bf60972560cd9d04b52a7e20e8a9e9573207c13788ec956f2034455827511692ad620f883495673b746ce46a58d4a0df24d3c39f07f126964d389a4954f264c74288ac9547355c0788c40952f32041e78c7e93670f541e98c8e90d321a443d48678b520b2a425c84b04ca098c433484b936609bc4254a8f88be116c545c42d07f129ce780845e90db12dc729479d89461e72428c31d06823eb23a4c74910da2142511c273146126e613782631091259e5178415145521b6132826310d92146428826f137125860518d9892b321e420d8872924b20fc210880c9247264c21088ac8ca70efc329432580760c94559491b89763cd2486cea11b1a395c6db8e4c920f0e1448344d38a72134a468cd4d07a634b23fdc0d304bd1fd6383819108511f5e2d98f20817702ec70e47c586760e323cec2331b1d1d5602887548ee33674121475584222d52339c3670dae19ca37bc4e50b491b5e3308e5706c51b561008e2300c20972368c42d0765123e0bc80f483cf05ac0c241cd885a0faa085c10b039a1584089848f0c56079c5a9446f88de3ae22cfc4950a49154e13a83870aa5167635c844f0b9e05ac75687211e5e36fc78c859d0b3e36ba340c3fb1d820fe2323c55f022a3942321c4c7066118fe4f989248c730f441e78c728bd323ec2eac92311e516ae35b8ab7041e2c5a2c7c61702da112435145658b5a0a1c16545639ce205ac776451b8412082c60244ed9f2a335a240c4b509010a063e287c1005107ae3b8876d0051046608c81eb050113863028ff105910ebe13183ae895f138427684ac8917122c4bf89b104ce28c2245c90d1fee) (ReplayFast.packedGroup 6 0xa40d78127059510c61fd83f90862116a220c44114ee299422389509723186c4a04b8f917e405c2554b6b829e2daa5c6c997115a10644c74b8b995233741048d1e95db211c6034079805e01e2490c11d02520fe239fc73f14d10e3e1c78f3e8923124424e859487fb0ff46e84631868600a2280c50101420db43188aec81730c5405c48eb924223aa3e6cc2f196a32dc65987cd19792e2626685b4970f05cc5a74b83807631425c0c4b51ed92df66548f351a592d3e7ae89a3121e238a4d1c9a3169d2dee0b1816717b52dde1a68eb50e912dce28a84aa96e32d8c1124b6b873e101a5b2c215041e3262056c0ad08b5277e0438e8c9187230c5a489de939f12dc25d8b8d19a5108e21189cf1186107c4ef4b6389a222ba5aec8b10ada0fe25adc6251cc92d5e147829b02592d5630285fb0b912d4e30381a908152d3614e83fa86af14541ab4b47828200a259dc5ff0a2a16c259bc7f7115d2cce2d8860c95eb005c57a4b2f88d62992596c2c9051e0b2a595c2450f420c1c306825f0b62135c10043db87b60f0a593c3c307be35f257ac00d15e911be23785af095528ee47a8a39082e28ea4fbc9f714a1290e1c28a26881f103c20e841314852c4643e881510ca1f7c42b49f193e22c4452549a393460b644f5488787aa0f5c1e88d748b6316c42d684aa8eb7221c3ad4b258a1e1832588c2d911d52bf60ce81ab021127de4fb82d911e11eb626b87ac95eb006417c4adb9fbe2622569c21f1c812b3643e88730af621fa564c1a3034e04b251bc3e7080d28165968f2a820f06740d5810693e717e4302855a91ab048c0ab463f93e6235431f486b946e0b44502484f909e098c4354ac789723b9a44ac54f11292ae625684068f7f0c5418c8d36831f063c3df4ab79972347c1038cea955309a44b74a8d841a084c64b4a7d806a219a511c1e30c2e0b3c8018310933f0b3c0f1899e8a53114c21d419f8066067c294488f87fe04542af888f0e0918f61b6863c941b085448949ed897a3d3a4e9c47b08f2066479449a385a20b7c50049a19aae058c63d499f843a3fec6ea499b80ca01840d7481d87062072236c03108d90f0e4cd83c319160f6463e43c387820f0c640499b941a32324b8c58d156d0d8e1728a2280fb0d941b1850f0871018e03e80628ac701f42b1491980fa2b32481c07d15b522fe03e9014916f01f47fa456d80fa15b2458c07d202122be03e8d8690db01f4805482180fa406a40dc07d1d6d04a603e81288fef01f471547e980fa380a3f0c07d1b511f6603e8db0823b01f408e460d80fa18320d7c07d035d1bee0db86fb1c89103e475840f11d11f2e3e587d91342105c4cf47d9883a3f0a3e5c8af1162103c45947bf8b4a1722386c54f0e1904f6088817902791ef601b8e008f7301741108e828f6f370c6dd46ed8712266a252c4a50ce91b8e576836d0dda1b8a3d3c16110d91e0e24a84f8888b00bc1058b1080fb111457a807c8eff0eec48d4767805e0144105807e890f087c243475d9bf22ae23adc81d1036105441046598cb21bba1d1c02f042e0e8a3acc4cf068d1b961ff87050dca3d12386c21515f91c161ff8dd0890700d47a0446d81de120a18dc04f063511ae6fb88f7083a2982222c46b08da110e2218a8314ee11244a84443888a255c221894e888b11142278a7c8883110422689ec8883253c220894a8dfb18ec55c45f580a6047a2a0c6050bf6150429e8591886a17222b1c03f1d8d10d62c8858b0955108e21188bf0842274a211c41b083a231a1d7cac9158e268c20e88b6867309a41378970855f3a8475a427f84fe242420a890284ff105c546411f87fe058408a84230e0a18b437e8338804b12dc1ec85db15a60caa010c0210f421d7413281d703a600943df87590f6a1e0c75886c50d3209fc3d383af03c60a7414d8cd519221d446728c5d097214c4297811e84ff075c0e987d70f621ee43b384190f7900963c3877f0eba009401087a104ca2aa480085170fde173c755843f089e400421a87e10ab211e2012c1c1036a1e12010c7ef00421e843ae82690efd00863ae879309ea09fa009c0250036008400987e10fd210840f5427f8f4203240eb8025003600840e980130eb61f9429686130f0e0a043db81b51ce2173c0b5856304521b3436286cf0c9e1a6435c87511e3a0abc23380590fee1f6438687cb0fae09fc3d542af8b9e1e8418181d703a61c840ca8919055e17d2591c5cd08920c2a57dc44915f52c2e3128f269233165c7f587aa855b11242c782ad1171232e1cd84068dc32b7436f86e08eff009400d802100260a02033c8cb12321dfa031c06700c52c2627584df09552c1e06e8028922b05b470f8afb0e1e058c48a4afb82da387c320870895cf0e1c7cf43379f020cda1d8c3e5076118d60e58634959f115423e81990cc92b3626881d3097e170c6d490110a2212aa55cc02d168d005600a8acc956f005457346f7802a1bda3cec0150f3912be00a84ae831f00540c746f9802a1be2229c01508a50d5e00a835682eb00540ba42f9802a0be22d2c0150b492ace00a8e9e955f005474b4a4f802a33ca511c0151ca90a2e00a828a93ab005470849d1802a3aa24d4c0151da907ce00a81f28ef300547894543802a150a36bc0151d2914de00a85368bc700546c844ad802a364a042c015010900a600a80288957))) (q (ReplayFast.packedGroup 6 0x4847e78083011a3e642db89810a0e1694584855d09060edc77987bd028a11644f680808b4b1f1c40387af0ec5141e28385091596162e3dc8a96824327c401085a50b1604843128da10b7e2c240ce8902824327c42d2858b00421ad40d7834d09be16fc2e189d1161204844818379060a2d844b18b688ddb2994439838914cd169601086b513e2194425e834d16aa1bb43128f1f104216943a485070a122a5a3dec7bd11051bb65c789f10d6a06bc1a68b550dda38c47794b8f93e21ad40d7834d16aa0edc376c0210b6e1bb424183790aba141c58446ed9bc6260459586ed133e0b6c2f44b8b94fe09c451746b58d6a06bc0838b7d90da13b235ac6b515cf06bc33b46b5835e0d341a789f105ce1d2435a47bd87a60f3c6974483890630b465887bd1945120e7ad8c39090634ca35ac23d13da2a5a31cc6390d6a0f5c6a9499d99ba34d468986e51a8d258e3948dd30bd11bb63768b7c84ff0e0c13f495d8842254241cccb11eb634ca417c95d105e0e144b146ed9072267441c8ae70dd92dce2a1825e965732a47ad8d2c95eb265441b838913252b964a989490706254256bcacb0a492ade15e82a2956719344d44a9790763d6c6948d2b19b234b42808cf6951b10645304a4b992a3d8a4f8c1af0911167e251859e9377205443e89b5883221d245dc0111c5d206e0b787f787f60fe422a83b48fe32a245198afb14f51f6e5438a3115f629e226ccea109b21f6a3cec81b0589191e1378265137626d420c88ba864306dc19040158f46005209ec0330279174625a83688927124c3ce43b389461fc20f9c7a303e508261048b8a8103174c0404367885a0f842498367003e12541d94089811e02240488021005111960f087f6849717441254251836a0942190c46506410f2e1e58646813f073c04f486d8a0621b23bccfcb0ef126e61be8ea0935726ac1c28a5d084223ca4d5c815084221f24cfc865148628ba4b6cf0b132506be27881af0a42004c010852312da0bb42d8823d133e0d3454c499f88fe06640cd8b2d1cb61ee24b6c34f035e004c27882dd004215642ab84dd155e25b44b38981972a32824b6c30715ea22c440d809300820a8a4b3cae515ad23ae0078e069167328c6958d31090230e2443ca6514a60e14439484b910e2a5a41dcca5194e3244654850119351c166718d3b0e0a353a3cdc01300421e6a3e6cf49196516464b38a32835f004c0d783fd807e0f6e46d8092835f13c4425874f05da16443dc834f069a27cc2a4824307b6189c23f8da70ab6066429a840b1fc22e340b78a8d156e06bc1db87cd007a22745c743db869a0d3c3dc84f105da1d3c00983fd107626943ad826f04ca0f6a41dc4f10f720d344f980130816069c70682ed154e20ec54643fd99ae34646508d1b1e721b4c31683fc909716443dc834d09ce13c400980211532189c23f855b0332159429b43c590960f1241dc9b915d6290c4324591869a13c44f9818b03da20ec6d181a70b2120ee54c8748878b0f144c043f39a66343c651898718d10f1641d826912d9004e7618012859f374c167401389e2004a02ec2e70585004e1e2805d09ea004c11d83f28c47352461082151991139651a844f127912661638fcb0bc50b8617088b287e739a41578f6287b722ec5a489ba878b04144cf85230a423f3c02e8013078a1ee43eb82cb093216c21e2c99f0ab213d42ab834d0a4614847e7834f00260c143268f311c8e034c0fc8b2b0956159c2b88453117e116c1f9806680bb017431189f103ae004c2ad84e517350ad61e283db1ae101760eb89f100ba02fc05e80130bc60ad44f982c9050a1b5c0348a988687306410a8cb8856b01740eb8013056a23ac14286d7201a0d0c7b148eb80260ad415b80bd03ae02fc07f80fd13be111a02ec28f13e2075c0098fcf020a27cc16487b900ba39a4118808d0ef10b8647582db05c2292a459c98513560b7c4594a238b9a1c424f8c01303ae0c142ab85591036236626e8aae876310f41d8852891a73f2c55947ab887a0f84294401389ea004a169c2df05a6236211fc8d313e1004e3d58e47002639a411f89f31b1a3ecc27880bf017a2e8a3d5c7ab09e21d3a3d5cbab0f5613c455347ab9c462dcc5cc89f3002601b427880bf017a0d3444f8f631e221e843d587c10fde098c51141af99da32f41038d24824f049c0d74bab8482004a5c7cce9040e3472009c01302090b3e47182cf119908366b48c8507be35e2104c6b70412083458b4b8b97161ada009c01309e2267e1a689f31f9e16462058f6289b7136c2ac85210b211bde131899e8b231bdc2c84013820e3f3c29185590aae1484278834d1ec6004c5c74ab7956e34625d2c0870dad2e8e7888f628e8f06dc388c6170e21177630b85dd0e8d2e862298576973f2e243064b7389ea2e725b2c4ad08111e6e29b8b72886310c43cd83fa964f2d946088ce1041632b24bbcd7d164e25dc1e1444b88e6112a5cec4f105d9113622f842f07f1112e0d6844b089a255a5cdc2870a6d11be237860c973312a46508be9041e324a28dc53b03f912a6254851b042a084c5f94b8b96c2081c58e4ab79966081c6734a8d956e2a345c54b9789ce12aa5b2cb6517f2081c5f74b959eb634621abc5ff06ad14662598db50a312e4e6ad8abb19791fde35b87f694ef3a8459642af855e1f5a223c3050bc6) (q (ReplayFast.packedGroup 6 0xece1db8013004215242b184fb095616341d9481f84222a9a28cc4ab09f6152428c481d8b1a1f361ce83f88a332e4c28c87cc90372f3468f463d9a4a301468f8d1b194230dc68e8bcd005e18f224fcc1902c231da171c2e3093e36223c6c8fd0f0320541c388f28e1b130419846d59f222f9a2c3c37f01ba3a0a254cca9181a085c68f421184222e642548be48b032f346bd8d1e8ac72e4c4c08519068632cc3868c1684c3130472040df8a8a037c13044d787f20fec20089e089ab2dec63044a792362f9a250c4d10da9125e03b887882ef32b410b8c1080c7005c00c817700c501ee018807a890b12fc27c43db9d6a0f6a238cea106a109ce03b81bb04e511ae7cd840a888f161c2428580888326e47264411837a24e2207c143168d0ff64cd8e8287b736347cd8082878736b46c68405080e135c7cd43a593aa0de21c5cc27092e0f443c04365877a0f5c62b41d590ca0e1c51341af920613b208ec11d14fd04a60948a2a8327064c0d78411083223d20d7c8ef082628fa0c9ca4711d2107c51c412991c61064519411d882e2b6453840ff8ada2c2207eca5d14aa1064479408d965e11ac537841311f5021e2c684aa80871cfc4d584d5150100fe02180b3069e0d340d7803f060e181c0ce85fd0356182c0d48da106fe102c043848b00562da42078b610b8a2de454d800a810f0c1418382ed13ae0f0a040c2f916d100fe0218471035e0d341a7803f03aa074c25380210f461184040838b0536164c1d2878d06ca2a5a040c03f035e0d3c23087a309421ec43c680811bc21f6a040c5b703ae3bcc170403f808600fc1fe80ff01fa04745d2403f808600fc1a6847107fa03fc07e8ba502522ae404081af010e064c2c9808c8327010c07e84bf035e1ad47208b730915021e021803f069a11c41fe80ff01fa2e940948ab9010e02041a781930b8a164c7cc80931039064e02180fd01fe021c25f8471035e0d3c01f84f91c82133422382ed0fb50206021803f07b61104021834d069e158c1fe8ba5025224840c9881b027206bc040481b869e010c2b183fd174a04740948441024616dc46b82e08883220c0218471007e158c220811d174a236c0144471817a23aa220c0430ac6207c0d78471069a00fc2208da108f617dc2fd837f1bca0ff40438ba508ba04a40ba843c87fb0ff402144418086158c40f834d007e019c22080bd10362e92220c1af0d6a0d3445d8440903f207c441c043007e0f6e07f83da90971c4c1c48906903f010c01f834f0ac624845d283da88833d8c75a84408ac7068c07e85628b4b329464885a5193d207609083c9165d206e0948ab8902f0c140918ee284c7181459d41279fae205c462826311d9048e091812687870c143a78b60856b25dc1e183dd0569205e1388e28900f3b0425186d08ffb23f4538841915090d7634083f909460d741da450f8a16143c3f48470874b2d541d247db824226023e5cd1907aa319a3e3ca8b07f51ebe2858b2485f31ebc17c43279ff20c9a3d7cdef10f60e1452d4783931626541c388368eeb34b46548d4d1f4631aa389c81f103a205a055c37b06f23bc40cd81a70155176605683f88b4b1b94655458b8ffa264a283c81511fa0e2447d44e1860a16a4481444185da2d1221dc40708160f842fc8e6487e70c1459943278e261832170c3f31576314464f8f5519610b3e5788ef0841b276403340938b521de2046cf990101010e1a780428103024c2ec40438102010c046820d069a18145738fcf081617ec73184cb2002090c2868f6304ff10d45aa420d811a17ec1068e631f9e18140218081035e0c9c13f834d08162cac2d28541081d09fe19381af0e9e0b841a684e11d6a2cac2a2827f154908361a68021011a132c021820d16aa10d4286850b0a7e162a046c1af059e10ec7e78087011a010c24580d30ff626a464a874916ee0a141618f6288772b9c167c2cf041a3e640218081035e2cac193834d071a103e2f48ffd05b61ca21d2c34d07190b3e021820d13020e9404082431656010c1068981035e2bd416785a9081e0d3421d8f671de2367221dcb2b11660de47ad85e902c631421d9c3b30545103e47580411c7e234a1d2c1390332066c0ce81210b520c7478f87b912320972106c08100860b741934043853a0a6c1a7804281270edc20787cb04e2024c48b891e8127104c54f4043874a235c02182e70e9202041c883b7035e024c1668ae71f323c54283860108be212c2458775136610ec220805b0a9e08322ecca93147609c43e543a5810206bc021809304860a3c22c834d05ce122c11982310b821d245848677011a3e6404387fb1e220e9459742f990f229641c38a7e8127020402185b7053a0d3c04942af87ae261a049cde3051e0a6c77983f3157630b46578cb1193e3dcc70c405b8fb6254a021c08105da024c021828f035e0abc02d8f63019e3252049c043010206bc475805b88e21762021c34d00860bb40698eb51495010e14782ed00b6010c3c1405b917623ac04982f90c0a016a3c1c29d05360d3417688bb035e2a6475a881b0d6b12743c145078ff6122a1e4cd1918ce0f246904121859e25e2040c9f1010212f40d784590cee3de409044598f461e32090cb091596122a040c34f010227c40908f990d6a041c7e7834d0106137c2df85c3120610d42d28980810306bc4f886b5069a) (ReplayFast.packedGroup 6 0x4e44818b6890b715f417586768703363457c838081bb0df475080dc8bc315944ea8d988afb12242be885b00b60d2410f834f053613141ba80210b3e0e9428b89791206239c1fa457d90b6016c26285250a1200842cf834906ea0e9410f834f0536145c76489790a02229c2f083d70afa2f6c6148c5111763172453c87314ce229c514497998d635346068ca919ba12e44b2c1610889216e02d84c50a4a087c0108493101e224455a805b098a149410f8021092622441a4885b11ce292242dc0210a4a124c42d889092bf31ac60681610d4d0fd64dd87fd02520fd407e45019a02339469e85011a89247e2af85611a29239e45083e113a5228620284070bf23e92405c2f919f631ac6a68ca90e3a34fa3a3cc1101de30f21b0c91f101611441b045e191ce107c5444361923e202c1b088ff13c604d444d85cf0bc21d1c3098a4c9137288450a8a2507ea218a1b0c41f0af60d84471480b928a107c44b880b11360fd4450491f923e24824a2c831128a25941fa895e92ef09d449e492794662a141fa8a5c906730544198d4c920700842cf8f4f074a0be202dc05b11db088c01f47f7966205fc57745478aca0dfa236cc51122631a20bac17509b510f60478089086308c449c4401882a1d6c1368aa486f30f4c0154091812200fa1a3c379145d06266288103957631a204cc4691e11016e74c829d00b613dc04c8b7d00561a6c218409989ee25da02dc241047a122410f8205004213b4249805b05360fec0c4405b8206122410f802109da124c11e82050a2e0b3421f8347053606241db845500b6378c3ba892711d20264236405b87f20e44407884d13c60d14492854700b622ac51181d48313100441a8de30eea249c474818911da21ca200c9791de50d1e081848909da141425e89dd1e9e167c27183511b42065c0cd819d1b32240c14d843d07f210043fb8346887b117421e840102dd260e6bb8c0692f3203c20f889092c732c4672820b1829231e2098a2a918726fc1c389c88207090408144159186258c20a88c692c7230c5a489da920b083c1038bec81573d9c0554431920a0f4c5bc41038862258c0818b7c92c7258c2e28431053625e4779890516f925e634d8977860e2df24b1c48908630a7408284f7043e0a6c172802109da124c20d84ed0a0a12f47a7859f0c520edc2188b891206275c482c02b0646246c58b446d831211b46514189923624140c4446d88da2f9a4adc4f7083524e63f98258926b324455d8cd8924f33dc48d8c9a9183352462680ed1841105620a842111811fde00c87f68a8f016c7af8547105124964de887e92432aac52882751125247e20f88e6922f221451f82751539242e13a8a28920f39d46d0490581de301a478c03100762f62477c4210bd10de64e3826b14fd03761bd837901ba3d42476c0ef17cd23ae65889131a6523a6616891b1871239e485882311e20fd4493442391ce3e5c135842291af1fcc12e48c5995a244c69744a5894a36221c0cea103f607f40308380916736344288e4c905731ec48d8c548e271c4c4828387123d12de25b88b288cb1194306456581b22c1a2a3c87b10ca3a2c42444ad833215921c1c383105511962328546816302c4256457f897215fc6dc48bb81de2c1245bc5e3059522ce04c846c9157295c53c838710ed229e1fa8a5288df17e4237488b9b5a019a237c5ff0c0a11ba07cc30301f120b6417882d070e256a3cec0df1b1a2be226dc4530879135e2258ae915050e3e16c89e4808713d402180130042136c1c784d7008612f42ab862709ba1d3c18280130042148455785b10f390e3e02188830b02137426b85570c4e11cc00980210a9211fc557819b033a368c4588967071d220e1208042871f346468f8d27186e12dc1c748798026259a421c87d10ca0b7c40a483d985203bc635481f922630b240dc925108520364458935112e0b644a24799945e2ab454044d78086135c009802109b5135e3cc84f50422135a3ccc4f517322a9a021c4f5008518f6028875c88371cfc77a841d083623fa2b1ca330a2b28bc21088e289af26947c9874e874f0fe420184d6873b22dc06042359be21e6a08fc39d1019010e27880430c4e004c01083a7098211fc08f81990ab61d3c7dc8536823f0e9c1a484c10086189c009802108fe06644f98dc70ab6102c29b811f1f72388a08fc6271b4e156c6e384790026047c6c18331001e08447fc82350c79047e23983b707de0f844b3811e846b14541ce823508322aa44c1411f980a346c6908c6719b6047a1d3c0430c4e371c1d3804308fe06644f9874f08e20b221d3c4e70086189c2ad8da10332369c6e389f308f2004c010853706a2158c0b78409074e11722b1cfcd0eb226ec4b388db1035146625a8ab11b71145641e884288d703cc3cc43b38a762aca10cc2190181010e2788042873b22ac13488a6846b26241348974843302a411a851480870b740214069842608645f6404380d2139c1ce8ad100d2239c1d7801300ce0d4419d8959008609bc68f439d80d20ebc03384dd073a0d244f9846b04210e7603488e7075e004c39f895904de1f2a034c9f3076e137427380130042207c03489a5078611ac1ce83490a3101a640f89f310f20d441d98ea11b1a01a40a1853b0ac521e626e83491ec611ae75a846a8767137427383b28ac71de427dc01f1351))))) (q (q (q (ReplayFast.packedGroup 6 0x233c472404d80b2036c1a4804d06ea130c120823d0a2e00847bd8343065e0f9c05883f481b7016415080db03f2013400a82050482145c7bd83b708da23a418f81631086238c480889911ba06d40bf878881b7016414b82a101b60d240268375048208f4010859f15aa3dec19783e701622134261891515921fca06dc059009a3dec06d80590af207e40268015040a090428b83b7055224b44e880f1102a217c43289e305e1036e02c84c303f2013400a820505421a9406d8f6502ba244c63d89a11ace0efc47a415d98aa33041928cc681b7005410286a5054200841db882b02c62d3c164880e80b3057400a8059069201341ba8205048208f40b28c3f1c4a34046a28cb1162600d406d86ee82cb08f41208015040a013402c837503f20d240ae8165098a096c2dd851700420d0c15a425b986e33d468d8ca11a3a12e401a836d094905966548c3b1a9a347c69a84b9006a362433e863b1ee20d3c606415d83f20134154801503f201641028241047a05940ae8d07197e096c622415d847a090400a820503f201641a48165009a057472b84c50a2e0fd4481836111ce229a0aec15d1111096e07887ec82cb341465c8c430fda0d3c2c0415d84b62134473883480b3005410281f900b20c7c47585bb0ff2013411e8517056a395c47f887d151228cc50f8955139605940ae82fd1d6205ac064869680b307e40268015040a016415489b280b301340fc8059055300540108b4f10860b247af886880b307e400a8205048208f402c83d31966310455187ed1a0501660fc8015040a0aa4026824113a203c402c892d10fa205442f886510f618442dc89e305fe173c3e7854d1e6d0aa60fc804d002a0814120823d0a2e0084352882d10ba16ec49088911cae0b2447f8945113618fc408880313c6057417f816b0b9e09d430980e708d214ac0ca89f50e4a1afc1548f1c8687167c7a783a4856b249c421425b924a15ec44841f9809a07e212ccdb700cd07e614e857c81b719fc0ec404d89ea005601f80db002a07e4278823d0272066c3128841009a096434d8199063a084425e8f4f033a09044ee81af161616fc25b851312f213543c088b4809b13c425e84ed13ba13842504015868607e426f84f101b613b4282859f15ea12f44ee8f4f048208f415a801504b61a6c6548c0d1876337401a81d91b921d5200ac4bd03c2037425086b70fc201340068e83048a00540d382c3052a202c4ed8552809b128424c8295050a235c741869b009a32a46068d4d09aa3c921a1c1f909e212f406d821100d23d3c06e82f880d312a4034834283f3008411e80db075e07e41208489056a236423f874f03323ee20fcc021047a036c1d78489097a036c120852103f10ebe25e85090422148426e855709560ebc2d684a0875f0ebc250825d034e3ee21d7cfdd1c450bc62e785dc856b160441b41f9807e008440d8581075e1d3a06dc0db053a216a06dc4f10a42036c26282cd048208f428b802105da0c142d884dd0ab2155c3ec8349155e114c2e58eb50aba159c2b681f9174e11fc21f8513036206640cd8b2d1cb607845c6803f178a0ad4323895f02520c2438886c90d12086c10e807701de23844528c3f172215fa15ac2f1136a208c388881283f300fc22d844310a5036e02d803f048208f4010829b051e012c15a853b1cb6235c0d181a7025a13c411e805b1bb2396c06d87ad060e0bb40fc8aaf0ae21f6215ac05b09e225bc14e829b00b61484291803f0482008417683050b6225c44f685590aae1f642b685d3056a0f143ba8839159a252c5318a6b08921d1a4f6c02111b125c601085230a4216c4182845d11b2174c3ec496f80b613c414e829b07f6008402d85230a420bb42d88305053a0a3c14d896f093a218c313855716b925be01088d900b50fc61f88afe9183238c47e8275102903de0dd80f6914713544564893883225ba248c4911eca136a07ac1c11cda03d22ecc5d908bd0ebe4d283af10a23ad2437c1c515b5214e429875a90d703b4615486388b602b45d0485391821d1e4f68746896f00fc09084b6893316a47e98499003e235a418c75906a10bc643788631126214c41885cf05e11d9e0b08766816302c4203482f8c76001c03f4803905e21aa2fac3bf0be9200622488a281270b9c04945af8f462dca1a0c5af0681124e3d184928fcb008400988028f77008400988008f67008400987ba8efb008400987b28c2b0084009877c8b3b008400987e485b318542ce42ab85fe0aaa125c2d904950ec622983b0866f0c5419b43578c0a0d5a3d5c4530f5524563d18970855b06dc15648a3837a24522f0c5e10eb120be16f88a2867f0cfc2a3482d9892244c61840b18342069c0584383905e20b41c4882f070620b24f6c0f301e22f4a352ccb91eb6355a25bcd19186e33d46028d27096e347a06fc6a501bd215642a886493b7058c0b38bde93a3310448d8c2e937b07bc7c949b9893a16b47e947f38fe6150c12e48d38c9a07dc30288d290bb33344898d6c84db09b442e49b3997e244c6ae45099c8208421f9c4e309550b261648ecf1da217fc302850909de0fca4cdc3491f5d0b2676781ef04620894164808f0bc50d061a0840493132a1c1c38a5e83ab0754518436586ca333c1df8c5a925b21fc51a8275150d22ee13a892c90b7216c2be82eb00b613145be819d0692) (q (ReplayFast.packedGroup 6 0x2cc0838307111a0c1c04e80b3020e259c2a48307013a02cc1218f67020e00840158037034a081427484f303460a241db828309221172144c91b15c62cd2141c6b7051214dc2a98b0307be2eba0d1c09d00561adc18381a30fee0a0c25d891b0cf20edc395838b1eca17fc29b84511b762ea22ffc6b70506371429b43678bc22bdc0158b1706ce2aea2f0c29b05420a5435b85fd060a181c2f08b3916362c7415385c90b7628022f0c2c9122600aa29bcbc31f462c3228dc1d30a6e14ec4dc851a8acb15941bd43c3878613621b6c1b700a90d9e1ea802a824f0584093433786da13f419b427784ee31540168bec85ab0b540f1821c863b0b9c18e433186ce0f84198800f0022201a2eec4b51b71176601c8ac71e8e20bc33e4407842e3d1a13cc02f04f1029e7d784051b5a2ae42038b6b0bf217fc05280a70332149459b43bd877a38ea03dc16100f501e603c80071409172e1cc87030acf19fc35644c38cf61cb433e80390abe194c2b3446380262b5a18cc5ad0e79009618c8024867f06f426142a980220aa200dc01b067d0bbe3138da685b3118c16c42ab85de0aaa284c2050a1116be0e988b2867f003419f45258f461fca03dc3d5096625ec03d447d8e4616f21f9c4ef07e511ae0d981b5036e204a21bc4370a49115e06985ae87b3129400a43c181a607ca13bc02f00722f7a09ec11104ee04f21cac3950c3e185c54343959462184c51a434b86962f8c62d8c73072a283464043958692320c1a58be318b6014c643846b18e50de66ed86f886ef059c10b83948697316c1a78f5b19010c8e0778a0a821b003c05481748103176c2e8402583a23df2005c9431176209a004c0b30102002c1648009010200ac15085fd033a11f473c8f9d1235002601282a100120a6c7a140098012172c0d48607060e275c73c8408804b0a845bc832301020de2004c0b30102043401582a1001600f40048b7916be2dbc2b0802504822dd2004c0b30102002c01582a1008a002419183b707b20f0422b8bb8864702cc040800b0592246c015400984761adc040802b050619d4375803d059202cc08682a1177e2dfc5ac824704822eec14d84ff170a08b415380090d050b26102803f0645020616480810356067424440818696172c18382c90d36182c747862101010d2e2fe8376859313dc2fe819d05920d2c6d08b531ec50b26164819d0bfa368427b81a90c0e1762164c19d0bfa36842e58603034a0fa41f7843915fa182c0d583351b320be416445d99bfe019a2e5c60b0bfa16e6156855a8b6322dc16580bf1f1116b606984888b3f0f541e68c6e8aff28242becafd00d515c614a82c48adb0a1c4dc442f885e1ca22b3c55f165111be23784048ab313045684557897200bc10b8d888aa712d43db82828a9b088401f45238c8a3702290c5cf0f1d144e27f84fd1a1513b6154863089c313d401f426788d214ac1334035806a00bc5e544b7832203a40c244a9895212da031c01300c5134e64f8b2119a90dd61ba8de6898b0acc0f08edc898709c416d8310897b10fc42044b786760d1475d837e89530cec253c5fb120d129674e8499807e0412244c03f021110ee477875e885f004c2f482db1ff9108e182874e845f13fc11743bf961e3ac21d4c45507362b3c23e85ff1bad0e560178f22855b004c00a41a3925e20a4134893c825b068c096426781961a3a125c013134a10541338aa4846b098c16541eb872a28ca035c29b020a087c10280e3048201ac17881eb1de61b5449a8b0500a23e0c65141eb80d6087c11d8f57017a02fc17582e50026034411a81c708da0dc4731810913be3f441a8860f0bf2030c3ac8409049611741d486d70f4a004c226841f03d5092e0098455134e092a11ac0130c5210bc211406b817e13bc175821f06920cc47e8806b046a25e41568349017e0cc47e880131ec61ffc5b588cb0dae1f9c3e842ad9fa23b1421d837107c211545ab86d702521f743c382ad0fdd08d610f8fd100d608ec7ab824105d60b94102801301c603441c6848913ae2dac46586d708b6110c11a85e90fa20efc3f244899fa23b1400981c706e2398c08483e108aa183c0618b5704971b5c3d087a509121d8413587bb0f661854125877c89131e843c287a90ed21f243da81b3049511c61d4845c846b30846648af3046910be1fd83f916ba116c217839b173d11b60e38e88889b28a4533826b138110de262805a87eb17541dfc4210c110ebe1f08330874f09ac4e64381822631b21bac9051fb50d86138893c86bb137c49487e8868719841c0432592a609ac49742f1939e330a03dc07b00623e1a164c443176108d65058235096a35fa11ac4b9141504b60d3812d0ac907b63dc8470815b110c22d8b2680c70a6c00a84f509e20bb411a823b060a13d401f835109ce062c4f983fb009602b45478062815b11fc0f6819914ed018e1fc83fb004207240568a73074e018c2f04235802a08d412142b595da211c5f5820717e908d627a803f06a2139c26e818b07f23ccc46d82b50f9a0e6c19d8234856b0fec3ac84d31b4e18841ae862709ba139c2ec845b089a1e6a154c01f073e2d9212dc1ef1db908f640f8c3883f3094c3a8887082cb129c603407d80fa10da0aecc0701de30e2070c52908862c9a06dc0a301c101360068019067d005600a84f7009902c6550889680b3) (ReplayFast.packedGroup 6 0x395c73588f30a4e3f8a061c099018a061406140c5819e13dc16881bd0132004c1ca806b061a1b1435c80c51eae089c07580cf00d610847e0820881d725545448ead143d031616880990292004c1ca81bd061a1b2435886c70e6a1b3433386c503c21f7c1598955151217c43f5806b019e091450f82d91f822a02061c0cf00d628cc2108fc1145d026607b826f072a24b414080c3019e01ac10f8edd05d600dc46081090132283c5198a3110ca289c4f5816b0b9e099a04cc0c3059a1c24362809904ea031452d80eb1439026642b885f10fa21ec438859b0131042613780cf018601ac10f84930f460a741f98281019e030c4608135035604bc175806b043e3b7449682cd02120d247d787fd02c203f44dd87770251042640e83f907220e843f884190252200453640f784de030c17280ce81db0b944de40e7836e238a069c0cf00d60ba40f785a90e623a8c061808581a61e8c76781ef102e08c43fd808513d1031e2c98b5481872304067806b0f46030c06381ef137a3efc2498875095e106443e40c781860614067806b0f462c440f089bb044a124c1a6843d07560fca061c0cf00d6030c0f78173087a0892061c8c1018606144d140c593d609d44ff40c3818627fc4608a31019e01ac0c28a850fbe107c3fe81e10356089421e834d16d5030e14088c10376033c13a89eb018601b4076822503c213dc5198a0f1e1a05ac35981610301030e4608149060209d43e18281019e08140618be91586031c35982830189031e067822503c2230413a8f0d09ee28ca062c1bb0cbe06540b480c5018e04cc0988634818723040a483010f860a040dd80cf040a01ac0618169026604c4507816b01ee089c1188a4501ce05fc35e86bf0d6204240ca417f9d5a28d2073c0e7018a031c31a8c2e821301ac23485f3098a289a07bc16b037601ac72b81d5144e11a406586370c921d1407b80b302fe090c28b83951e5e24b2061c8c102920c0414081bb00d6196c32e86af0d720a2c0a4830100d6283c0b581090cd6030c739825f0bd63a6a084c06b08d217bc0848a26851715145138469019619ac141c16b141d0a064a98977105109be27a80ce8413286c4a88ead150507de00f84308357299c4858872830b13dc06741099b9e395a067c1090cee126401f806b019e16dc0c28209035608ec72b8aa707ea01a20f5c94d083222620e2c1c70b5906ae084806b0cee00fc702810900d619dc24c81ab0476395a0d5c10900d619dc01f81ab019e16dc17681eb03ee1e8c24c86d71d8a0ae410481c516ae29cc1fa862283d7033c2db81090cee01ac01f82ed0f461fec7ab860504620a3c2d841c5819e16dc5538185821200fc0358e050ced04761568dc6821304240678923023a004c0848aeb1f52033a08ec26f021214540674109802601ac31380151b8d033e0c284f10cee06147cc8109087e004c25280b303d601ac06781850f46227c141845b08be04741408e6b044e3b644b9411d81223b1405e87a3093a128c24a85a30ba60e842c484db0aee37943b982cf009a0a2a084c013094a02f405f81eb012201ac0678395030a1e8c15382c9041206ac0e28fd1060a151414085e90e5204241388fcd02390c1603584a5047639aa140c53f161107160db806b0f463abc0e287150e3e048435c86cf0bc60a02164cb5b03090a9e0c28b5b0507004c03580cf11c606cc51884a5016607ac1ca8245041206ac507874b08ee1c5c39a86630e2a1ae450785cf02d614843608f1d03ce36fc70d87e31e0e1a4c79e428180260c341668121058609f478e897283d707ac51a41ab8412033c0d5844f03d5033e067892a84132e2c4c941eb950e09c44cc41ab89ca28ba0c2c997030a21f41378a32830b004c542827114650426138841d14cd033e1b0895280d7033c0358283074e2a1a067ca3500d708240358563054e01ae141888d041207ac0488105016601ac06781bd064a007420f86cd089a199c1b8843f08aa06140b68a7904d62712067c283200d01ae0048283111a024408281ab0116071c08480cf13be0a043e08ec51fa23ba473183710bf20aa4418894700d61de45b842a9855211c420442a785060d1c10481eb084240143ff42898c4e16e2141c4f50355082627b81ab90f2122a0d4c5390b7106961e983d50695068e29c8ef10b0d067e24b8992833b12cc3468738820f09d475840b1889217340b681b70d9a199c3618183030a39fc2148115033d02766028d1f1a4a343466b8d271a36347466d81d10ac21324258833680b312e42ec402b9006016448440098c1617f404e85b900560d2400481a90c0e0c1c1a784f715fa102c426409d8012182c0d585fd033a0c1c244869b002a156a01bc46b13c602c2004c00916f200dc14e8b6080132c5c0048af7097200dc5b0830507ae0b24563867d0cf6130c32b872d16da3d4c5af81131e7a1d5c2db8abf04460bb2004cb17059200dc5b0800915be00ac35b809d0b8a2de425c834f157e2da40288322813b00dc5b0809d020e088c55f410780122b7c01b8b610d6e014414f8b7909720c8c5b4409d806e2cf45b04037806e02741668f42813b0b3401586b7060a082404e834f157e059c45482a7052e2d7a04ec2cd00561adc0f0834f044900de166802b0d6e07841a78225084500ae2f08367060e0274059810700560ab4446402b813a))) (q (ReplayFast.packedGroup 6 0x8cc0218013004236340438e4d09ce2142043c4f5007e010c11981af04aa14ec38c84d1002600841e38e8f0d02139c04341af89ea00fc021811d055a13c412182330c4e13d420d8f6309ce0d142d78350832b324465586e5194905c618082fd05fe27920b5c5ab0d0e0b52003cf470cfa001c37e41698b8616fc0d74147801e2b0208bc01d18cd03d60f187510be20aca002c0ef096a3cec505867d000a148a06fc80905be0e3a05dc8df142901ce4ec880480e301ac3138013002a371c45e801d102a07042db84f505ba01543628699017623740b5801d002620540e085b705ba015436286b90d321b2439d8689115a186c17e876f0ed60324192814700e2078c46680730b2e17ac165827d04ad01ce00e8013102a070402a86c50d721b2439d861b0b7a2e9c21f8b910df602dc6c08f1d120101c6064821d04361d44126807300e217c42f6852f0a6208a42de82570972158408b8e12817722f400e81e11d42068c12988f2814f01dc0d986c90d9a19743278195091e179a035c06b03d62264035895d014e01ac00e893d1542186c44c82df06221b3436180df0c4e2e9c21f80bb11420e4420f894b0752253c7da893a8177037c27a803f014e24f4035889905be007430d80bb01be11fc0cc8aa106221b2434485b701ea24ac1a4821d03c2010c17685b3165903d627a80de8177037c0538899105201dc05d40df927a029c035889905be20a42548949123a254a053c89900d6257444c801312a601ac2db8409127901ae49e889901be254c053801d01ea24dc16884110d9a1c6c239806b0c3a25543c38417083a25344a585a709d605a423b8ae5149e3bba0b4c43f0886034c1cd834108a503d60538473113201ac06f8953082e10744a6894b1d6a36b476689d906660e444a7894915ca255c22185cd0a563c6c1b787f50e29037e2788954814f255427880a6817713d449540a792aa254444c801d12a624f417e861f037a102c10282db067e1b24362865d0d123e644148077014e12a4420894d029605a4209894b08aa00544a780df125e0324748803f182603d4192803302e202ea06fc0df03c20872053c82912a6187c00e8949014e1f4a205c95509ee24aa204c95505be1e1c20c894d0952252448e88290122398c0e3837113be04147e885f905530aa436b43fd996230542228ce485930b24427883e87eb300c68a85f51a21072600986d71fca3ffa0dfc157039206fa1eac25d1d05036e03080da878b167c1e88c688757007446243a7864a1b121cec1610de90e2e33d848d0c650db60178cee86cf32b469c84b51b990d8641e80f310d50afe45d8824841f08541078c4e856f0adc15f822486bb30146908c670bea346a1a3c2450f42150a179c2f308f903e617980f885570bcc155433985e61c8219bc2f30cd50c9e179866e832b0bcc0ca432585e618da191c2f30cd90c361868b8319450c3601e803918d10c1e60a8be7180629f45e54305897e04c425542f5875217e42fb80d283bf1b7433f81de85e700743fc42e982c2176216cc4b909850b2619c898504ca26da15cc4f105b90a9e102803f059a01a2145c581003a34946028ca1063e12d41a48a0b00a6346a144c0911fca05fa09bc039026e36e2138c3c509e620d2133c539051107164e08267038a29940098a67035a23d41538a2904e20b6c3a9841705162982153c26713190a2e00989c112d23e82141c53f08690a0648d8d1884df048c151426793823f044ad42498c3609241b6425f89fa13fc2898c6317fe17d4684425782d60bda053c82912920e1c4a940098012029a104c00908dd07de0048b7083cf00241ae41bf80120e720dcc00908c906de00483fc835f00240d741238012048a0d5c0090a1d06160048326830300243d740ff801203fa0bfc00916c504ce00488be82630024458412f801222ba084c00910d903de00487e881db00243f040eb80121832069c66507361cca067c1c70c51031600482571231030e22781b91d5e37ac0f34099802610ba042c8e300ee25fa035c1bf03662542007c00f03ed00760c280c501860264009839500d6034c07582ff01da06cc0b5808513d6280c5008ef713f6173c00e84670b321b3436281950e421ae476f4085818a026400980c301a603ac07681b3072a033c035825b03de1fec29380f70d721aec362810914660c3416687310109042617f8109146a289c51585cf08d216643a6410985be1b9a07bc09900d6033c0f787fb0c0a3d5c11380eb0026030c06280d301da05ac179827d05ca0b12076c395019e01ac4a9893d12ae24dc4aa894d037a096c16f86e708ce16644a48f090d8903ae06980c5143e106450c40d38186034c067806b01da279a069c109018a034c061809900260e54067806b01d624f40de830d126e1b140f787d70d720bd47ab40eb8212031406980c3013203ac07b41098186033c03580ed140503de06180cf00d603b44f540eb819e01ac38486c50d723ab41138f5703de28042108fc113f9034e067806b059a26f44d140c5818602640098395019e01ac44c88fd11c6233448082fd04b607bc06988f31eae23fc234852b044e23742e78ead0d721aec362874d0e12166416689bd11ed030e04c80c31132039c48088e300260e5406788dd018a13dc47f40c5802623f4152859b121e031436287ce818b1ae40358ead044e) (q (ReplayFast.packedGroup 6 0x134416080eb060a144403281a707a9047e27a8e830a3e005a08dcca10f960a0207ec9bb0ffa04a448e840f06be03f2014c51f00ca046c08f802901af00744c040299d06074c2608049005208c406b411f803a047a0c2c10101bd049e2a7827a823f0884032851f03a613dc2778205023606640d0812702aa07dc08f8049069200a47f98209094608dc292411f823e100c1a841279942049c08f8d191ede246c1e98d26824f06647b18e6108f5047e6508d210efe3462086cca11a320f2448d40e18dae3f9206fc205002a0a2a069c4bf018a16241a3825c819f00f4478403b807600e47c540bb803a238c4808b2311f102b6471890115f623e2051c45505e9024e30d8617155501fe01c8f8f00fd021e1eb888e80fb129403ac4c11b06003c0098087069e0d247e8807503a615fc2308f9901061d8c3cb87d106e901d6007834f00fa15f4049829b00e9024e1a78fd1002613047cc8e6305da39042fc8b2c80eb003c1a7807d0afa02ec05e8ec50026021c049872900ea3d8c1a784c109be17042e38e4f030a1eac0564075810e003c1a7807d0afa004c04987290bd202ec05e8ec5076e130412280cf0b6e137c17385c10b8e06143d5845b08860fdc5938da5003208ec1da855d00ea309460f8be118021c745f7407582c201d41a58f4118b1024e007834f00fa15f405e8ec5076e021c260809308c6033c26f85c10b8e06143d5845b088635e46108c851992188c05182e8819f004c35a8e4108ad024e007834f00fa15f405d80130982024c720824b12f1024e007834f00fa15f400984df1c9e122c4bc407d801e02f41a78fd11d8a004c04380470982033c27b8f9901a60b0c04988d301c201f408b80df1a3e049c60c40df8bd2122c26a407d9cc20fa403e80de81c3026415388ad052a276a069c0cf09ee048406780c70ca2003c7cc84f7069e3b1400980870982034c73083e90872037e2218d611976348c60d82150e51034e0078013010e0d3c08b82a3047604ac25083f70422116c39484251abe32e42e58d62819f003c05d834f0026130406785091719033e05d800f017a0d3c1a480470982138c11280cf01be0d8c0fa82b7081e0a8a067c34f044a138c00780bb017a3f447628013010e0d2402384c107e6034c0c682a313be07c42b78573019e06e2069cec51bca1eac05e801301c63984207837103e2227c10280d281bf08941028ec50026038c25185b5078207dc10181b1038e00640678b45030239841d880d38886164420a8aa513ae14b42a88367182102ee00780bd069e3f440098349008e13047d78b6b1d6a2ae471e808307d213e4146857d0545029606f80ba814712e42588cd080e301c447f409d8ffa03f41c389ba801f0084043834f0692011c05984c1048208ec19a809d040a13d427184f71e960edc06080a50f56003c73083af08b611cc473801d01461354147821f021a26740ca8b8103b619d433c862d0e561c1412f806b025222ac2c7851c81471e34353400f8982011c1a4823b013a3d2c0608f3311b6003c27b84f501a62224473884c801f028c0f9800f158a07bc7d781be81a7130404e84e300423d2c19a8047018202943d588db1e660edc27b84f504760904043834f069203841fb80d313a63ad417c820312f1034e27a820501a624c41da82a30aba087c4bc8501107612e40ed867d0cf618ec39685850bb6338c609876718e1038646d833504760904010804705360a541f482250012080c7b182631fd211ea069c84d0c7232b46378d531822058402c409d8982360c19a823b048200841a78349008e130479988db01ae24e40698e6105360a541f480e1013a17e41ab8479037d027620281bf1e3e2e9c3a7869b0139038613182c481af36947418ab3076614947db8fc881a73ccc19a823b0482021c1a78349008e130449c80d3051e084445182110d36047c27884dd03161e6c1438faf0e9e045c5fe80d702c22fca06bc247112625d2069cf33008e24e406080a5066a008426082a3059a035c0cc823501a62e7434d40d3898200840cc8235069e0d244bc883b17020384069845b05f213743d540e1876e11cc17685b710820ebc08680e107fa0d2c0b08c14821b0fd463240e1930e219c0178bda81af3ccc02389390182029446d833500420d3c05984c101ae10fc1d780e10d3625e417c84551b42183c0ea806b0d4622aa070c4dd021a1e2a06bc021069e0d24260847b01a625e41ba869b059213c426e818b0a521e6c2218faf10dd034e010834f09820be44b684dd01c1021e04380210692011c19a8f330ac902ae77880aa810f0d241c684cb09820d3c7788c230fce397c3028eff010e0e346118e5f0c0a1f9c77f85fb1cc63d8a043c5fb1cc6397c1db8605002616dc27b85c905ce393c04381d70f42116414d87630eca134c0f1896318ba261c64840879cbe180430289d507420a3c2bb401789ea047431385f909e214ec00980870692034c00b803f00260b742c0832f12b1005e06b801709f5035e01f80211e221d6c2c0874f0c9a1de2069c11d09e2021c1a486270bf214ec00980210e32011c5d1408789ea00fc02184f1023a17e431384d106a217dc15680871cb6395c26c83c3121a069c27385750f36278406b80d30835021e27a803f008613c408e862709a20d446c68233010e019c4458db709ce3eea043c4f5007e) (ReplayFast.packedGroup 6 0xd3c1a484df09ee020c0638ad11b0603ac09188ad17ee0f6c04640eb89e2007425284d50a0d031e04184f106920d3c08f801d065e164c063807520021294001850705f213540a08546810713dc26f8349069e007423988411f32189409c8b430042065c0cc808301d60fb41f0811906b903ae5a184c10e1a1174008845301d618145aa8101025609fa075c0ed104203ac2d18b44825b27541c6412b8936060426d412589ae06b2091c34f0189047e12083d88237081418f40f7848a3a0a049c30f1cde024a020c143008102d6286851101ed010614d8049003a046c22f8041052a260408f84f7016a112c0bb83aa823f260412c8b4e8237011400e80410092000c082829b0542260408c820509ee23ac11e8acd02ba03bc7ad8be682330b7458f812082231144772410d83de0892070c4dd172d034e6168ca719461ba470c40d1803a301205ac99311f60b6c517407f8b1227540764079876e190c31c40699d4207f41bf40659192293c1cf854680b7066c80c4053803a000a00ac3a506f615a42b5812c801f0e0c09a800e800700546358b2b069e303401680031a3e32a40348f2b0cfa18ec7b88d9480072cac0018d4d002a31ac2e2834f1952303413b81cb02c2016c1a48d35062a014c032826105260ab46898d4b022612d46dc81371eee19d433e862b0cae02d458a8c3b07a2251c6a4406596560d3c60683491a6a014c00a8c6b02c232a41ba807e80b700546358b2b069e30340b08ca9040a087c66e805100fd000e00a8c6b19520f5c0018d2d03d2159c36e4003869e0054635805b1a3e058c2dd8ca9097200e41eb857916ce303403480790aae101c171867d0cf6044408781c100ea195c3968c3b0006111c07283a71d61016e00a8c6b1952016c1028ac70cfa195c1a78c0d0eae044c068405b81a232a400a8c6b0226016c32a867b0d59016e00a8c6b0eae00fc6064015802a351c02d83bb0772034c696405b802a351c654829b1a3e016c6a6855f097216ec13c8583181a1cdc1a786db03d234b202dcca90536347c00a8d470532344c02d8d2d00ca34d458c834d1819016e02d80d39686352202dce49002a351c65480d307e235341a7855f181a09e402d8d1e81a701240698c9d1a99034e6548d4b096a00546a385db01a61cdc1de40d3802a351c6548d4b0bb60d3c60683a31a3e1c041a48d3516a20a4468940159952038468f80d31a9612d400a8d49021a0f346968349069e34d46068069005e3e32086cca901c2347c0698d4b096a2aec6968349069e34d4606805306ed0386069801519520a7c6a6810911da30340178d491a960f3c0708d2c81a7016c069810987d21562069c0151a9232a469683cd1236081401f8068802b034c00a80911cf20412069c0d3168632a4696803d11a2352c6a680e183be07a2069cca901c239740698d2c81c315a41f28f75055a05a2069c1cd1a7e352c27e83eb084a3ce436986df06b6026c73c8c3a81a30a3c68940c593b6127a032cb511c4207a202dc0150026024402d8e5d086e15f4084404b863a05440b980298dae3e22007c84b0e25002606987491fa2066400480290a3e069c137806501a6369402580c501a2002428f802903c2038408c820505462d14007827d0aea043447a8917023e1f7c08d8a06823f27bc508893f0ef6290208dc7df04ea216208cc117001e0a8c5a285751ac9038603280d31b4a1d2428f80de81a70af400480290a3e0a8a068c065023d0316004802900ca147c26884f70189012e004802900ca147c268804b018b2adc100404b801200a4032851f034e066402581ef0546048c46a8b450256266c1fc404b8012147c01481990342134455b812e801303142c981a70a3e019402580c501a613d4102854d07ce0fb425f8029022e06640d084d103a60d241978fd108f6037c00480e1025e0a9415e840101a103862c681f281a73a0c069801704c10316025834f0a3e01940d3819909a203140ff8b3f030903466028d0d19423484016811903b1031628f81a709a2074c0688017090a0314141825c81a3012c1a7851f033206840f78b3f0512037a025c4bf0af2147c0148065034e06640d081e103a6012c0aa814f1b4a1d240bf820509ea07cc070856901be13dc08680370b1a08ec12e85270bca034451e8911153a1f7c50340d181a21f3c13a861f0d92216440c8555110903460b889ef147e2844520859b0c32173c179404b80ca012c6d284bf034e06840cc817f03e6163428f819900ca012c6d281a102fe055c0928245040a1d2401485e5038a0054799828a809712fc0d084d103a6053402581010a3e0664032854d029a12fc01484d103a603442f281310a8210d429f850303fe08140e48271023504c625f80d10bf6147c26881d30262063a068c2bd0052147c068851b1c81034610281ef01a20432098c02900ca147c268853f03fe081408d80c701a104062b48e2707c60ed4255850b0a51012e0a684bf00ca068426881d3009615a471383e3076a0de42a688308097053403281d30262040402586d709a2170c01480650a3e069c12e81ff040a13d40c64101829a08ec025c54d0052019428f81a70332134402581011352037c0ff418b802e3a0a098c2c101d613440e983050a2212fc2828131029a00a4032851f034e062c0f982430dae13d410284f7031b2134086418b83a6)))) (q (q (ReplayFast.packedGroup 6 0x129404c80af0b16026404883511b1a0612057c091015d02667a5859300e901ce05e84f70116014c04c812100971ec427b80bf09d6137c048804b01ba38e403984d9025902fe2b68fb9033216b205ec09101160b747ec8799009a014c0098f03005210ea045c4a502d602fc0e981c70122398c2fc808b017a0d8c0a8416b817e071c0488ec50b5a06da05fcf99030a02fc504816b132d02fe25280bf02fe0dc205fc027094a3e640c28091002602fc05e8a0908c2398c1a885f909da2e320c2c0910421019619d80648303007472e84d501d6007a0bfc94700e905de16d8e5882e711440c3404f809e043c3154171853a01d20b7c3e11e9505ae20f804c828705a40a1816b042a3bca0b5c1a5183a0f5c5ee416989c2007a0b1c4d5009900c6018832882bb3acc0f3415789a2062c27c415390822e9c13041519d8a37a40fb405b88f2016c23d414f8a120a2a066c0cd0589053623c847b0bf23fa20a1c1a518a60f5c662413d827a26b4136813d142504de08c8db8818b000c062880e824b058408b403b8076314a08dc34913a503866e18db8819b0024163406d823e090a02ac1a51235009e5148027059a007406681c100460bac53480550d921ac436286cd0c360b944fc804d00da106a066c873004e008c0488138804f009c026408d803a050a013ca29004e256c0114027837a008c00e84f514ce187c01389f905a20c4436486cd0d8a1ac40368083023501b634c86f3004613d4533820514d205bc20c82b11e1a12a4529852b00da07143428dfb10e501b600e80cd15c20aac50b4027837a008c00e84f714d205bc16f8055095226f47c986c514a6009c4e04069870e37d2011c02300d2263400e803f009a2af40368f99145221cc16d8c0500a601ac17389f909e20524533801b070e029c52980c9059e2702036c03f0046007422f81251821008e5148069131a013403b88731f32004c53381c500da006c365872f00463e847e88433011901a600e8003029a01a4009887302a2294c0a7898d009a007403b85b90a76270429a87d509ce03840b589f91b4204dc256415180d20534133814f802606a4443414d8e7e01a44c68a69009a299c20c8a61029a12a4529414d84e6398c439406980a601a42fd85f914d2053401f804d08322984533898d0faa12a4529827310e60dc424c81c71fa2277c154414d8dda3e841c6804d06762a32034c6270835018616781fb00c201a2047c59f078a34ba044c2f900a5001e25a8161000e322200fc03f069a0244010834f040a0884111808f09ee022400f801d009a0c7c00189a31f260274094856506be0b7c035835314f604bc5444089840a022400e8b87063d04be0978eb082870e2400141418b4615da005c00b057e24ca09ec845135e09a4430402b902218fc1c3802a82730a742be41379d063d840f6413399963d6c6b54131820e04be3208e80825716a42c982e71e3d048e03a8350807b00c401e8be6823b13d40d14119807a0db2073c1b301cd006e30f833e8033006400d40fd82c202ea071c49d10c5025e04b813c81ab06d425b40bb841e37b2058ce5706863b72056c627023901c67588ebf0fc5013603888fd009a23ec00e8efd11c624040358e670baa3ac436387350d9a199c36281c3102a184c3b6802911ee23742e783bf12823cbc72285df0a9600cc6c085a1067100a604880d51cee053c0a98028809b0074480806b11c63ac43638735015a0134166807111fa184c05d81190af202c42ef40bb803a01ac47180bb00e223f407188f30f1a14ac54a40e389ee12a447b801d120201ac4718eb10d8a013403888fd0c2623fc5a7859904b622f4296833911b902ee04880bb08da23ca05dc06b1f32024402682cd1202007447182dd1d623f0436288bd044a009e34c8026815b12f400e890100d6114447a88e31d621b1422488f9014623dc026807111fa184c47f82dd169e166446e83390a5614b4479825b117901360358901009a16dc7cc8815017623e422480ac8177013407188f508aa2102056c01d1202238c75886c70e6a1b34333807111fa184c47c80ad017617342c781831b7e02dc1e540e3920201ac228801d11c601c447e861311ba173c37d83d706150136035804d120223fc2bd8451003a238c18580b18b9e2372026c06b12021db400e88f511c63ac436686c30162048c47984a901c611e423d85fb032e066c0268d9906fe0d4c19e8e8111f20de4196801d1202238c75886cd0d860d4c74088f911fe23dc2cc80710eda09242bc80fd0f8d038e03588f50162048c47984a911ee205400e890111c63ac436686c30cce039c21f845511f202b42c7816d1cfe22e40c18393016e0d6432c813a816301ac48088f511c6007475880e306e202c422a88f88247238c03888fd123a2052080c2cd023101ce19d812c80e301cc278807080e713c447188fb09ea004c40a801d05ba01cc47983851dfa1d4a039c8ff11f613d445688e31ec601cc4b482ed119a388c45e80eb008601b437b407180e2238a076c0770fa503ae27a80118022014a063c01d03f100461a480830982031c3138ba71b420b745a1819901d61c340b780111d6a129c0998595168903ae5a18117069e0d2404188e7025203440b08070818f0d2400984f5069e020c15c84c10a92167400e8f6308360cbc03289ab11f6067c60240838982) (q (ReplayFast.packedGroup 6 0x1344bf8121011227ac0a4809700ca028c03c81bb145a02044d88097011200740588a2700d202b4518408186020324035816d064e0cdc34e86b10101027e2548096813305b44f5830101121c1c1928e8101960d4c3ce8a2680cb025c013804d0952289c20f8a33011206ec090801d09e20654032404381d6010a04bc089145e025c0294033826a05640198324812f290c008819880cb0e540268065011201e41d68a3080cb18bc04c80ed1329012e080859305b900f61ca83b70b6e0dac6cc837d06f60374300853d0692019400f8b55059a39ec0a8855d009a0074025897f12c60ad401e8e0080970074188809f0096025c03e409f85fa007404f8a75133227340a580c9014d027e366866705fa007406a809714da26440a580a6812f163c45c812f01661204069408f918602f202fc4c700bd021624a80e28103099407a40338066025a03fc4f103cd01ee172810c80f30214044406784d604fa032c4bf00fd014625a8dbd071639f2027c75f05be17a201dce3702c900e608f877080330c0c06483228023047c177801109ea13c41768019053a018c106401989ea13c400882ed13b20d24706819b08fe019c27a811f09e20d2400882ed1c1a047406c8539065e063414289f30345004627a801109ce13d42788539003200fc27a8157008500c612a81f28047033c08c803a8043007401082050536047c14e8223043e05c41788023053a31446518cb117ce324431e8db280473bcc48d8022804300740104023980e33644c1844480430a7403a80230042047c14e8b8105360c346c4867d0db600fc0188ef303d2301c14e811f17020c346c4867d0db63bcc0f480071a6100c608f8bdb18e21d0463440218046008401f829b047604145f38c51053a32c40188ca30072324424387a7193d00e66518be700a20a74658875d1b6500c614e80d7020a04b40d2834902de019441d4023804600c414e8cb08063047c0118caf096215e401f8be705363144016823b193613fc010810500f2324403d80950152329c01c8cab006204542af83490172329201cc31717ce32440288c51005a13fc0e780b302de328c01c804e80f700fc0118be7020a008411d8c9b0536314403c8c9100a215e4016811f195e13fc0e780d7016606946518039062600c40408ca70142013e44e832b00d61b4c36f804f162601ec0da809f033a0e1c07c40819682128c0d580630da100c665183130af22f9c01c8c91023e32bc25884ff039e32ac2af80310d2a19c40f28739194e051c1fc89c08063328c5f386db006101e608f8caf09fe10fc16681e11d06121c6d2821b048a327c152868b1e9a1b0c35586a90e021a4439c822d0456329c21580950ce60e642168caa8047008401f829b0476035c082829d00460694047807917b6020405d408f92c602060b7806480f31ab40b7806505b2337c1058c0e80cb13040238e83090e369438c83b30a4a18040a082608047041414d803f053a008a01cc0bb056a0f7c4b140239de63e447798103023e2e0409b867d0cae0c3455d8161056a04ec24381131a1d008601f829b0476041400e8021004604b40d2809500ca0a7408f8b8100d602046088c1317b600e403c4081823e2e04017820b010231c403c8c6e81032e04047807919fa2c9c6a080811aa5023e6aa8cff1a86338c040c0f70e3901e66dc86750dbe01e42ed84491a022b746a240799b7219e43958d9f06d233e2032c11f195e32b45f38c9b18a2329c37f81cf005a0c5c035817d02f60a7465884b10bb61b8428e84270e4e1bac36f804f045e08b4589836b169614cc34f86bf018e042c17b4023811e0a741fd80268043007414d8021011e2d344c64021803a00fc14d823b023e008414e802317ce022c62840239702019460a8c1317f62f6c2ed8039004501965c0802f1b1219e4395808b18e20d2c0408c5e80430a6c00e804700f200fc6378cad18220e741478d1680270084032400f8026003a09ec0130279031600980c4834b004c1b9402b802600aa063c013018d0056010801480ff008403f409d8026027206fc01301bd036e00980da806f004c01b400b8026002a0d1c021116d06860108208833f004c44340e38042038a0ccc01310a9065e009884c832b004c0ea418f802624920c6c0210a8d05d601081748317004c3a14187802608620c2c0130f05060600982f881ff008407f417f8026267a0b5c02104c505460108b088273004c747412d80260cd2091c0131021041600988da81c3004c40740d780263cca060c013018102fe0098836817b004c42440af8026220204cc01310f50246009885e8113004c432407d802621fa025c01310ed00a6009808880430084009c04b012204e4009402381c21742009c04b053a0a6c009802900fa0fec0a18022805302442528fd1009600a414e829b05da026403a80af05762a3c4f08441024502be025802905da0a3c3eb80991ec500a600984a5009616dc14e8075051e0a6c014801d05c100a614e80750285004e009809900a61ca43c980290b1502660258f99053a1294048813905da0a3c0e38e63024617e426780911fa20c64165408b82c20132039cd191946085c603404b8026012c04580530bd201cc25280d7030201d2025c091020a012c04c833b0fce1f14302833b012200a40918eff06a90266025808b1ec5012e04584f70096) (ReplayFast.packedGroup 6 0x272a006c20500190046210804c801f270c25489be801b05a4026801d005a006405e81c112d6006c03b86cd0c9e01a44b580bd00ee006400e817705b6003417e806b137e12a402989c30042052c5e580e9014d003601680bd011a271a005c52b1b2d00260b4801700120a845aa8f1f00161574150801d0b6e000c14a80850f7a120c0c5813912c200a2005c017001213dc00e84df023e000c0a8800b04860a541198fd30fb5002e00b8151023e0104150865116aa061a004c4f7003a000c2d487da8007007c27b800d023e0d24260834f044a009402f800b1de201ec0048243011200c4119802b0092048c2c681a1000609d40c94009869e007c005807b001a08940f883491de2009415084f700be138c26080b3008e08ec096894702ea2b14221800900960294050880d018608fa004c00d003e13dc1a48117001235847b18a37001d002e006834f004a0a8414b801f09ee017c112811f06921304049800b0486011c0968947002a036c01a80d1001201f4008804308e60d7201ac04b029a00aa005c025054200341a78093003e089427b811f06921304113823b0156022402580350016058a012c00d069e007c27b811f0692130403a8089004a047c12180ab0096014a012c11f048608940128035969e005c14a83ef029900960558227004a014c005c0370056009c0f7804300ba002c04b81350221009601b80ab044e0784001802b03de3ad40c9808f0d8a1a6401a806c803f00341a7801f003a058c08f82a100ea090a00fc00d010613041a7800d010e265c01c84cd0476047c044803f05ae02a400bc01d02c5003602984c1001a026414e811f06920d3c14d8075178a090c00f801701e603c45e78bd717922f1c5ea84b1040e132402b889503ba2f441228f66802f004c41984b1004a005c03f8331007900960778361185a2594619401f869e0d2408f829d0982003404c829b00ea090c055801d00260184012801700fe0cc400f4025809a336c04e80fd1b9630b2006c00d076e00742db829d023e0d241a7829b00ea0a3c0588bc5009a0c1c02c816110820d2c62883e1123e3d02006c4c115a2009414783491de2047c27b801d002616dc14e834f05ce01d412180b501723694006870c817300746ce809d00fd02d66168c29187e0abc61a409d809a03f40b0800518a101fe5e58c0917e21b8c6054025823e007400984df0b8e0a741a4834f01720a6c727807504862f14147809d00fe02d404a860101fe1efc00b8cdb0176177433a867d0c8a00946e08c34804b07443158025070102ee1b285a48173047c1a484c11b0602c6055824280fb059c092406180c201f201ac24d15c2093c064852d006902be04680be815b03941928159021e0c6a054c29b0ae102864fb82d30471027e06b8144801f003c0cf404f8b7634ca025c04f02fd00f65ed8c1117ce00f45e540118022012a027c011009d00a60088028813b00440ae400f8022003a04cc01115a5025e008813c81270044062409180222652015c0110055023e0088092811300440a7400b8022002a043c0110a1101e6008819680db004404740618022262202ec011031d016e008818480b300440c04049802218fa021c01101c100fe0088e408073004427c4035802202ba016c0111391007e60a85db1821005e6048bdb17e230540438c0e80270044009801f1825004e0098d31005a0edc65780171632349200bc29b002d00b60098d31004e0f4c6aa829d1a4a059c0264013802e1304730801100060d246a880130236210402d809c80270d2400b84c10212004400184751a76005c0248d4f07720ffc0168181002629ba016c011152223247d04017802e32bc016829d1aaa34c47d18c70805b32bc63881691826058400880351aa231c400b829d1aaa2e042608169182600b42228ce307ae2b4c2db83cb1a9e0f8447a4035802231c400b829d1aaa2e042608169182610fc1ee8059088a000c1028ce31c82054c0c082e700c1005e0b48c71182634940af804c802313d401f8019003a005c166801100ba13d402681bd00da00d4113806b06121b1435c8ef900ee01f47568090806b017408f85491826302c5f384fd006a146200bc4e101d6010c27a801703d90046008803900bb1384010888280a302a4060404b9ec639dc0c0403d8bb60f740284019809a01ac0448019144e032c02e8a2b029601944bf8077003a00fc55e803d180a01e40258021179501e6044806512fe01dc00e8019144e06ec02e8069146213c4094404b8376192c324865d064a05e42f3403d80ca017451580970096018a00cc08900ca06ec02e8a2b012e004420c8a330c4a210421f8da100d6066c00c853d00a6104c0138455007a19846ee806c8033025c044805d1456019420c8a3300d621040a581bb16160d4c03c802708aa28d4516816d1d021c3c00c89b1010304ac058407980ba231a032c4f700ba04a2031c413004d01760268063004e017403c406380ca025c6d683911d6a0ccc2548a2700d602240518a2d146a19a438586f11bf628c45d380ad09ea0f8c1f0806308190176032809700ba04ac013405d80ca013403580e702aa04d402e8a0f04fa3f1c51a406580ca13d404f819500a501e620f8a3280cb27ac04b808912fe01940518a2d009a04840dd8149010226c403c86490d7228d4516806b0132089c7568a0e80f3))) (q (q (ReplayFast.packedGroup 4 0x312c6208c39188e16ec0b3805d012e36ec17185d700cd006600a807d0099005614d8205053a01540b48003002a007460340158116000c00e8c68800f000c14a8297000d00467058012800f0a3c7ad800f023e001a007c16900e6085410980d0800f05a4011801d180e31a40098ef3000d002e4cc8091003201340058011017e003c035801500b60df4778835306762104098898f132211540314015803201340de801d017e01ac3ca8791012239bc36686670d8a004417e80151bbe006c03780e50066390c4be401b803201340de800b003a02fc0488e6f0d9a193c00780fb00d206444c580711082009c22a8080802b002c25e800e80232664035800b001e047c00680bf0122006402681bd003a39bc3668667019218940088479087e11544c8818302b60c82008c01d012202fc0068019009a06f473786c50d32383c11386cd0cce009c5808172801702fc4cc804d0032265c04882fb0d961cbc13a801100b6002c4c54011801e12a45c6400f812202bc4c9400d801e0034032896a801f01344e680150022271c0de802d0c3e0bf400680bd04ea007c0358107089205b4098858f0d9a1b141288317013602dc327801b0f3e02b420c8069001d007e4e2801f0146006c20c89c2803f270400a841f1395006e4e58015801a13dc4b540118022) (ReplayFast.packedGroup 3 0xc112800101a20814003802303b22d3c33e8db703de1b6c03c8011180d001600e8001040a05a401d4001823e00140178015040a004c0ec80030cfa18ec4898d5b02ce00040798132800b000c0178205191219e4350867d0db619d43758019000a011411d800d048a030404a8f050e8233dc02980f3024d003600a8169000a0894268823b003201141508003005e0814644867b0e5a19f436d84b5000e014408284ef040605ac04f80cd076e0ca400e8d331a1e013c79e4005802a05a4112800503de00245a780de800b090c7b3822700320a840018205122600340028052801b00340178205191219e439584b5002a)) (q (ReplayFast.packedGroup 2 0x740008005001a002c3d3800880030004651400d80023142005c001193d00260008be6800f000465040059962000608f8001001600140018f5b001d001600e829b0026001c010829d00060012003c00100150016003816902862aec0c48d0f1872260c1cb4001823e000c00082a10009000600a81690012) (ReplayFast.packedGroup 1 0x2d2007400782a1001e0034001811f05e2001c0048001000a16ec77083d30db21cb479e82950015003e00b800d82d20a6c14e8003051e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22351 : (runProg 6 (evenMask 217) (s22351,get4 s22351 0) p22351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4698,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R (R Z5623 u38 38) u102 102),Z967,Z967⟩,⟨Z2229,Z6789,Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z166 u36 36),Z4880,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1259 u26 26),(R (R Z5812 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2509 49),Z7136,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3498⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7410 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩,⟨⟨(R Z692 u30 30),(R Z5261 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2029,Z6454,Z2029,Z2029⟩,(R Z2988 u26 26),(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4749 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1006 116),(R Z5685 u93 93),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u44 Z2261 44),(R Z6865 u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z4918 u76 76) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5858,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2533 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3547⟩,⟨⟨(R u65 Z441 65),(R Z5052 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2783 86),(R Z7506 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3765⟩,⟨⟨(R u79 Z747 79),Z5294,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2115,Z6587,Z2115,Z2115⟩,(R u63 Z3037 63),(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4781,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5737 u96 96) u126 126),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2349,Z6972,Z2349,Z2349⟩,Z3375⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4960 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1387,Z5982,Z1387,Z1387⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z7250 u82 82) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3596⟩,⟨⟨(R u90 Z495 90),(R (R Z5144 u78 78) u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u100 Z1799 100),Z6242,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2849 127),(R Z7542 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨(R u15 Z766 15),(R (R Z5474 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2141,Z6700,Z2141,Z2141⟩,(R u116 Z3106 116),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4846 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R (R Z5796 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2401,Z7070,Z2401,Z2401⟩,Z3451⟩,⟨⟨Z349,(R (R (R Z5001 u76 76) u93 93) u126 126),Z349,Z349⟩,⟨Z1414,Z6054,Z1414,Z1414⟩,⟨(R u116 Z2682 116),(R Z7316 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3644⟩,⟨⟨(R u44 Z580 44),(R Z5179 u78 78),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1918 u102 102),(R Z6354 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R Z7669 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨Z917,Z5506,Z917,Z917⟩,⟨Z2167,Z6744,Z2167,Z2167⟩,(R Z3201 u30 30),(R (R Z4606 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,Z5648,Z972,Z972⟩,⟨(R Z2238 u108 108),(R Z6797 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u100 Z177 100),Z4891,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u90 Z1271 90),(R (R (R Z5816 u38 38) u102 102) u126 126),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2514 49),Z7159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3510⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5034 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1627 u30 30),Z6155,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2733 113),Z7453,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3735⟩,⟨⟨(R Z697 u30 30),(R Z5266 u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2050,Z6538,Z2050,Z2050⟩,Z2994,(R (R (R Z4156 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1037,Z1037⟩,⟨Z2318,(R Z6887 u88 88),Z2318,Z2318⟩,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u65 Z227 65),(R Z4924 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,Z5869,Z1345,Z1345⟩,⟨(R u113 Z2537 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3557⟩,⟨⟨(R u65 Z450 65),(R (R Z5056 u76 76) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1736 u36 36),(R (R Z6206 u82 82) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2811 63),(R Z7522 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3811⟩,⟨⟨(R u79 Z752 79),Z5307,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2122,Z6614,Z2122,Z2122⟩,(R u127 Z3051 127),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4804 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1135,(R Z5747 u96 96),Z1135,Z1135⟩,⟨Z2358,(R Z6994 u104 104),Z2358,Z2358⟩,Z3392⟩,⟨⟨(R u15 Z308 15),(R (R Z4979 u76 76) u93 93),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z5999,Z1392,Z1392⟩,⟨(R u49 Z2610 49),(R (R Z7274 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6262,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2859,(R (R Z7548 u88 88) u104 104),Z2859,Z2859⟩,Z3875⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z5478 u38 38) u102 102),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2145,Z6715,Z2145,Z2145⟩,(R Z3120 u108 108),(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4853 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R (R Z5800 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7085 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨Z357,(R (R Z5006 u76 76) u96 96),Z357,Z357⟩,⟨Z1429,Z6088,Z1429,Z1429⟩,⟨(R u116 Z2686 116),Z7335,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3661⟩,⟨⟨Z586,(R Z5211 u96 96),Z586,Z586⟩,⟨Z1923,(R (R Z6374 u88 88) u104 104),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z7750 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z938,(R Z5596 u93 93),Z938,Z938⟩,⟨Z2171,(R Z6752 u82 82),Z2171,Z2171⟩,(R u63 Z3235 63),(R (R Z4614 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4738 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R (R Z5656 u93 93) u96 96),Z978,Z978⟩,⟨(R u44 Z2245 44),(R Z6802 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u100 Z186 100),Z4901,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u90 Z1317 90),Z5839,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2525 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3521⟩,⟨⟨(R u1 Z411 1),(R Z5039 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1631,Z6166,Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z7492 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩,⟨⟨(R u15 Z732 15),(R (R Z5280 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,Z6555,Z2083,Z2083⟩,(R u90 Z3006 90),(R (R Z4217 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4766 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2328,(R (R Z6910 u82 82) u104 104),Z2328,Z2328⟩,Z3320⟩,⟨⟨Z244,(R Z4931 u76 76),Z244,Z244⟩,⟨Z1364,Z5954,Z1364,Z1364⟩,⟨(R u49 Z2546 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨Z460,(R Z5095 u78 78),Z460,Z460⟩,⟨(R Z1763 u102 102),(R Z6218 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2824 63),(R Z7529 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3830⟩,⟨⟨Z758,(R (R (R Z5455 u38 38) u96 96) u102 102),Z758,Z758⟩,⟨Z2133,(R Z6638 u104 104),Z2133,Z2133⟩,(R u127 Z3062 127),Z4454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R (R Z5752 u96 96) u126 126),Z1153,Z1153⟩,⟨Z2367,(R (R Z7039 u82 82) u88 88),Z2367,Z2367⟩,Z3399⟩,⟨⟨(R u79 Z331 79),(R Z4984 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,Z6023,Z1400,Z1400⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7288 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3620⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6280,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2881 u52 52),(R Z7562 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5491,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2149 44),Z6723,(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3140 63),(R (R Z4590 u38 38) u102 102)⟩⟩,⟨⟨⟨Z147,(R (R Z4868 u38 38) u102 102),Z147,Z147⟩,⟨Z1200,(R (R Z5804 u38 38) u102 102),Z1200,Z1200⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7093 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3465⟩,⟨⟨Z369,(R (R (R Z5011 u76 76) u96 96) u126 126),Z369,Z369⟩,⟨Z1465,(R Z6103 u82 82),Z1465,Z1465⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z7379 u104 104),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3684⟩,⟨⟨(R u15 Z634 15),Z5218,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2015,(R Z6387 u88 88),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z7758,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨Z949,(R Z5604 u96 96),Z949,Z949⟩,⟨Z2182,(R Z6765 u88 88),Z2182,Z2182⟩,(R u63 Z3241 63),(R (R (R Z4620 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4744 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,(R (R (R Z5674 u38 38) u93 93) u102 102),Z987,Z987⟩,⟨(R u44 Z2252 44),(R Z6822 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1324 90),Z5847,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2529 113),(R Z7184 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨(R u1 Z426 1),(R Z5045 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6179 u82 82) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7502 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5284 u38 38) u102 102) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2108,Z6566,Z2108,Z2108⟩,(R u63 Z3024 63),Z4238⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u93 93),(R Z5732 u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2344,(R Z6949 u88 88),Z2344,Z2344⟩,Z3352⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4953 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1375,(R Z5963 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2550 49),(R (R Z7231 u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3589⟩,⟨⟨(R Z482 u26 26),(R Z5125 u78 78),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1789 u36 36),(R Z6230 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),(R Z7535 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩,⟨⟨(R u15 Z762 15),(R Z5461 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z2137 44),Z6670,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u44 Z3074 44),(R Z4490 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1176 u88 88),(R (R Z5792 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z7049 u82 82),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,Z3420⟩,⟨⟨(R u79 Z341 79),(R (R Z4990 u76 76) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R Z6034 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2636 113),(R Z7310 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨Z567,(R Z5166 u78 78),Z567,Z567⟩,⟨(R Z1894 u38 38),Z6334,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2896 116),Z7646,(R u116 Z2896 116),(R u116 Z2896 116)⟩,(R Z3927 u93 93)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5496,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2153,(R Z6731 u82 82),Z2153,Z2153⟩,Z3188,(R (R Z4598 u38 38) u102 102)⟩⟩,⟨⟨⟨Z162,(R (R Z4872 u38 38) u102 102),Z162,Z162⟩,⟨(R Z1204 u22 22),(R (R Z5808 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2501 u104 104) u108 108),Z7112,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3491⟩,⟨⟨Z377,(R (R (R Z5024 u38 38) u76 76) u102 102),Z377,Z377⟩,⟨(R Z1471 u30 30),(R Z6115 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2695 116),(R Z7403 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3691⟩,⟨⟨Z676,(R (R Z5238 u38 38) u102 102),Z676,Z676⟩,⟨(R Z2024 u104 104),(R Z6398 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z7829 u104 104),Z2965,Z2965⟩,(R Z4106 u76 76)⟩,⟨⟨Z961,(R (R Z5618 u38 38) u102 102),Z961,Z961⟩,⟨(R Z2186 u108 108),Z6775,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3249 127),Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R (R Z5624 u38 38) u102 102) u126 126),Z969,Z969⟩,⟨Z2230,(R Z6793 u88 88),Z2230,Z2230⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z167 u36 36),Z4886,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1260 u26 26),(R (R (R Z5813 u38 38) u102 102) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2510 49),Z7144,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3500⟩,⟨⟨(R Z401 u104 104),(R Z5030 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6138,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z7424,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3706⟩,⟨⟨(R Z694 u30 30),(R Z5262 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2038,Z6470,Z2038,Z2038⟩,(R Z2989 u26 26),(R (R Z4142 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4750 u76 76) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1016 116),(R Z5694 u93 93),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6879,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4919 u76 76) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5859 u126 126),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2534 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3550⟩,⟨⟨(R u65 Z446 65),(R (R Z5053 u76 76) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6198 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u86 Z2792 86),(R Z7508 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3773⟩,⟨⟨(R u79 Z748 79),Z5296,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2116,Z6588,Z2116,Z2116⟩,(R u127 Z3045 127),(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5739 u96 96),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2351,(R Z6975 u104 104),Z2351,Z2351⟩,Z3376⟩,⟨⟨Z300,(R Z4962 u76 76),Z300,Z300⟩,⟨Z1388,Z5983,Z1388,Z1388⟩,⟨(R u113 Z2572 113),(R Z7255 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3613⟩,⟨⟨(R u90 Z505 90),(R (R Z5145 u78 78) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u100 Z1800 100),Z6246,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2850 127),(R Z7544 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨(R u15 Z767 15),(R (R Z5475 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2142,Z6710,Z2142,Z2142⟩,(R u116 Z3108 116),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4847 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R (R Z5797 u38 38) u102 102),Z1187,Z1187⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7074,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3452⟩,⟨⟨Z353,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z353,Z353⟩,⟨(R Z1420 u26 26),Z6062,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7318 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3645⟩,⟨⟨(R u44 Z581 44),(R Z5187 u78 78),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1919 u102 102),(R Z6362 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R Z7672 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4054 u76 76)⟩,⟨⟨Z922,(R Z5507 u126 126),Z922,Z922⟩,⟨Z2168,Z6747,Z2168,Z2168⟩,(R Z3202 u30 30),(R (R Z4608 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4733 u76 76) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5650,Z973,Z973⟩,⟨(R Z2240 u108 108),(R Z6798 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z179,Z4892,Z179,Z179⟩,⟨Z1277,Z5817,Z1277,Z1277⟩,⟨(R u49 Z2515 49),Z7162,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3514⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5035 u76 76) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1628 u30 30),Z6156,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2738 113),Z7462,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3738⟩,⟨⟨(R u15 Z726 15),(R (R Z5277 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6539,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u90 Z2995 90),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4760 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2319,(R Z6894 u104 104),Z2319,Z2319⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R Z4926 u76 76) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5872 u126 126),Z1355,Z1355⟩,⟨(R u113 Z2538 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3560⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5064 u38 38) u78 78) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1737 u38 38),(R (R Z6207 u82 82) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2814 63),(R Z7523 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩,⟨⟨(R u79 Z754 79),Z5308,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,Z6616,Z2125,Z2125⟩,(R u127 Z3056 127),(R (R Z4434 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4806,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1136,(R Z5748 u96 96),Z1136,Z1136⟩,⟨Z2360,Z7000,Z2360,Z2360⟩,Z3394⟩,⟨⟨(R u15 Z309 15),(R (R Z4980 u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z6007,Z1393,Z1393⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7276 u82 82) u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3617⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5158 u38 38) u78 78) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1848 100),(R Z6266 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2862,(R (R Z7550 u88 88) u104 104),Z2862,Z2862⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5479 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,(R Z6717 u88 88),Z2146,Z2146⟩,Z3124,(R Z4538 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4855 u96 96),Z139,Z139⟩,⟨Z1191,(R (R (R Z5801 u38 38) u102 102) u126 126),Z1191,Z1191⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7088 u88 88) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨Z359,(R (R Z5008 u76 76) u96 96),Z359,Z359⟩,⟨(R u90 Z1435 90),Z6095,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7336 u104 104),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3663⟩,⟨⟨(R u15 Z621 15),(R (R Z5213 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1977,(R (R Z6375 u88 88) u104 104),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7752 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩,⟨⟨Z939,(R (R (R Z5599 u38 38) u96 96) u102 102),Z939,Z939⟩,⟨Z2172,(R Z6754 u82 82),Z2172,Z2172⟩,(R u63 Z3237 63),(R (R Z4615 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4740 u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R (R Z5660 u93 93) u96 96),Z981,Z981⟩,⟨(R u44 Z2246 44),(R Z6804 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z188 u76 76),(R Z4903 u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1318 90),Z5840,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2526 113),(R Z7176 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3522⟩,⟨⟨(R u1 Z414 1),(R Z5040 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6170 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩,⟨⟨(R u15 Z734 15),(R (R Z5281 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2096,Z6556,Z2096,Z2096⟩,(R u90 Z3007 90),(R (R Z4218 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2338,(R Z6918 u88 88),Z2338,Z2338⟩,Z3324⟩,⟨⟨Z247,(R Z4933 u76 76),Z247,Z247⟩,⟨Z1366,Z5958,Z1366,Z1366⟩,⟨(R u49 Z2547 49),(R Z7228 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3578⟩,⟨⟨Z470,(R Z5099 u78 78),Z470,Z470⟩,⟨Z1765,(R Z6220 u82 82),Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z7530 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3832⟩,⟨⟨(R u15 Z759 15),(R Z5457 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2134,(R Z6640 u104 104),Z2134,Z2134⟩,(R u127 Z3063 127),Z4458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z5789 u38 38) u102 102),Z1154,Z1154⟩,⟨(R Z2369 u38 38),(R Z7043 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3412⟩,⟨⟨(R u79 Z334 79),(R Z4987 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,Z6026,Z1401,Z1401⟩,⟨(R u113 Z2632 113),(R Z7292 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨Z2883,(R Z7563 u88 88),Z2883,Z2883⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5492,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2150 44),Z6727,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3162 127),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨Z153,(R (R Z4869 u38 38) u102 102),Z153,Z153⟩,⟨Z1201,(R (R Z5805 u38 38) u102 102),Z1201,Z1201⟩,⟨Z2454,(R Z7094 u88 88),Z2454,Z2454⟩,Z3467⟩,⟨⟨Z372,(R (R (R Z5021 u38 38) u76 76) u102 102),Z372,Z372⟩,⟨(R Z1468 u30 30),Z6106,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u116 Z2691 116),Z7393,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3686⟩,⟨⟨(R u79 Z657 79),Z5219,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2016,(R Z6388 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z7764,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4096 u76 76)⟩,⟨⟨Z950,(R Z5605 u96 96),Z950,Z950⟩,⟨(R Z2183 u108 108),Z6767,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3242 63),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4745 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z992 u52 52),(R (R (R Z5676 u38 38) u93 93) u102 102),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u44 Z2254 44),Z6825,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z4913 u76 76) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5848,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2530 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3538⟩,⟨⟨(R u65 Z434 65),(R Z5047 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6182 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7503 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u79 Z744 79),Z5288,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2110,Z6567,Z2110,Z2110⟩,(R u63 Z3025 63),Z4242⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4777,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5734 u96 96),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2345,(R (R Z6952 u88 88) u104 104),Z2345,Z2345⟩,Z3357⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4955 u76 76) u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1376,Z5966,Z1376,Z1376⟩,⟨(R u49 Z2551 49),(R Z7234 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3591⟩,⟨⟨(R Z483 u26 26),(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u100 Z1796 100),(R Z6231 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2841 127),(R Z7537 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩,⟨⟨(R u15 Z763 15),(R Z5462 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2138 44),Z6694,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u44 Z3087 44),(R Z4502 u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4836,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1177 u88 88),(R (R Z5793 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z7052 u82 82),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3432⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4991 u76 76) u93 93) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1411,(R Z6035 u82 82),Z1411,Z1411⟩,⟨(R u116 Z2678 116),(R Z7311 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3639⟩,⟨⟨(R u44 Z569 44),(R Z5168 u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1896 u38 38),Z6336,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7650,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R (R Z3939 u38 38) u102 102)⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5497,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2154,(R Z6734 u88 88),Z2154,Z2154⟩,Z3194,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4873 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1205 u22 22),(R (R Z5809 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7130 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3493⟩,⟨⟨Z378,(R (R (R Z5025 u38 38) u76 76) u102 102),Z378,Z378⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨Z2700,(R (R Z7404 u88 88) u104 104),Z2700,Z2700⟩,Z3696⟩,⟨⟨Z678,Z5245,Z678,Z678⟩,⟨(R Z2025 u104 104),(R Z6399 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,(R Z7832 u104 104),Z2977,Z2977⟩,(R Z4108 u76 76)⟩,⟨⟨Z964,(R (R Z5619 u38 38) u102 102),Z964,Z964⟩,⟨(R Z2188 u108 108),(R Z6779 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3250 127),Z4678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4714,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5630,Z970,Z970⟩,⟨(R Z2236 u108 108),(R Z6794 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z173,Z4887,Z173,Z173⟩,⟨(R u90 Z1264 90),(R (R Z5814 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2511 49),(R Z7154 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3505⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5032 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6146,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7427 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3725⟩,⟨⟨(R Z695 u30 30),(R Z5264 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2039,Z6478,Z2039,Z2039⟩,(R Z2990 u26 26),(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4753 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5705 u93 93),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2295,Z6880,Z2295,Z2295⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,Z5860,Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R u65 Z447 65),(R Z5054 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6202 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7510 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3774⟩,⟨⟨(R u79 Z749 79),Z5299,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2119,Z6595,Z2119,Z2119⟩,(R u127 Z3049 127),Z4362⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4801 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5740 u96 96),Z1129,Z1129⟩,⟨Z2352,Z6981,Z2352,Z2352⟩,Z3378⟩,⟨⟨(R u15 Z302 15),(R Z4963 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1389,Z5990,Z1389,Z1389⟩,⟨(R u113 Z2573 113),(R Z7256 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3614⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5146 u78 78) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1808,Z6254,Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z7545 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨(R u15 Z768 15),(R (R Z5476 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2143,Z6713,Z2143,Z2143⟩,(R u116 Z3112 116),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1188,(R (R Z5798 u38 38) u102 102),Z1188,Z1188⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7082 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3454⟩,⟨⟨Z354,(R (R Z5004 u76 76) u96 96),Z354,Z354⟩,⟨(R u90 Z1422 90),Z6063,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u116 Z2684 116),(R Z7319 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3647⟩,⟨⟨(R u44 Z584 44),(R Z5190 u78 78),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1920 u102 102),(R Z6363 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z7677,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4070 u76 76)⟩,⟨⟨Z924,(R (R Z5587 u93 93) u96 96),Z924,Z924⟩,⟨Z2169,(R Z6748 u82 82),Z2169,Z2169⟩,(R Z3203 u30 30),(R (R Z4610 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4734 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z975,(R Z5652 u126 126),Z975,Z975⟩,⟨Z2241,(R (R Z6799 u88 88) u104 104),Z2241,Z2241⟩,(R u127 Z3263 127)⟩,⟨⟨(R u100 Z180 100),Z4898,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1287 u93 93),Z5826,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u49 Z2518 49),Z7169,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩,⟨⟨Z406,(R Z5036 u76 76),Z406,Z406⟩,⟨(R Z1629 u30 30),Z6162,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2739 113),(R Z7489 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3739⟩,⟨⟨(R u15 Z728 15),(R (R Z5278 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6546,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u90 Z3001 90),Z4194⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4764 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2326,(R (R Z6903 u82 82) u88 88),Z2326,Z2326⟩,Z3318⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,(R Z5887 u82 82),Z1356,Z1356⟩,⟨(R u113 Z2540 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3561⟩,⟨⟨Z455,(R (R Z5091 u78 78) u96 96),Z455,Z455⟩,⟨(R u100 Z1752 100),(R Z6210 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2815 63),(R (R Z7524 u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u79 Z755 79),(R (R Z5443 u93 93) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2128,Z6623,Z2128,Z2128⟩,(R u127 Z3057 127),(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,Z4807,Z88,Z88⟩,⟨Z1150,(R Z5750 u96 96),Z1150,Z1150⟩,⟨Z2361,(R Z7018 u104 104),Z2361,Z2361⟩,Z3395⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,Z6015,Z1394,Z1394⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7277 u82 82) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3618⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5159 u38 38) u78 78) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6270,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2869,(R (R Z7551 u88 88) u104 104),Z2869,Z2869⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5480 u38 38) u102 102) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2147 44),Z6719,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3127 63),(R Z4542 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4856 u96 96),Z141,Z141⟩,⟨Z1192,(R (R Z5802 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7089 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3463⟩,⟨⟨Z365,(R (R Z5009 u76 76) u96 96),Z365,Z365⟩,⟨(R (R Z1445 u76 76) u96 96),Z6098,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u116 Z2688 116),Z7341,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3665⟩,⟨⟨(R u15 Z622 15),Z5215,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1978,(R Z6378 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z7753 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨Z940,(R Z5600 u96 96),Z940,Z940⟩,⟨Z2179,(R (R Z6757 u82 82) u104 104),Z2179,Z2179⟩,(R u63 Z3238 63),(R (R Z4616 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z5661 u93 93) u96 96),Z982,Z982⟩,⟨(R u44 Z2248 44),(R Z6805 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3267 63)⟩,⟨⟨Z194,(R (R Z4908 u76 76) u78 78),Z194,Z194⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5841,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2527 113),(R Z7178 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨(R u1 Z415 1),(R Z5043 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6174 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R Z7495 u88 88),Z2750,Z2750⟩,Z3758⟩,⟨⟨(R u15 Z741 15),(R (R Z5282 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2104,Z6562,Z2104,Z2104⟩,(R Z3012 u126 126),(R (R Z4219 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4773 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1059 86),(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2339,(R Z6946 u88 88),Z2339,Z2339⟩,Z3325⟩,⟨⟨Z249,(R Z4934 u76 76),Z249,Z249⟩,⟨Z1369,Z5959,Z1369,Z1369⟩,⟨(R u49 Z2548 49),(R Z7229 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3582⟩,⟨⟨Z472,(R (R Z5116 u78 78) u96 96),Z472,Z472⟩,⟨(R Z1787 u36 36),(R Z6226 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R (R Z7532 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨(R u15 Z760 15),(R Z5458 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,Z6660,Z2135,Z2135⟩,Z3068,(R (R Z4470 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4827 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z5790 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2375,(R (R Z7046 u82 82) u104 104),Z2375,Z2375⟩,Z3417⟩,⟨⟨(R u79 Z335 79),(R Z4988 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1402,Z6027,Z1402,Z1402⟩,⟨(R u113 Z2633 113),(R Z7307 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1892 u38 38),Z6290,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2884 u52 52),(R Z7566 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5493 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2151 44),Z6729,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3164 127),(R (R Z4594 u38 38) u102 102)⟩⟩,⟨⟨⟨Z155,(R (R Z4870 u38 38) u102 102),Z155,Z155⟩,⟨Z1202,(R (R (R Z5806 u38 38) u102 102) u126 126),Z1202,Z1202⟩,⟨(R u44 Z2465 44),Z7108,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3488⟩,⟨⟨Z374,(R (R (R Z5022 u38 38) u76 76) u102 102),Z374,Z374⟩,⟨(R Z1469 u30 30),Z6110,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z7399 u88 88),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3689⟩,⟨⟨(R u79 Z659 79),Z5220,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2019,(R Z6394 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z7765,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4098 u76 76)⟩,⟨⟨Z951,(R Z5606 u96 96),Z951,Z951⟩,⟨(R Z2184 u108 108),Z6769,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3247 63),Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4747 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u52 52),(R (R (R Z5677 u38 38) u93 93) u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u44 Z2255 44),Z6847,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z206 1),(R (R Z4916 u76 76) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5850,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2531 113),(R Z7194 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3540⟩,⟨⟨(R u65 Z437 65),(R (R Z5050 u76 76) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6186 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7504 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3763⟩,⟨⟨(R u79 Z745 79),Z5289,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2112,Z6571,Z2112,Z2112⟩,(R u63 Z3031 63),(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5735 u96 96),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2347,(R Z6955 u88 88),Z2347,Z2347⟩,Z3372⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1381,(R Z5973 u88 88),Z1381,Z1381⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7236 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3593⟩,⟨⟨(R Z484 u26 26),(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u100 Z1797 100),Z6234,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2846 127),(R Z7538 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨(R u15 Z764 15),(R (R Z5463 u96 96) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2139 44),Z6696,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R Z3093 u52 52),(R Z4506 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4838 u93 93) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1179 u88 88),(R (R Z5794 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z7054 u88 88),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3434⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,Z6038,Z1412,Z1412⟩,⟨(R u116 (R u100 Z2679 100) 116),(R (R Z7313 u88 88) u104 104),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3641⟩,⟨⟨(R u44 Z575 44),(R Z5169 u78 78),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1911,Z6343,Z1911,Z1911⟩,⟨Z2912,Z7651,Z2912,Z2912⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R Z887 u22 22),Z5503,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2155,Z6738,Z2155,Z2155⟩,(R Z3199 u30 30),(R (R Z4602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4874 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1235,(R (R (R Z5810 u38 38) u102 102) u126 126),Z1235,Z1235⟩,⟨(R Z2504 u104 104),Z7131,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3495⟩,⟨⟨Z380,(R (R (R Z5026 u38 38) u76 76) u102 102),Z380,Z380⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6122,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7407 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩,⟨⟨Z684,(R (R (R Z5249 u38 38) u93 93) u102 102),Z684,Z684⟩,⟨(R Z2027 u104 104),Z6410,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2982,Z7839,Z2982,Z2982⟩,(R Z4110 u76 76)⟩,⟨⟨Z965,(R (R Z5621 u38 38) u102 102),Z965,Z965⟩,⟨Z2189,Z6781,Z2189,Z2189⟩,(R u127 Z3252 127),Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z5635,Z971,Z971⟩,⟨(R Z2237 u108 108),(R Z6796 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u100 Z174 100),Z4890,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 Z1265 90),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2512 49),(R Z7157 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3508⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5033 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6147,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),Z7433,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3733⟩,⟨⟨(R Z696 u30 30),(R Z5265 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2040,Z6534,Z2040,Z2040⟩,(R Z2991 u26 26),(R (R (R Z4154 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4757 u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1023,Z1023⟩,⟨Z2303,(R Z6884 u82 82),Z2303,Z2303⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z226 65),(R Z4922 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,Z5864,Z1343,Z1343⟩,⟨(R u113 Z2536 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3555⟩,⟨⟨(R u65 Z449 65),(R (R Z5055 u76 76) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6203 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2806,(R Z7511 u88 88),Z2806,Z2806⟩,Z3810⟩,⟨⟨(R u79 Z751 79),Z5301,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2121,Z6599,Z2121,Z2121⟩,(R u127 Z3050 127),(R Z4422 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4802 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,(R Z5741 u96 96),Z1130,Z1130⟩,⟨Z2355,Z6993,Z2355,Z2355⟩,Z3380⟩,⟨⟨(R u15 Z305 15),(R Z4964 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1390,Z5991,Z1390,Z1390⟩,⟨(R u113 Z2575 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3615⟩,⟨⟨Z512,(R (R (R Z5147 u78 78) u96 96) u126 126),Z512,Z512⟩,⟨Z1817,Z6258,Z1817,Z1817⟩,⟨Z2855,(R (R Z7546 u88 88) u104 104),Z2855,Z2855⟩,Z3874⟩,⟨⟨(R u79 Z793 79),(R (R Z5477 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2144,(R Z6714 u82 82),Z2144,Z2144⟩,(R u116 Z3115 116),(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4852 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1189,(R (R Z5799 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7083 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨Z356,(R (R Z5005 u76 76) u96 96),Z356,Z356⟩,⟨(R u90 Z1424 90),Z6078,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z7333,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3649⟩,⟨⟨(R u44 Z585 44),Z5209,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1922 u102 102),(R (R Z6373 u88 88) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7748 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4074 u76 76) u93 93)⟩,⟨⟨Z937,(R (R (R Z5589 u38 38) u93 93) u102 102),Z937,Z937⟩,⟨Z2170,(R (R Z6750 u82 82) u88 88),Z2170,Z2170⟩,(R u63 Z3232 63),(R (R Z4612 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4736 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),Z976,Z976⟩,⟨(R u44 Z2243 44),(R Z6800 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3264⟩,⟨⟨(R u100 Z183 100),Z4899,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5827 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2524 49),Z7172,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3519⟩,⟨⟨(R u1 Z408 1),(R Z5038 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1630 u30 30),Z6163,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2743 113),(R Z7491 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3741⟩,⟨⟨(R u15 Z730 15),(R (R Z5279 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6547,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3005,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4765 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2327,(R Z6905 u82 82),Z2327,Z2327⟩,Z3319⟩,⟨⟨(R u65 Z239 65),(R Z4930 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1361,Z5915,Z1361,Z1361⟩,⟨Z2541,(R (R Z7213 u82 82) u88 88),Z2541,Z2541⟩,Z3572⟩,⟨⟨Z459,(R (R (R Z5093 u38 38) u78 78) u102 102),Z459,Z459⟩,⟨(R u100 Z1753 100),(R Z6211 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2821 63),(R Z7527 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3829⟩,⟨⟨(R u79 Z757 79),(R Z5451 u93 93),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2130,Z6626,Z2130,Z2130⟩,(R u127 Z3061 127),Z4446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4809,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1151,(R (R Z5751 u96 96) u126 126),Z1151,Z1151⟩,⟨Z2364,(R Z7037 u82 82),Z2364,Z2364⟩,Z3397⟩,⟨⟨(R u79 Z328 79),(R Z4983 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1399,Z6016,Z1399,Z1399⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7282 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3619⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5160 u38 38) u78 78) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6278,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2875,(R Z7555 u88 88),Z2875,Z2875⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5490,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2148 44),Z6722,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3128 63),(R Z4546 u96 96)⟩⟩,⟨⟨⟨Z146,(R Z4857 u96 96),Z146,Z146⟩,⟨Z1199,(R (R Z5803 u38 38) u102 102),Z1199,Z1199⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7091 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3464⟩,⟨⟨Z366,(R (R Z5010 u76 76) u96 96),Z366,Z366⟩,⟨Z1464,(R Z6102 u82 82),Z1464,Z1464⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z7363 u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3670⟩,⟨⟨(R u15 Z630 15),Z5216,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2002,(R Z6386 u88 88),Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z7755,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4087 u38 38) u76 76) u102 102)⟩,⟨⟨Z948,(R Z5601 u96 96),Z948,Z948⟩,⟨Z2180,(R Z6760 u82 82),Z2180,Z2180⟩,(R u63 Z3239 63),(R (R (R Z4618 u38 38) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4743 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R (R (R Z5673 u38 38) u93 93) u102 102),Z984,Z984⟩,⟨(R u44 Z2249 44),Z6819,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5843,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2528 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3525⟩,⟨⟨(R u1 Z420 1),(R Z5044 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R Z7497 u88 88),Z2753,Z2753⟩,Z3759⟩,⟨⟨(R u79 Z742 79),(R (R Z5283 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2107,Z6563,Z2107,Z2107⟩,Z3018,Z4230⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4775 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,(R Z5730 u96 96),Z1065,Z1065⟩,⟨Z2343,(R Z6947 u88 88),Z2343,Z2343⟩,Z3327⟩,⟨⟨Z258,(R Z4935 u76 76),Z258,Z258⟩,⟨Z1371,(R Z5962 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2549 49),(R Z7230 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3585⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5118 u38 38) u78 78) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1788 u36 36),(R Z6227 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7533 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩,⟨⟨(R u15 Z761 15),(R Z5460 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2136,Z6667,Z2136,Z2136⟩,Z3071,(R (R (R Z4478 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4829 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,(R (R Z5791 u38 38) u102 102),Z1168,Z1168⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7047 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3418⟩,⟨⟨(R u79 Z340 79),(R Z4989 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,Z6030,Z1403,Z1403⟩,⟨(R u113 Z2635 113),(R Z7308 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1893 u38 38),Z6310,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2886 116),(R Z7645 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5495,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2152 44),Z6730,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3182,(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨Z158,(R (R Z4871 u38 38) u102 102),Z158,Z158⟩,⟨(R Z1203 u22 22),(R (R Z5807 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2478,(R Z7111 u104 104),Z2478,Z2478⟩,Z3489⟩,⟨⟨Z375,(R (R (R Z5023 u38 38) u76 76) u102 102),Z375,Z375⟩,⟨(R Z1470 u30 30),(R Z6114 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7401 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3690⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5236 u96 96),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2022,(R Z6395 u88 88),Z2022,Z2022⟩,⟨Z2961,Z7768,Z2961,Z2961⟩,(R Z4100 u76 76)⟩,⟨⟨Z960,(R (R Z5607 u96 96) u126 126),Z960,Z960⟩,⟨(R Z2185 u108 108),(R Z6772 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3248 127),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4748 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1005 116),(R (R (R Z5678 u38 38) u93 93) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u44 Z2258 44),Z6859,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z211 1),(R (R Z4917 u76 76) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1330 90),Z5857,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2532 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3542⟩,⟨⟨(R u65 Z440 65),(R Z5051 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7505 u88 88) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3764⟩,⟨⟨(R u79 Z746 79),Z5292,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2113,Z6579,Z2113,Z2113⟩,(R u63 Z3036 63),(R (R Z4333 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),(R Z5736 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2348,(R Z6958 u88 88),Z2348,Z2348⟩,Z3373⟩,⟨⟨(R u86 Z285 86),(R Z4959 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1382,(R Z5974 u88 88),Z1382,Z1382⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7237 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3595⟩,⟨⟨(R Z485 u26 26),(R (R Z5141 u78 78) u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u100 Z1798 100),(R Z6238 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2847 127),(R (R Z7539 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩,⟨⟨(R u15 Z765 15),(R (R Z5473 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2140 44),Z6698,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u116 Z3099 116),(R (R Z4510 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4840 u38 38) u93 93) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5795 u38 38) u102 102) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z7068 u88 88),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3437⟩,⟨⟨(R u79 Z346 79),(R (R Z5000 u76 76) u93 93),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R Z6046 u88 88),Z1413,Z1413⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7314 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3642⟩,⟨⟨Z579,(R Z5170 u78 78),Z579,Z579⟩,⟨Z1912,(R Z6350 u88 88),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z7667 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5504,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2156,(R Z6741 u104 104),Z2156,Z2156⟩,(R Z3200 u30 30),(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4875 u38 38) u102 102) u126 126),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1247,(R (R Z5811 u38 38) u102 102),Z1247,Z1247⟩,⟨(R (R Z2505 u104 104) u108 108),Z7133,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3496⟩,⟨⟨Z390,(R (R (R Z5027 u38 38) u76 76) u102 102),Z390,Z390⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z7409 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩,⟨⟨Z689,(R (R (R Z5259 u38 38) u96 96) u102 102),Z689,Z689⟩,⟨(R Z2028 u104 104),Z6434,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2987 u26 26),Z7851,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4114 u76 76)⟩,⟨⟨Z966,(R (R Z5622 u38 38) u102 102),Z966,Z966⟩,⟨(R u44 Z2191 44),Z6785,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3253 127),Z4686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22351 ok22351)
