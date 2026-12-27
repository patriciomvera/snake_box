import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s28264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 990899676335603760) (lf 57349)) (node (lf 86441664369572614215221262) (lf 9150422809263519252496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 16643981396) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 122608700489796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1188959098322862084) (lf 981874338628845584) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (node (lf 67626206978123) (lf 860277697908342792) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 7305577260705321746440) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 927848737299611694) (lf 44531361882121) (lf 44531361882121)) (node (lf 417813) (lf 864791188308672556) (lf 417813) (lf 417813)) (node (lf 876645) (lf 122605479002132) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 136352529055828) (lf 14429642887) (lf 14429642887)) (node (lf 1581217) (lf 9150449847353957941294) (lf 1581217) (lf 1581217)) (node (lf 1908967) (lf 1004423674323501094) (lf 1908967) (lf 1908967)) (node (lf 3408183) (lf 882795691481890852) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3244397) (lf 1062977062656868400) (lf 1335431)) (node (lf 2214830105) (lf 138548129792016) (lf 2214830105) (lf 2214830105)) (node (lf 63228026216531) (lf 981897974504915022) (lf 63228026216531) (lf 63228026216531)) (node (lf 942131) (lf 945864779774967878) (lf 942131) (lf 942131))) (node (node (lf 9597722763) (lf 819744752580083736) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 927827290380140572) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029609626) (lf 105012487913480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 765686706665242632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3422724115) (lf 102265520816186) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 105558753935404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 990873288258060308) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 747678905225494548) (lf 3293453) (lf 3293453))) (node (node (lf 10805780629) (lf 5756068777307456864272) (lf 10805780629) (lf 10805780629)) (node (lf 15369543813) (lf 123157516910646) (lf 15369543813) (lf 15369543813)) (node (lf 16040960235) (lf 1004423674591936554) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 8707745998485074772004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 990907372917112912) (lf 2483200005)) (node (lf 15100813457) (lf 9150593946049359642640) (lf 15100813457) (lf 15100813457)) (node (lf 51132995624981) (lf 1117015860944044116) (lf 51132995624981) (lf 51132995624981)) (node (lf 991317) (lf 1062960569982378058) (lf 991317) (lf 991317))) (node (node (lf 86321394720907) (lf 1134996726496591896) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839492372788973043740) (lf 860278797688422412) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 6124985642184786214924) (lf 2056439) (lf 2056439))) (node (node (lf 1677893651) (lf 13825761358) (lf 1677893651) (lf 1677893651)) (node (lf 11585104751532957909034) (lf 1008919572671741996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6778560549) (lf 882795693293994020) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 7231925398996240449556) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 9150287701274697891856) (lf 12550627467) (lf 12550627467)) (node (lf 1908935) (lf 8855364999165921312826) (lf 1908935) (lf 1908935)) (node (lf 13429734148749317144620) (lf 6375997488) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244363) (lf 1062940778772693030) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 734172510832263184) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 963853888912719896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16577650887) (lf 122606687084582) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 1062970465587028060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 1335340) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914795126800) (lf 1080949679992766492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 778319) (lf 1004423672578670604) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 747674507178983436) (lf 8658034753) (lf 8658034753))) (node (node (lf 83572884127876) (lf 16912769148) (lf 83572884127876) (lf 83572884127876)) (node (lf 16912957596) (lf 1117015860944044076) (lf 16912957596) (lf 16912957596)) (node (lf 16577798375) (lf 1044940127917113380) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 1044916484390387732) (lf 3162411) (lf 3162411))) (node (node (lf 10805813397) (lf 95667175669776) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385788735498) (lf 1080969471202066496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 909832140035276850) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 8707664936990316838954) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 990900775847247920) (lf 90119)) (node (lf 1564833) (lf 7896071233846752313360) (lf 1564833) (lf 1564833)) (node (lf 1071978770998018190) (lf 131955757547606) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129454063665) (lf 990899676537126980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1122439) (lf 1080943082922598416) (lf 1122439) (lf 1122439)) (node (lf 90068884532266470469812234) (lf 136349643374616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 67626072629275) (lf 1004393985495842824) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315707) (lf 8707529810309797806088) (lf 16846315707) (lf 16846315707))) (node (node (lf 82208726765350394861289480) (lf 864791194952532022) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 963870381587218476) (lf 30239992635415) (lf 30239992635415)) (node (lf 843811) (lf 882786897200971796) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 1062926485121794060) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 1080981571400237142) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 136351119769646) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 1062972118746890278) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 990882084149395492) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3457393) (lf 945863679390908484) (lf 1597579)) (node (lf 2214797329) (lf 8265069165716397735952) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 1135020364117213262) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 1044943972181205062) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1116978477548273692) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725987057755) (lf 1004423672310235144) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910172) (lf 882780298319101960) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5570453523) (lf 1008913531397734458) (lf 5570453523) (lf 5570453523)) (node (lf 2039991) (lf 1080969471201902636) (lf 2039991) (lf 2039991)) (node (lf 1990819) (lf 1044957719029415956) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8707610881700160389140) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 83572547584016) (lf 1319065) (lf 1319065)) (node (lf 47834057990151) (lf 8855364996966898057270) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1062942977796333610) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1044925280483409956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 702645107706527768) (lf 319523) (lf 319523)) (node (lf 6241820741) (lf 8265123247394833252438) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172049240148) (lf 122610311200848) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 79174300680324) (lf 13087506460) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622125) (lf 864776895999770652) (lf 35737416622125) (lf 35737416622125)) (node (lf 139103053766813) (lf 76972189679628) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 666609716033650700) (lf 2023663) (lf 2023663))) (node (node (lf 46731190542357) (lf 1597524) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824091) (lf 119852807913516) (lf 12550824091) (lf 12550824091)) (node (lf 15906676933) (lf 1004411579561197604) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 8560090972305744085012) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069837) (lf 864770297587662864) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613961) (lf 9150593969139103825978) (lf 1613961) (lf 1613961)) (node (lf 139104396091627) (lf 122610311200816) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359055) (lf 7748524314949199642662) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 878297594512916496) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 1116976278525018136) (lf 15503581351) (lf 15503581351)) (node (lf 1843415) (lf 122609103093823) (lf 1843415) (lf 1843415)) (node (lf 1693423836756623464) (lf 5460866824533992112136) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 13892706443) (lf 13086916652) (lf 13892706443) (lf 13892706443)) (node (lf 63225878470707) (lf 9150666010240467468316) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827023) (lf 1062954524816015372) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 765688907835981836) (lf 17249050873) (lf 17249050873))) (node (node (lf 1677910035) (lf 963883583041880142) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 1135043453861691436) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1062939679261450276) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8707908119275567382548) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 9150368766067990708240) (lf 121506572181645) (lf 121506572181645)) (node (lf 981897982089117834) (lf 9298239982621621616704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1004418177570586674) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 8707854088174666743850) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 115454224498736) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 131956025983066) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 1044957722250641476) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187977) (lf 1116971880478433296) (lf 1187977) (lf 1187977)) (node (lf 1053937981793255562) (lf 1080947480969510936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003542139083) (lf 1004400582565707784) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 7231862342004387381256) (lf 2072701) (lf 2072701))) (node (node (lf 79724190736521) (lf 1008906383028650038) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503578662) (lf 1135007169977434156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892581) (lf 909832138022010900) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 738671705970737172) (lf 3449251) (lf 3449251))) (node (node (lf 1261021641035644936) (lf 1080987066810892384) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1663171) (lf 1080959575597416494) (lf 1663171) (lf 1663171)) (node (lf 1974505) (lf 882810541734133802) (lf 1974505) (lf 1974505)) (node (lf 3506491) (lf 7305712384087305895972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3277173) (lf 8560235113882099269700) (lf 1089541)) (node (lf 6509830161) (lf 981863889644453904) (lf 6509830161) (lf 6509830161)) (node (lf 133605092909203) (lf 9150593980134220103758) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 122609103142986) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 13624500363) (lf 13624500363)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718605853) (lf 1062924286098661384) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1044909887320358920) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 927847087293972544) (lf 14161191059) (lf 14161191059)) (node (lf 2039961) (lf 688172) (lf 2039961) (lf 2039961)) (node (lf 860261) (lf 1004393987374891044) (lf 860261) (lf 860261)) (node (lf 3408153) (lf 882786895388868628) (lf 3408153) (lf 3408153))) (node (node (lf 6107144219) (lf 9150269686876188377104) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 8855446061760190873654) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 107764957872176) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 8707908128071660404772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 8855139800492854706200) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 990907373118521426) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 117658213859356) (lf 62126769446959) (lf 62126769446959)) (node (lf 1135030266232520860) (lf 882810539720867852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 8707529812508821061644) (lf 1827007) (lf 1827007))) (node (node (lf 1946329093) (lf 15033720928) (lf 1946329093) (lf 1946329093)) (node (lf 9224227823600260169882) (lf 138546787287084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 105014366961700) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 882786896194338836) (lf 3227941) (lf 3227941))) (node (node (lf 85837127537679366701088780) (lf 963849490866208784) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 129755190755376) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178833) (lf 8707908129171172032550) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 13355786375) (lf 13355786375)) (node (lf 11208532105) (lf 8855220865286147522584) (lf 11208532105) (lf 11208532105)) (node (lf 2040033) (lf 129757338239039) (lf 2040033) (lf 2040033)) (node (lf 2040041) (lf 8117197971152999383048) (lf 2040041) (lf 2040041))) (node (node (lf 7600842263877932630150) (lf 123156241842220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 864786790262095916) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450695248) (lf 738671709124853780) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018097) (lf 882782497342357516) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838659603) (lf 1080977171206242382) (lf 5838659603) (lf 5838659603)) (node (lf 1564859) (lf 9150404811357684154414) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 122606686961702) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178801) (lf 747687703466000420) (lf 3178801) (lf 3178801))) (node (node (lf 270363) (lf 7600878292670588829712) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 123159127523406) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1062954527366152242) (lf 16040911023) (lf 16040911023)) (node (lf 3539291) (lf 97861903990832) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 990907372917112880) (lf 1335429)) (node (lf 1564815) (lf 119856431841296) (lf 1564815) (lf 1564815)) (node (lf 12396716473473078771728) (lf 138553498501216) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541480) (lf 909835982755938374) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 9150666008041444212760) (lf 26941055131661) (lf 26941055131661)) (node (lf 138003407855771) (lf 891787499385962504) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227553884) (lf 8560027915313891016712) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 87970662170764) (lf 1116992774085738550) (lf 87970662170764) (lf 87970662170764)) (node (lf 12282388631) (lf 1080966172666970156) (lf 12282388631) (lf 12282388631)) (node (lf 1876131) (lf 122605479264276) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 7748371182666264117268) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 1135030262339436640) (lf 10268893333) (lf 10268893333)) (node (lf 1459212463387459588) (lf 9150666020136072118318) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742763) (lf 909820589593149482) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 882795692287361060) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 1044943972181082182) (lf 4630585349)) (node (lf 12953329821) (lf 8855401004873196158992) (lf 12953329821) (lf 12953329821)) (node (lf 1089990970752647314) (lf 1008926169741606996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1024115) (lf 1004423676739420234) (lf 1024115) (lf 1024115))) (node (node (lf 80999653353768227677749252) (lf 1008913529116033048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 8043564128240474112028) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 1044909887320621064) (lf 2105591) (lf 2105591))) (node (node (lf 14161240211) (lf 1080969474624847936) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 16107044908) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 90166329212964) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 945837291111579668) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 85771570872336) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 123157785346106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 122608834625584) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 91264834207782) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 89619861889040) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 864774695634173976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12618104422856248672278) (lf 9298276037806919712880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 1062964968028889170) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 105557411594275) (lf 5301723147) (lf 5301723147)) (node (lf 62125695672337) (lf 136349911810076) (lf 62125695672337) (lf 62125695672337)) (node (lf 1826911) (lf 1004411577950584844) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 738667310071709708) (lf 8658067553) (lf 8658067553))) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980123805) (lf 1080983764853276716) (lf 16980123805) (lf 16980123805)) (node (lf 7047274535) (lf 1004418176631062564) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 7748524305053594992660) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875768844) (lf 1134986279256424464) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175328519692063694914) (lf 138551351017536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 882803389875388466) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 990885382684278826) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 13355901063) (lf 13355901063)) (node (lf 1351817) (lf 864774696976515096) (lf 1351817) (lf 1351817)) (node (lf 1794139) (lf 1004379691844468744) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 6272559592575707807752) (lf 8255266907) (lf 8255266907))) (node (node (lf 26939175854089) (lf 136350381572140) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 963865983540641836) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450596896) (lf 860280997248581652) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482761497348356702400) (lf 990868890009862156) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14429659287) (lf 117660831105108) (lf 14429659287) (lf 14429659287)) (node (lf 1441187619047604256) (lf 105564793733166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1621361844068098150) (lf 1004411579695415334) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326257) (lf 7453250307880231714852) (lf 3326257) (lf 3326257))) (node (node (lf 221207) (lf 9150404794865009737744) (lf 221207) (lf 221207)) (node (lf 61028197556295) (lf 14362001492) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946257) (lf 1004411581708681284) (lf 62129856946257) (lf 62129856946257)) (node (lf 3318163) (lf 891820483057057840) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1044942872669356080) (lf 90117)) (node (lf 1319067) (lf 105562780467216) (lf 1319067) (lf 1319067)) (node (lf 1071978770998051014) (lf 16912449620) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186161) (lf 945863686705791044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1188963496369373188) (lf 981891930814890000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32438747504683) (lf 119856968712216) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398212635) (lf 738665112055087112) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 666607517010395144) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398541) (lf 1080971124630487086) (lf 44533509398541) (lf 44533509398541)) (node (lf 303125) (lf 12214255660) (lf 303125) (lf 303125)) (node (lf 876647) (lf 860285395295158292) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 8560199054298754662412) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 138551552344148) (lf 14429905047) (lf 14429905047)) (node (lf 2105537) (lf 11677630510) (lf 2105537) (lf 2105537)) (node (lf 136905372803301) (lf 1044940128051331110) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 891802890870849572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3342701) (lf 1044932977064804402) (lf 1597575)) (node (lf 2214830097) (lf 927820693713305616) (lf 2214830097) (lf 2214830097)) (node (lf 50033618214931) (lf 1008919572671791182) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 1004418178912763974) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 837759151089598488) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 85767544471580) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956382669815962) (lf 945830694914506760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050861) (lf 8560054936911655288840) (lf 17249050861) (lf 17249050861))) (node (node (lf 5570207763) (lf 963872585778118714) (lf 5570207763) (lf 5570207763)) (node (lf 1581239) (lf 963875879145439276) (lf 1581239) (lf 1581239)) (node (lf 1925315) (lf 1004423673115541524) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 7231871355800711905300) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 684626311150501904) (lf 10268876937) (lf 10268876937)) (node (lf 125357547602052) (lf 131953610063926) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 1044940128319766570) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1062977062656868432) (lf 4630683653)) (node (lf 15101075617) (lf 9150666003643397701648) (lf 15101075617) (lf 15101075617)) (node (lf 5704933445) (lf 1135030259721961556) (lf 5704933445) (lf 5704933445)) (node (lf 1024101) (lf 1062972121162809418) (lf 1024101) (lf 1024101))) (node (node (lf 86321394720901) (lf 89620667007004) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 819740899725983772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839492374438441811996) (lf 1004393985764278284) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056431) (lf 6272559594774731063308) (lf 2056431) (lf 2056431))) (node (node (lf 46730922074131) (lf 13826023502) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957909018) (lf 1080977167783411756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906709733) (lf 1004410480049553444) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 7305712375291212873748) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 783705503087034384) (lf 14698373275) (lf 14698373275)) (node (lf 1630345) (lf 981886979388637242) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314407980) (lf 115455096930352) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260747) (lf 801731998506172454) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 878287698908119056) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 981868287690637336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430036119) (lf 122608700391487) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 1062972122370768988) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 1597484) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 1116978477548601372) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 1044940126306500620) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 8707610877302113878028) (lf 8657969249) (lf 8657969249))) (node (node (lf 85771907383428) (lf 16913031292) (lf 85771907383428) (lf 85771907383428)) (node (lf 16913006748) (lf 1135030259721961516) (lf 16913006748) (lf 16913006748)) (node (lf 16040911047) (lf 1044925280483532836) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 1062930883168305172) (lf 3195179) (lf 3195179))) (node (node (lf 10805813389) (lf 783705505637187600) (lf 10805813389) (lf 10805813389)) (node (lf 129207314800843) (lf 8855401031261475225664) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 909824987639660594) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 1044928579018293290) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 1062958370958917680) (lf 155655)) (node (lf 1826977) (lf 8265006115321614434320) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 136353804124246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 1004423676336767044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1122437) (lf 1080953530431176720) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 138548666662936) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357961242) (lf 1004396184519131144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 6272631650169745866760) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907356971112272592904) (lf 12215148598) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 1008906378532012076) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 1004410478975811604) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 8117513225325939146764) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1008926174237950042) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 105014769352746) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 1044925280483147812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1044942872669454404) (lf 1335443)) (node (lf 4362346521) (lf 8855364976076177129488) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 1044957722384859206) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 927831143637172248) (lf 13624270987) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 1134992876326191132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332555816989) (lf 1044940126038065160) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 74772159791112) (lf 1056891) (lf 1056891))) (node (node (lf 10134659219) (lf 1116994973108994106) (lf 10134659219) (lf 10134659219)) (node (lf 1581209) (lf 1116998268757737516) (lf 1581209) (lf 1581209)) (node (lf 8929278100447367282850) (lf 1062930883168428052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 765693303735009300) (lf 3490065) (lf 3490065))) (node (node (lf 1253513) (lf 684626313834856464) (lf 1253513) (lf 1253513)) (node (lf 12027736550504854511682) (lf 1008906378532257846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1062972119015325738) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1062939679261327396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 6420169582758764707864) (lf 352291) (lf 352291)) (node (lf 51132995510293) (lf 9150566962934502342742) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 127556167467088) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798154) (lf 927831143905607708) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941189365777) (lf 8855301932278463594524) (lf 26941189365777) (lf 26941189365777)) (node (lf 139103322218653) (lf 122604942131212) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 7748299120674179547148) (lf 2023615) (lf 2023615))) (node (node (lf 1677893637) (lf 14362632278) (lf 1677893637) (lf 1677893637)) (node (lf 16845856947) (lf 123151745450028) (lf 16845856947) (lf 16845856947)) (node (lf 15906676901) (lf 909832139095752740) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 8707664924895688933396) (lf 3522847) (lf 3522847))) (node (node (lf 51129505521677) (lf 9664036880) (lf 51129505521677) (lf 51129505521677)) (node (lf 15637979273) (lf 9150666026733141884986) (lf 15637979273) (lf 15637979273)) (node (lf 139104396091621) (lf 127556167467056) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440975) (lf 8117459196424061763622) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9597689991) (lf 819744752043212816) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 1134990677302935576) (lf 15503646887) (lf 15503646887)) (node (lf 16711950551) (lf 122609640030271) (lf 16711950551) (lf 16711950551)) (node (lf 16712130793) (lf 6051162634893771505672) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745222791) (lf 117658683621420) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 9298239962830412316700) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843297) (lf 1062926485121916940) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 8560054939110678544396) (lf 17249050865) (lf 17249050865))) (node (node (lf 1677910023) (lf 981897981551394894) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 100067235512366) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1062972118612672548) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 747687701318516772) (lf 3408175) (lf 3408175))) (node (node (lf 14832345237) (lf 9297942718657935556624) (lf 14832345237) (lf 14832345237)) (node (lf 1053955576127045770) (lf 13825114190) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 8707908131370195288106) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 120952453726256) (lf 1106053)) (node (lf 1826971) (lf 113259361976336) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 138553095848026) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 1062957277017636932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253513) (lf 1116982327450206224) (lf 1253513) (lf 1253513)) (node (lf 1053944578863022218) (lf 1134990677303263256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733373595) (lf 882810539452432392) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615709) (lf 7453223270889304653832) (lf 8389615709) (lf 8389615709))) (node (node (lf 720655664502898824) (lf 1008913531129298998) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512784544503578646) (lf 864793387331960876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 7231862348601457147924) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527685128) (lf 1080987068958376032) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 2040041) (lf 882798991828877354) (lf 2040041) (lf 2040041)) (node (lf 3522875) (lf 801730898994544676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3309941) (lf 8560280149878373056580) (lf 872488965)) (node (lf 6510092321) (lf 1008885487811330064) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113218) (lf 9150666037728258162766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1126035163082014898) (lf 945866978798223434) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 95667980976156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057749) (lf 1062972116733624328) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 1062924286098276360) (lf 974943) (lf 974943))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 136352328237208) (lf 14362001452) (lf 136352328237208) (lf 136352328237208)) (node (lf 7047258181) (lf 860280998322323492) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 891794094777827348) (lf 3424537) (lf 3424537))) (node (node (lf 6107127819) (lf 702640709660016656) (lf 6107127819) (lf 6107127819)) (node (lf 14430101703) (lf 9150593966940080570422) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 107758515421232) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 801731996492890150) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 9150287705672744402968) (lf 1400995) (lf 1400995)) (node (lf 65426781003847) (lf 9298239996915272777818) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 1004423677276291154) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 107214061027372) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688721) (lf 119857237147676) (lf 62125695688721) (lf 62125695688721)) (node (lf 1135030266232520860) (lf 882782499154460684) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 6272631652368769122316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5704491029) (lf 15033172035) (lf 5704491029) (lf 5704491029)) (node (lf 12953542813) (lf 1008923970718318636) (lf 12953542813) (lf 12953542813)) (node (lf 7449944167) (lf 122606553006116) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 7748515297854340235284) (lf 3309861) (lf 3309861))) (node (node (lf 10478164982626875818004) (lf 1008885487811002384) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 58829979639883) (lf 123158187999296) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168874) (lf 129749620613168) (lf 138554573168874) (lf 138554573168874)) (node (lf 3211601) (lf 882798990016774186) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 11208351879) (lf 11208351879)) (node (lf 1368201) (lf 100065759117336) (lf 1368201) (lf 1368201)) (node (lf 1843353) (lf 129755190755423) (lf 1843353) (lf 1843353)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 123151745310764) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 11677319212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12986944728738600452128) (lf 1004392886789505044) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17248952545) (lf 891789696731316236) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838921751) (lf 1080977173353726030) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 8264979110216524578862) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 860285396503117862) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211569) (lf 765702099828031524) (lf 3211569) (lf 3211569))) (node (node (lf 270359) (lf 819734302656217104) (lf 270359) (lf 270359)) (node (lf 44535523139655) (lf 131955220676686) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 1062947375842844722) (lf 16040714415) (lf 16040714415)) (node (lf 3178845) (lf 990889780730806320) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1062964968028782640) (lf 1597573)) (node (lf 1826959) (lf 123154966773776) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 136355548954736) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 1004413780866187334) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5033271307) (lf 89620398571544) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 783712100156801052) (lf 59926672416811) (lf 59926672416811)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 8707601867903835865096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87970662170760) (lf 864793393975787578) (lf 87970662170760) (lf 87970662170760)) (node (lf 16577388723) (lf 1116994970222805036) (lf 16577388723) (lf 16577388723)) (node (lf 1925351) (lf 945860935041040404) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 8117306064141126238228) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 1117024659922944112) (lf 10268893333) (lf 10268893333)) (node (lf 1459221259480481796) (lf 9298239972726016966702) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 1004413778987139114) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 7748515306650433257508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1062958370958999622) (lf 1409392645)) (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056095482002) (lf 1080983764853276756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599317) (lf 1044946171204460618) (lf 8389599317) (lf 8389599317))) (node (node (lf 9887580933094851559428) (lf 1080953530968047640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 8264925057125391384604) (lf 131403384971407) (lf 131403384971407)) (node (lf 12839492374438441861204) (lf 860277698176778252) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105583) (lf 1062924286098538504) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 1080971125838446656) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949019) (lf 16643981356) (lf 67623924949019) (lf 67623924949019)) (node (lf 7315693605) (lf 860285396368900132) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 990873288056373268) (lf 3440925) (lf 3440925))) (node (node (lf 12550643867) (lf 702640712344371216) (lf 12550643867) (lf 12550643867)) (node (lf 1630405) (lf 131953878499386) (lf 1630405) (lf 1630405)) (node (lf 68726792429613) (lf 111057050353712) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342663) (lf 945847186716229670) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 10939293740) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 10200907800) (lf 15369281669) (lf 15369281669)) (node (lf 12618104422856248573974) (lf 122605479125012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 1062972121699680338) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 105564055535660) (lf 5301723143) (lf 5301723143)) (node (lf 62126769446929) (lf 138548935098396) (lf 62126769446929) (lf 62126769446929)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 8117306059743079727116) (lf 8658067521) (lf 8658067521))) (node (node (lf 702645114753925252) (lf 16644333688) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12886425756) (lf 1117012562409111596) (lf 12886425756) (lf 12886425756)) (node (lf 7986798663) (lf 990896932388569124) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 7748542319452104507412) (lf 3227943) (lf 3227943))) (node (node (lf 10537361557) (lf 6715398548333900709904) (lf 10537361557) (lf 10537361557)) (node (lf 12175256455500754599946) (lf 927847081992372288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 1004410480989077554) (lf 7584211023) (lf 7584211023)) (node (lf 3342673) (lf 1044928579018031146) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 927848735286345744) (lf 13356032135) (lf 13356032135)) (node (lf 1908901) (lf 8855301930079440338968) (lf 1908901) (lf 1908901)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 666607514862911496) (lf 8255135803) (lf 8255135803))) (node (node (lf 44533509398543) (lf 138549404860460) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 1008901980485435436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101304993) (lf 1004396185324437524) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 1044912086343614476) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 123156241842260) (lf 12282159251) (lf 12282159251)) (node (lf 1441222253865320480) (lf 7896071250339426730030) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621361844068098148) (lf 1004413778718703654) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391797) (lf 765702101975515172) (lf 3391797) (lf 3391797))) (node (node (lf 221199) (lf 837748701165731856) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 14630469716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 909834889686761540) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375457) (lf 909834881834975280) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1062957271447273520) (lf 155653)) (node (lf 1319063) (lf 7600923328666862616592) (lf 1319063) (lf 1319063)) (node (lf 999912930287337614) (lf 119861129461846) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722499121) (lf 945863680263340100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1188963496839159812) (lf 1008895936393117712) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 58827026554891) (lf 123155503644696) (lf 58827026554891) (lf 58827026554891)) (node (lf 50033349713947) (lf 1004392885984198664) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 8117233999950018412552) (lf 16980598971) (lf 16980598971))) (node (node (lf 26940249612297) (lf 1116999921649516590) (lf 26940249612297) (lf 26940249612297)) (node (lf 169328146415636) (lf 927841584031383596) (lf 169328146415636) (lf 169328146415636)) (node (lf 942183) (lf 1004400583371014164) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 990868890010124300) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 981902379597906006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 1044957720237375526) (lf 16175145189) (lf 16175145189)) (node (lf 3473719) (lf 909817289648767012) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8707908135768241799218) (lf 1204363)) (node (lf 4362346525) (lf 7896134284241535614992) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222141603906) (lf 1080977167783460942) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 990900776048754758) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 864780748853870616) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 1008892084880769052) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 8707628889501600137224) (lf 17249050845) (lf 17249050845))) (node (node (lf 3422773267) (lf 981886984287633466) (lf 3422773267) (lf 3422773267)) (node (lf 16711688375) (lf 981890277923356716) (lf 16711688375) (lf 16711688375)) (node (lf 1925283) (lf 1044940126843371540) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 747678907372978196) (lf 3375377) (lf 3375377))) (node (node (lf 10268876937) (lf 6420151563962208682000) (lf 10268876937) (lf 10268876937)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1044957720505810986) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 8707773020082839044132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3244411) (lf 8560280157574954451026) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 9298239956233342550032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 46734814781461) (lf 1117024657037197396) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024085) (lf 115461539381328) (lf 1024085) (lf 1024085))) (node (node (lf 702640716170477700) (lf 837759151358033948) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 8855256896282189807644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218715) (lf 860280996711710732) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 666609713886167052) (lf 2056415) (lf 2056415))) (node (node (lf 1946329107) (lf 688163) (lf 1946329107) (lf 1946329107)) (node (lf 11585104751532957843482) (lf 1117005965339246636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241477) (lf 891817740586237988) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 801722102901522452) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 819734300642869264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15637995657) (lf 1080966172667183162) (lf 15637995657) (lf 15637995657)) (node (lf 13429788191944845590572) (lf 122609640030256) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293515) (lf 882796791798988838) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764852231) (lf 89619861700624) (lf 4764852231) (lf 4764852231)) (node (lf 12282355879) (lf 1008889885857513496) (lf 12282355879) (lf 12282355879)) (node (lf 16577650839) (lf 107764958093380) (lf 16577650839) (lf 16577650839)) (node (lf 8121147497) (lf 1062977062656868447) (lf 8121147497) (lf 8121147497))) (node (node (lf 13892722831) (lf 113260637044780) (lf 13892722831) (lf 13892722831)) (node (lf 3959873587) (lf 8855446047466539712540) (lf 3959873587) (lf 3959873587)) (node (lf 1827035) (lf 1044912086343999500) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 765688905688498188) (lf 8657969217) (lf 8657969217))) (node (node (lf 85772108734596) (lf 113255335444515) (lf 85772108734596) (lf 85772108734596)) (node (lf 1564735) (lf 1117024657037197356) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1044957720103157796) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 8117513229723985657876) (lf 3326251) (lf 3326251))) (node (node (lf 14832378013) (lf 8264925050528321617936) (lf 14832378013) (lf 14832378013)) (node (lf 120410416439435) (lf 8855446067257749012544) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 105015306485810) (lf 16175194343) (lf 16175194343)) (node (lf 3342675) (lf 1062942977796210730) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3228003) (lf 111056043720752) (lf 155659)) (node (lf 1269911) (lf 8855301925681393827856) (lf 1269911) (lf 1269911)) (node (lf 62128917192783) (lf 138552827412566) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 1044942878508122180) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10268844169) (lf 1080943082922860560) (lf 10268844169) (lf 10268844169)) (node (lf 837765199679471754) (lf 927825091759816728) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 104576584825608357357895706) (lf 105012487651336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 738665108900970504) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907429036952849072140) (lf 927841589735833654) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 1080963973643681836) (lf 65424633159703) (lf 65424633159703)) (node (lf 876579) (lf 891794096455729172) (lf 876579) (lf 876579)) (node (lf 3326211) (lf 8707908114877520871436) (lf 3326211) (lf 3326211))) (node (node (lf 10330320810210796666888) (lf 1008926176385433690) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 9150512897748741242926) (lf 1614019) (lf 1614019)) (node (lf 16712081641) (lf 122606955397162) (lf 16712081641) (lf 16712081641)) (node (lf 3391803) (lf 1062939679261065252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3506545) (lf 1062957271447371844) (lf 1597587)) (node (lf 6509830169) (lf 9150512881256066826256) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 8265105228598277226574) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 927848735823216664) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 6715398554930970476572) (lf 1433647) (lf 1433647)) (node (lf 68725718605909) (lf 1044909887320743944) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 945830694041813000) (lf 1056887) (lf 1056887))) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (node (lf 2040001) (lf 1135012667535654956) (lf 2040001) (lf 2040001)) (node (lf 1876069) (lf 1062972117538930708) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 8707628896098669903892) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 12027664488512300269574) (lf 1080963973643927606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 105015306240048) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 8117513238520078680100) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 6241820693) (lf 9298140915524447191126) (lf 6241820693) (lf 6241820693)) (node (lf 8121147479) (lf 127558314950736) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771370446980) (lf 981874339434151964) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695688749) (lf 113260167282716) (lf 62125695688749) (lf 62125695688749)) (node (lf 138553499295962) (lf 860285394758287372) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958111) (lf 8117234002149041668108) (lf 1958111) (lf 1958111))) (node (node (lf 46730922074117) (lf 14631067738) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550758555) (lf 131948912214060) (lf 12550758555) (lf 12550758555)) (node (lf 15369543845) (lf 909817291058266148) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789))) (node (node (lf 51129237020685) (lf 927820693310373904) (lf 51129237020685) (lf 51129237020685)) (node (lf 1908873) (lf 113262583201856) (lf 1908873) (lf 1908873)) (node (lf 1135039063399416036) (lf 127550328922160) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457359) (lf 1044926379995037734) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 878301992559493136) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7084333434206809341976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2040023) (lf 120959097626716) (lf 2040023) (lf 2040023)) (node (lf 2040055) (lf 630578717843881992) (lf 2040055) (lf 2040055))) (node (node (lf 13892706439) (lf 119857706909740) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 819750793317302316) (lf 133603213631667) (lf 133603213631667)) (node (lf 70925010313297) (lf 1062972117002059788) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050849) (lf 8707628891700623392780) (lf 17249050849) (lf 17249050849))) (node (node (lf 3691192343) (lf 1008919577168183374) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1004396186532397094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 6567788577942053109796) (lf 3457327) (lf 3457327))) (node (node (lf 14832345229) (lf 7084369458605781860368) (lf 14832345229) (lf 14832345229)) (node (lf 1053962173196812426) (lf 117661569302606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 1044940128856637490) (lf 16040943791) (lf 16040943791)) (node (lf 3539287) (lf 882803388063301680) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 127550328799280) (lf 1138821)) (node (lf 1237135) (lf 9664364560) (lf 1237135) (lf 1237135)) (node (lf 1513271053890756686) (lf 131956428636256) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507124990184) (lf 1062957271447494724) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1138699) (lf 1116971880478695440) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 8855446045267516456984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407855819) (lf 882780300131205128) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067549) (lf 738665111048454152) (lf 8658067549) (lf 8658067549))) (node (node (lf 720655664502898824) (lf 1080963977066709046) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512784544503480342) (lf 12482723884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 7305649324896429572116) (lf 3178761) (lf 3178761))) (node (node (lf 1261025489527668744) (lf 1117015863829921888) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1613893) (lf 9298140893534214635566) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 8560090981101837107236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 8707854102468317904964) (lf 1409359877)) (node (lf 10805813401) (lf 1080943082922999824) (lf 10805813401) (lf 10805813401)) (node (lf 981902380672499858) (lf 9298239990318203011150) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599347) (lf 1004418179181199434) (lf 8389599347) (lf 8389599347))) (node (node (lf 1155085) (lf 981891931351760920) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 7600842270470639566876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555767837) (lf 860268902083624972) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 8707745983091911983112) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 981890282822516800) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 14630469676) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1004396186398179364) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 909808493555744788) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 6420169578360718196752) (lf 6107389979) (lf 6107389979)) (node (lf 13893165191) (lf 9150666024534118629430) (lf 13893165191) (lf 13893165191)) (node (lf 62129722712109) (lf 122608700391472) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227975) (lf 882796790993518630) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 783709901133545496) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 9150666047623862812768) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 1044950569250971730) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 100066497314860) (lf 3154255887) (lf 3154255887)) (node (lf 35737416605713) (lf 123155772080156) (lf 35737416605713) (lf 35737416605713)) (node (lf 138553297944732) (lf 1004410478438940684) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 738667307924226060) (lf 2105473) (lf 2105473))) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16980123835) (lf 1080981565829988396) (lf 16980123835) (lf 16980123835)) (node (lf 7986815079) (lf 945860936114782244) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 8117450179329202356244) (lf 3326245) (lf 3326245))) (node (node (lf 10478164982626875817996) (lf 1080943082922672144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50033081278475) (lf 131954281152576) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554371817700) (lf 129757338239024) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244369) (lf 891806189405732906) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (node (lf 1908903) (lf 102264782405656) (lf 1908903) (lf 1908903)) (node (lf 2039961) (lf 860264503768612872) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 8707493781512778776584) (lf 8389615707) (lf 8389615707))) (node (node (lf 9346855575561) (lf 123158389325868) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322978) (lf 927837185984806956) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12987084341976450695200) (lf 860278798225293332) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952513) (lf 909804095509233676) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268893331) (lf 1117005968225271886) (lf 10268893331) (lf 10268893331)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 1004400584578973734) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244337) (lf 6567806592340562624548) (lf 3244337) (lf 3244337))) (node (node (lf 270351) (lf 8264961079325340647440) (lf 270351) (lf 270351)) (node (lf 61028331806791) (lf 136353267253326) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855513644349823500462) (lf 1062972119552196658) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244381) (lf 1044932977064558640) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1044956066809086000) (lf 1138823)) (node (lf 8191210140627507527822) (lf 131951059927056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 138554572243056) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 108864469598278) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 107212584615960) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 819740897712635932) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191345281055680184474) (lf 909801897895477256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599021) (lf 747672308155727880) (lf 16980599021) (lf 16980599021))) (node (node (lf 87970662154376) (lf 12483584058) (lf 87970662154376) (lf 87970662154376)) (node (lf 12282290327) (lf 12885426220) (lf 12282290327) (lf 12282290327)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8560027921910960783380) (lf 3326217) (lf 3326217))) (node (node (lf 1253527) (lf 1117024662070427760) (lf 1253527) (lf 1253527)) (node (lf 11953940565910645915652) (lf 864791189650931766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 105014769614890) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 8117450188125295378468) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 1044946171204337738) (lf 2483134469)) (node (lf 10805780625) (lf 8855419019271705673744) (lf 10805780625) (lf 10805780625)) (node (lf 51132995625029) (lf 1135026961187029076) (lf 51132995625029) (lf 51132995625029)) (node (lf 1024121) (lf 1044957722653294666) (lf 1024121) (lf 1024121))) (node (node (lf 9887652990688889487364) (lf 1080971123154092056) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 8855220867485170778140) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839366271999406669852) (lf 738667311078342668) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105567) (lf 8707908112678497615880) (lf 2105567) (lf 2105567))) (node (node (lf 7748434236364146507923) (lf 1116998271643877440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924883483) (lf 16912449580) (lf 67623924883483) (lf 67623924883483)) (node (lf 827461) (lf 1004400584444756004) (lf 827461) (lf 827461)) (node (lf 3473693) (lf 1044916484390125588) (lf 3473693) (lf 3473693))) (node (node (lf 14698127515) (lf 8264843985735028801552) (lf 14698127515) (lf 14698127515)) (node (lf 15637995717) (lf 136351925076026) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 122609103093808) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 990883183661023270) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006706695) (lf 734170311808974864) (lf 1006706695) (lf 1006706695)) (node (lf 125355399856260) (lf 927825091356885016) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134471) (lf 122606552866852) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 1044956066809110620) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 105557613084716) (lf 5301985295) (lf 5301985295)) (node (lf 11215908654132681342992) (lf 7896134290838605381660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 778331) (lf 945832893937762316) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 8560027917512914272268) (lf 8658034801) (lf 8658034801))) (node (node (lf 702645114753925252) (lf 16644595832) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16913006778) (lf 1135026961187029036) (lf 16913006778) (lf 16913006778)) (node (lf 6912794663) (lf 990882084351082532) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 945837291111841812) (lf 3309863) (lf 3309863))) (node (node (lf 10537361549) (lf 6862972500923845558288) (lf 10537361549) (lf 10537361549)) (node (lf 12175328513094792527882) (lf 8855365002464456196160) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 891817741525762098) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 1062942977795948586) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 107212048072720) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 113259898847256) (lf 1908873) (lf 1908873)) (node (lf 67626206978131) (lf 666607518017028104) (lf 67626206978131) (lf 67626206978131)) (node (lf 114248065300118170422165562) (lf 6567707497755597504520) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 18143082815497) (lf 138551552344108) (lf 18143082815497) (lf 18143082815497)) (node (lf 3422855189) (lf 1080959575597105196) (lf 3422855189) (lf 3422855189)) (node (lf 1153045214564941984) (lf 105013292957716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 1062926485121531916) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 123158389325908) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705503264) (lf 8265006131814288850990) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175145191) (lf 122606687223846) (lf 16175145191) (lf 16175145191)) (node (lf 3424565) (lf 8707628904894762926116) (lf 3424565) (lf 3424565))) (node (node (lf 188431) (lf 8264979093723850162192) (lf 188431) (lf 188431)) (node (lf 100949364644900102929432590) (lf 15033172052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 909834883244310596) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408225) (lf 107757508788272) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 108857020432432) (lf 286725)) (node (lf 1319055) (lf 864770298930003984) (lf 1319055) (lf 1319055)) (node (lf 1071978770998050958) (lf 123159664394326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084153425) (lf 1004418178778546244) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9731907719) (lf 1008913528579162128) (lf 9731907719) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 131951596797976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 67626072694811) (lf 860278797419986952) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 8559955857719852957704) (lf 16846315739) (lf 16846315739))) (node (node (lf 44533509398537) (lf 837769597188259894) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 100061195714604) (lf 1499191) (lf 1499191)) (node (lf 843843) (lf 882810540257738772) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 1044912086343876620) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 1008923977362178134) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 131953073193006) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 1062954526560845862) (lf 16175145189) (lf 16175145189)) (node (lf 3506487) (lf 90165322580004) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3441009) (lf 891820483728162884) (lf 1335435)) (node (lf 6509830173) (lf 8043708236831480463376) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 1117005965339295822) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 1004423676470984774) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416781) (lf 1080949679992438812) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332555817045) (lf 990866691188293640) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980484317) (lf 801715503818473480) (lf 16980484317) (lf 16980484317))) (node (node (lf 5570256915) (lf 1008908582051905594) (lf 5570256915) (lf 5570256915)) (node (lf 1499289) (lf 1008911876090232876) (lf 1499289) (lf 1499289)) (node (lf 1990851) (lf 1044916484390510612) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 7748380189865518874644) (lf 3408145) (lf 3408145))) (node (node (lf 1253525) (lf 7084234350616960499728) (lf 1253525) (lf 1253525)) (node (lf 56630687948871) (lf 138550679928886) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 945846087204864036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 9298275985030361579536) (lf 303139) (lf 303139)) (node (lf 5704933397) (lf 1135039055815114836) (lf 5704933397) (lf 5704933397)) (node (lf 827477) (lf 122609640030288) (lf 827477) (lf 827477))) (node (node (lf 702640716170477700) (lf 10940022812) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890977949) (lf 105012756086796) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 7231790286609372577804) (lf 2056383) (lf 2056383))) (node (node (lf 1946361877) (lf 1335380) (lf 1946361877) (lf 1946361877)) (node (lf 12550824107) (lf 117653516222508) (lf 12550824107) (lf 12550824107)) (node (lf 15638241445) (lf 891802892548751396) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 7748434233061047418900) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 837748699420786704) (lf 1286173) (lf 1286173)) (node (lf 1908933) (lf 8855446063959214129210) (lf 1908933) (lf 1908933)) (node (lf 13429788193594314358828) (lf 120952655151152) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342667) (lf 7748515307749944885286) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764917767) (lf 107212047745040) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 1080947480969183256) (lf 11745419399) (lf 11745419399)) (node (lf 9076798001593970114710) (lf 122608834625599) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 1062977070374420584) (lf 8658034793) (lf 8658034793))) (node (node (lf 11745222795) (lf 10939433004) (lf 11745222795) (lf 11745222795)) (node (lf 7717969971) (lf 9150593952646429409308) (lf 7717969971) (lf 7717969971)) (node (lf 1827031) (lf 1044957718492545036) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 6567806579146423091212) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237015) (lf 113262784577614) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1135039055815114796) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1062954526426628132) (lf 16577781959) (lf 16577781959)) (node (lf 3440941) (lf 8560235087493820203028) (lf 3440941) (lf 3440941))) (node (node (lf 10537312397) (lf 8855220860888101011472) (lf 10537312397) (lf 10537312397)) (node (lf 1053962173398212802) (lf 9150666030031676768320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 945860937054306354) (lf 16175194319) (lf 16175194319)) (node (lf 3359063) (lf 8707809052178392956970) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3309923) (lf 990902974870536240) (lf 286739)) (node (lf 1269903) (lf 9150449830861283524624) (lf 1269903) (lf 1269903)) (node (lf 53331750412305) (lf 123159932829786) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 1044942872669577284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10268844169) (lf 1080971122617221136) (lf 10268844169) (lf 10268844169)) (node (lf 1053944579064422562) (lf 1008889885857841176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733439179) (lf 860285394489851912) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 6567779555349635563528) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849072136) (lf 107214598209590) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437260579116744491030) (lf 1116992771199516716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685140) (lf 1135026963804553306) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1630403) (lf 981880382318870574) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 860285396771553322) (lf 16712081641) (lf 16712081641)) (node (lf 3440955) (lf 7231925407792333471780) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 8117513256112264724548) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 963849490866536464) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 8265123242996786741326) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 1062972120894373958) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 107212584943640) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349415) (lf 6862972507520915324956) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398294557) (lf 1044957718224109576) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 990866690986606600) (lf 1056863) (lf 1056863))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 16711688345) (lf 13825065004) (lf 16711688345) (lf 16711688345)) (node (lf 7315726437) (lf 860278799299035172) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 801722100888240148) (lf 3375385) (lf 3375385))) (node (node (lf 3959660571) (lf 8855121781696298680336) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 8855401025763917086774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 122607492284464) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 8707854084876131860516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 85772107743256) (lf 1351843) (lf 1351843)) (node (lf 5704818709) (lf 9150593984532266614870) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 129757338239056) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571798148) (lf 1008895937198424092) (lf 85771571798148) (lf 85771571798148)) (node (lf 35737416622097) (lf 10469670940) (lf 35737416622097) (lf 35737416622097)) (node (lf 123160135155868) (lf 801717705861644300) (lf 123160135155868) (lf 123160135155868)) (node (lf 1958079) (lf 8559955859918876213260) (lf 1958079) (lf 1958079))) (node (node (lf 5704458261) (lf 15033172003) (lf 5704458261) (lf 5704458261)) (node (lf 16845856939) (lf 136347495596076) (lf 16845856939) (lf 16845856939)) (node (lf 1062977070777794724) (lf 1004413778584485924) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 79170474704912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127556637982856) (lf 12885590080) (lf 127556637982856) (lf 127556637982856)) (node (lf 1135039063399416036) (lf 129749620351024) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490127) (lf 1062940778772955174) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 11208302727) (lf 11208302727)) (node (lf 1368229) (lf 95667712540696) (lf 1368229) (lf 1368229)) (node (lf 1761433) (lf 127556167467103) (lf 1761433) (lf 1761433)) (node (lf 2105593) (lf 6567671468958578475016) (lf 2105593) (lf 2105593))) (node (node (lf 13892968591) (lf 123151745122339) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 837765192095219756) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555735073) (lf 860277698713649172) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050817) (lf 801717702841729036) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838675991) (lf 1008919579315667022) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 8855256906177794457646) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 105014500917286) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 7305658340891777351716) (lf 3506479) (lf 3506479))) (node (node (lf 8117288054694580748428) (lf 100065222246416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1044957721042681906) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 891810587452260400) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 129749620490288) (lf 1204357)) (node (lf 1564823) (lf 117657408552976) (lf 1564823) (lf 1564823)) (node (lf 1513262256791076880) (lf 136354475212896) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663541484) (lf 1062972120760156228) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812045835) (lf 1116999919636250640) (lf 1812045835) (lf 1812045835)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410684874907) (lf 1004410478170505224) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389501021) (lf 8117306057544056471560) (lf 8389501021) (lf 8389501021))) (node (node (lf 79724123619464) (lf 1080971125167358006) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388647) (lf 102260219002924) (lf 12282388647) (lf 12282388647)) (node (lf 1876163) (lf 105013293219860) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 738671708118220820) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 1117015865977405536) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459221260487139394) (lf 8855446057362144362542) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742795) (lf 909832139498405930) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 8707664933691781955620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 8707908145663846449220) (lf 2483101701)) (node (lf 10805813393) (lf 1116971880478834704) (lf 10805813393) (lf 10805813393)) (node (lf 1089988771729391762) (lf 981902372551442516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 991347) (lf 990902975072010314) (lf 991347) (lf 991347))) (node (node (lf 24740957921293) (lf 1008895936929988632) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 783712102706954268) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 990866690986868744) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 15033172012) (lf 32439015923739) (lf 32439015923739)) (node (lf 893029) (lf 105014366699556) (lf 893029) (lf 893029)) (node (lf 3375389) (lf 81369229557780) (lf 3375389) (lf 3375389))) (node (node (lf 10537361555) (lf 6715317483540607893520) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 9298239977124063477814) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792478765) (lf 108858027065392) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260743) (lf 891803990382477350) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 819738698689380376) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248672326) (lf 9298276029010826690656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880279) (lf 1044957723190165586) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 102265520603180) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 138553499295900) (lf 891789698409218060) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067569) (lf 7231862344203410636812) (lf 8658067569) (lf 8658067569))) (node (node (lf 86321931657363) (lf 16107462768) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980074653) (lf 1117010363385823276) (lf 16980074653) (lf 16980074653)) (node (lf 7047274567) (lf 945846088077295652) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8707745989688981749780) (lf 3162407) (lf 3162407))) (node (node (lf 10478164980977407000588) (lf 1116971880478507024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979607051) (lf 136352327729216) (lf 58829979607051) (lf 58829979607051)) (node (lf 138554573168868) (lf 882810542271004722) (lf 138554573168868) (lf 138554573168868)) (node (lf 3260753) (lf 93463857463338) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 105563317338136) (lf 15637733513) (lf 15637733513)) (node (lf 136354475983000) (lf 630578720997998600) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615675) (lf 6051198663690790535176) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175854093) (lf 131954482479148) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 95663149137964) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106390194929471084095471648) (lf 1004393986301149204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248821441) (lf 76971183046668) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893319) (lf 1135020368882270286) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 9150422825756193669166) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 1004410480183771174) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309873) (lf 7305676355290286866468) (lf 3309873) (lf 3309873))) (node (node (lf 778273) (lf 8855256889685120040976) (lf 778273) (lf 778273)) (node (lf 44535523106831) (lf 138552290541646) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 1062947375842476080) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1062970465587003440) (lf 1204359)) (node (lf 1318945) (lf 136349106503696) (lf 1318945) (lf 1318945)) (node (lf 63228026200147) (lf 138555109113976) (lf 63228026200147) (lf 63228026200147)) (node (lf 942163) (lf 945864786217418822) (lf 942163) (lf 942163))) (node (node (lf 5033517067) (lf 878297595049787416) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 864776894657429532) (lf 59926403964965) (lf 59926403964965)) (node (lf 9224371956933029675162) (lf 1004413776705437704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 8707610875103090622472) (lf 16980599005) (lf 16980599005))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 16577388711) (lf 927847081589604396) (lf 16577388711) (lf 16577388711)) (node (lf 1892547) (lf 1004418175557320724) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 8707601874500905631764) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1004418177033715754) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 8560172045895129923620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1062960569982255178) (lf 4630618117)) (node (lf 12953329809) (lf 8855446040869469945872) (lf 12953329809) (lf 12953329809)) (node (lf 6241820755) (lf 1080987063388209236) (lf 6241820755) (lf 6241820755)) (node (lf 991333) (lf 1062960575552520266) (lf 991333) (lf 991333))) (node (node (lf 9887652997285959254020) (lf 1116982327987077144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 9150368772665060474908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12839492374438441861148) (lf 1004392886252634124) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 6051198665889813790732) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 113255335444524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 827429) (lf 882810541331480612) (lf 827429) (lf 827429)) (node (lf 3490077) (lf 1062930883168043028) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 8855139796094808195088) (lf 12550627475) (lf 12550627475)) (node (lf 13356277897) (lf 138550948364346) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630956) (lf 12818448432) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195211) (lf 1044926379994775590) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1543577607) (lf 878285499884830736) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 83568521216024) (lf 1368103) (lf 1368103)) (node (lf 16577650899) (lf 105014367084580) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 1044957723861254236) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 107215269134380) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161333678124) (lf 1008892084881096732) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 8707601870102859120652) (lf 8658034785) (lf 8658034785))) (node (node (lf 85772108734610) (lf 16912449571) (lf 85772108734610) (lf 85772108734610)) (node (lf 138551351525532) (lf 1080987063388209196) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040927463) (lf 1004423674189283364) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 990873288056635412) (lf 3326247) (lf 3326247))) (node (node (lf 14832345243) (lf 7084333429808762830864) (lf 14832345243) (lf 14832345243)) (node (lf 12175328519691862294538) (lf 1008911876090396736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960527) (lf 1004411580500721714) (lf 7449960527) (lf 7449960527)) (node (lf 3195219) (lf 801734197529428010) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9739988966106397196292) (lf 963877532305375248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 10201235480) (lf 127554490237064) (lf 127554490237064)) (node (lf 51133398278171) (lf 1004384089891045384) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 7231790284410349322248) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175837705) (lf 11678277678) (lf 26939175837705) (lf 26939175837705)) (node (lf 417829) (lf 1116988373152940076) (lf 417829) (lf 417829)) (node (lf 843877) (lf 81370236190740) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 8560090967907697573900) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 131954482479188) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705503264) (lf 8855301942174068244526) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16712016103) (lf 1004418176765280294) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 801730896981262372) (lf 3359031) (lf 3359031))) (node (node (lf 778263) (lf 8855274904083629555728) (lf 778263) (lf 778263)) (node (lf 100949364644899552838074382) (lf 16107044948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 1004413780731969604) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440993) (lf 945863679390810160) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p28264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4237fc6ff00211bee37d8010a25b015c895433f86d20cfa1a1c36906850d161b4834488af137c22b445989be116222dc4df08b50ffe27083fe87fb13841fe43db87120f6a1efc38907bd0f661c483d888530e2c21444f589b613d2278c4db09e113ce26d84f2a2330e3488c4f2784663c9a826c38d2099440e1c69102a2030e4c88050db8462436a1bfc6e706fd437e11f90dea1870e4486150c587224312866c631219942be1c890aea0ff0e1483f50a786d2429a85ac391216942861c390a0a0fb014c83e507986ea41e2830c4c920c10b061ba82c0858f0dd4163440b89d2102a146c25305190a461298290851f094c147449b89ca126a895c38d07450fbe1c883ee87d30e441f443e787220f9a82dc25520b510162748404880713a4201440989d21022190c373064110ce1c9843286a30dc41a8426d84a209b2149c25305250bce12a82f285ef095417b443b872610ea21ac3930869119e273846685f7095417d42f584aa0bd217cc25505f10a56129829487730e3c1dc43eb87220faa1f6c39107d910e61c9843889471394251449f89ca127a24ec4e50939128627284a0a0af0e4482b44fd89c613f27e3c38f1f8d43f61c990fca1df094c87750a584aa4292894c5e90c31449e0c791258ffe1cce41d87328e8b1d14100512389664412890c04307391fae40287ea8f0720ec3c1511f80e6087288ec5e90c25446e11e811a90671eb441951198a920e8a88bc5c90b9614aa7e3c07b0ad60ee2075c0eb01ce00ba1cec38507393c9e26d86e709e910de1c984369e473c8c793844f1f8d3c8e22384431e45445625a9104a2270dd40719078a05f111c81751118dbe12d4884910f844e1d0640381d30f461d02882c2332209122e0da867b083a122a87bd0f71f363c4c2208f9c89f3136c27c510d8bca178c295510b836e00ba41cc83b1071442626d8227096a13d2883c6b90d821aa221bc631027610da882c4db0dce13d4855837c8ecb1e543b2510380b20e8a880c131087143fe27384e308ed43f627284e7086543ee2b485650da543e61c98131086d43de87b8f19087a3c6a87bc44b088a3eb287ac393086d43ce40c871b8ff21c6a878c0d5056943be2d880b105250b161ba82c4a1db14cc2bb50eb8be217b42954399870a0e6212cc2a104b143a6299839ca1cf01540ad50e5982230742548c14873f00fc144425d849e0972144c539073d096629c8599070a092c04c803f051209641cf47ad8ff21eb212ec05104b9438e3d7872d8f2a1cb2870c15303a5101e27180e5080d437e0718118a1bb1b6c1bd50db89b61b8c20984f6a1b30e1429c839aa1af040450d508f8132423a86ad0b90dd21b4a869c38f09d2139c1dc50d18482033a867c09f050d047659b85b91831045e08e8207022d1f2e29f85371f411c4e29b853d20591c4626d87e70fd21c4c38887fb0f9613dc0fa83fca19b04ec21d431386d60c4a865c039073601fc38bc7170f4d0dfe1b3837ea19300e41cd4075871e01d407783b8a18f092c1268fdea18b029c1f450c3837a06e41f450c18826103450950bf8f2e1da64268768a17b082410c811483a3136c27b81d121771ff439cc8490e7142e6340867f0a5542de11f80cf81c6046a065c0cb002a033a85ac0a707d542ce2d683eb07ce009c343852aa1630e3c11f811b00ea03941dc507389d203bc83950af814e0fb2856c5430b4a1742855c79f1007201440150a9847e046a1bfc23306fd429e33d81b506854296318813b05ed428e071823f0225421e28790870b8942862ae80690761427e8298081213b1d3c38bc8430e2d185e2f48616a1371a14369509983da033284bc6eb0d5142564108750a1271f9c426872ea1231a5c2e2508f8066040405e508d8d4e174a845c29720a542262879087903a21044045085869a0872841c5c521031ea4410c83510411d860ee821c84b309643b047bd8f7a096642087a4833f00fc125829d0a8209620cbc19f032e087283fc53d0086113c1cf507d8a4e14541d1507b8e6a201441e50798bd20b120b2c36b02da193c18a86690efe213441b415f82ca005c0af5077a0ee0a941518e74a0ef39ac1538e9aa0eb029406245c7872241d22e1c5c70a02170a30dc12b043a06640ad46158c2a1aec30d50758b6202c41f5412d8a0615d2095c12d02560872836c559000e15dc3abd06d0ead41ce2f9840685870dd41615071830208723afc4e9080d1c3e387875e8f731fe43dc47b190821ef237ec6fd0f61001e00380010ab20982837c7b120db2104409481590821d823f1c7b30f7d05e60bc821c8e0f1c1c3f147c58aae0eba380c70110291ece38087b28ec7151c2a6854b206d0afe1ba82be8e171c2c3e247598eb2210c3b1506b834e056a834c8410ead419e127825ca0cb15642bb506390021ca641587288baf08dc06181ee830305f40c0802e8ba7175c28985d282ff05fc0bd802e82eb05dc0ba802ea0c31a0c0de849ea0bf0354167810ea0bb185c2a1861886fb0d9c1be505b825e0bda82cceed1dca0aa47ee4eed854a0a8c14b8eec9ee73b547c682a11ee5415e0dc81bd07d9415618b8332a0a7091c12c5051a0a2240c167888ea0a30b4416d8868a09f01cc03b821ca09b014c1d1504b809e058a824d049209600cc01b8ebea097412473b803d1cd1412601a803b008239aa823c23306f5) (q (ReplayFast.packedGroup 6 0x119a903d12509f1427e33a909ea40b08b40c9520382da05bc584413982da47fa09ac139026a08727d7c2a71f5d480654584b7149d47fe36f918b845a462a62ac013003a03325dec3710376087213bd14f177a305c13b840d17e909de13b8c1a986747fc62a8a43081e30ca8ffd1ff0826104461851ff9482103451651fd8be603bc20451c5a38a2d92419c8330c9147ee14e8d36877b0efc1de827ea39b05cc8e651578506455a8fcc1e1025547de05282b2a38b2d8420989d6a27347141cd4bbd84ee453c8fa823722ed0ace2d3829084ef1bac8b091f706b208dc3758277229e0d5c5de8c1717ea2e245eb8b3b0466178406e8283059244e485f82b2a3ef453c3758c17143e103c8b08bf4a3eb287c60b8413183547ce0d884af21c147c60b9865104021e1c18950638462418c08740f9808e0312036c4db02de01b427c40f7835e0da411180f9039e03dc07f87378e861ccc0c640f98e761cdc399870d01f206328f7c06104c5473e2f991cea3db0afc10a8320a3d70bd428a825ca3d316bc14951e78c8a30028f2c1d303f206328f1c6750d314786169860ca3bf064c39a8786a2c7458c0ec51dd87f61f363e68800a3b70b8c19051d985ca429a8eac17323a9475e09782f2a3ab137c1b4865105ca0c4c3c4884aa13f1b6484f51d381d60b128e8c393072212728e7c0ef058947363288312a39741cc87790c8a1e343c40e746f78dee13f28e4c7330e85471e0d3815ea33346641ef50c981de43228e2c57723871c043d351c18122046a8dfc053223101ae024806b005d46f61d98402a377083c08d51b98e661e6c1be51b7876a10128d2c227029246948845131846644c28dac04b2367152c83347ef8fde1ff28d8c37d03aa46be39f879ea35b035c086514f8dda453a8d5c6f322f146a603e83ce83731f9c3fd84f8836f06dc0dc802ea34f13e48d2d1250329208e3918822a347195c36951a18bc20fea315c62b0da5467e2f082b2a33b0154833519b8e021d3a8ccc70b0e91465e25b86d909ed46562d3828e84ef17a4071861904ee046a774c2a31dd105e62738178a3271bd430c519182b2055c017427784ee41e21a2c2830689463e37b823b09fa07b486f4281901e1fa422d41fb81a207ec140518d80221eec1d8518b89f244940c9518980fa461e12f827ea30b0afc16285ed0525460e3aa87aea0c7418c27c47258ed21c928c0c37b21ba064a8bfc0dd07f945f634784a2a2f717a48bcc5910c3145de0489158a2eb024485b51738ca245c60b9845aa2df023411e8112a2db3b6477482971ded45ae16780d5227945a602780c6a27b0df489e810c85e31a24178516781c2046a178c1bf05e20d428b2c09121a1458e39d8733031d45862c88fdaa2bf152c13f515d8122045a8adc5910c294566072811aa2af06d433d8344a2ab0a441a8515381ca102430c83c5878a046a84fd09f09ed454689e837ca29f08ec26584fca29b06f4250514b8786046a874d0e90c1945260e1868f0941451e1d9840485030d1414082c2a28b089489f5143a27245063cf880309f144fe372837ca27b1cac3cf513b81c60b0a89cc6e706f944de0e68f3ca26b42ec0ea513381c6432a898c6e706fa42ac27b512f814e0332417c7a1105d43c639c8730a1d3433c27c50dd8e6a1e7a867c8031059432e2f482c2a19317cc16142b58bc20ad239ec7290e7942ce38387aaa13f1a6441887fca123418c087508f8f5a1d223b2c7650e95422e40687fa80db1c343fd406b80d601b410e47098e121d2282fc2011021411e06b810e9fb7179c30c485788863cc242acefb20420a847ed48538bd20b02428c13b0c620be20e8c22703a1213e1c290ca909b00dc84f48498a6e4242245c4dd0915211e01c90e887470e441d1484386da43c2420c36721b90a261c2828890770e1486448358b3e433a415c2a1211d1f161c387c4900b0e4485947f98a6a422a159c36d05650a1e125828687c30e241f047cf845e417a27bc4db09ed0eae1c383aa87630e1c1d8431586d60c52131c24904c509861248260856b0db415a43dd87120f72188c36b06210c3e1b5830e86830da41a047a386ce411a1bdc36706f50de61b3837887370e141cd4397870a0e5a213c38b084d0eb61c383ac875f0e1c1d7442587161092215c38b0855123626e848c87f713841fd47478f461d1a3d0c7a30f411e4e3d187928f131e8c3c44201900a080239fc8050e7d1e5640287ce8e5720143954735900a1cd2008c79500211de63ca87788eab1e543aa47238f2a1c8a38ec7950e391c263fc87088fb31fe43ec47218ff21c82414c82b10511f3641587cc8edb20ac3b6477d90761df23f4c83b0fd120c642488468fdf21243f7478d90921e323bdc8490ef52036426880c8e1b213438647e7909a1f9a3e4c84d0f911e2e426878a8eff21343bf4825904a20c23fbc8250fed19f641a867c8feb20d43fa47d5906a1f523e0c8350f811dd641a87748e3f20d438f47d390861f4a3b9c8430ee5202642088088df7210437d47dd90821f7235ac8530d69212e42b86b4908b213c35a481190aa1ad2407c8510d69203642586b48cfb211433e450f901a143a405c80b0a1d2026404850e8e9720442874749901e143a100c74904011d1e3a582008e871d1c100470d8e860802008c70d00211c2638480108e0b1c1400847038e06) (ReplayFast.packedGroup 6 0xdd41b7835b03da41846ad86a9215e352c23d8bc3171e0a0c5a44c7586e20dcc17a851524de31d412e8cb498eb0dc41b982f305ea14542908375004a0a5430e8ce91bca31d412e8cd098eb113c12e838500de0924662827904f6166463a8ce3108e15648474ce9a30633a41b8837323d5460e9379182a48f41a4130518386e20dbc923835c9bcb33e429e85371a7e33449228e1299f314fc936926f19f20c0c65a4cf9860633e268dc025018d33e61b8837305ea492468d844319fa14846f28cf9008a0a5c8c152738d4e1752938c0611c7d49be1b8837323ad37961b883751bc949b61b8837323ae49ae1818d06a4d30aa482952678b322122932c47b07bd425684a85c0a47b018c91e52638aae49862ff8574a4bf155c925525d810243cc2ba524b8c1215d291ec3f3075d431e37e88130ae92dfe16582d516fd41ee2ab8574990f186408c8609020628aa3f1c7e307b901be643827500dd392e0f380cc9c7f00e471f4e45807203fc71fc39d0e2e020270fc1eb02c501be643826f00dd37c63dc87489bbb144412e4dad8026419a1b2c51b0ba901be03783651b5a14d42998d3e9b5b38342a08d6086cb01bc1b28c869b3b1e0c3a14d8f8d9e1afc30c45cd8a3617326a2d07b031d317e2d290b486cb317c1b24c8180c6020a62fce1f18be387c92c837306de363c6a28d3b04e6320401c80630c42492c34886a71ab611241ce87af0f561c7441280831a2219226c7c0451c3e496417f8ddd1bda36b46c787530e9e1eb4380839d0c8248e26c7c7f91ade363a1b2ce1f18be0d946b08d6785fe37b21b2ce1f24b236746a28d671a76188413983651901367670f925905fe01146ee8df11c7e414c1528dac98bf34fc311c2ff1bad0d9601c8c5f0aae09341c283650c46352c6ce8d330b3220243d290d89c7f155c3a787010aea18046d64e1f86e20dcc1ba8e1d85ea0bcc28e801f04d9379605282949bc3026405e4dbf8f4a0e6a6d3d0530ea61eb41cd46238072155c0318387049a165c1cd87a50f5e1e9c37e88090e3a188a6cec37106ea365e2d880b10529354630085749a2f020c2bb8d11830e48f2311c7010f8a0ec431386250c46020c2ba85770bb6484436e874b8fd62042037cc8724b20dc41b983750e96144429685130a2a15342a2854904da016c00e801f00de0bec688837106e60bec1ba82951a2e377469d8ded1b1e37c41c38557048e00dc2cc829f20a61d3437e88090762187c6f04d179b3a345c17f8d609a2f0e1c310824d06e20dd414a85571aa21bf44048d170f8a369c1f8859707d6365a6a8c8130aea0bfc6b385ff1aa1345e2ab83871a2d367617f8d449a2f1bf440487c50b3e16641f883eb1c7d344664082ff191d32ae8cd857499431664404474b878e1d2c1e48cab19421b3c35f912b00a642f463a8c8d0c3218240818a1c999b167c1ee4a19802e44aa3a5cc8724b21b3c10c837306ea10243a5912b00260054136851b07d51d2e643925904321b3c20483c71b7e114403e86c706e208441b98375220644ac0098015002e00c402b805304da42f428d851d0aa20a5417d90f5199a128c688809b07122864031925d1a2e431c7258e451aa236746f28123002214d42cf86270e95286670e8e1f0202285420e8a189b7f01f4643925906e21b3c10c837306ea440c8958013002e015c02983c704da102485e851d05f6333492f84691b7d497608083f3142536fe36786bf06ea0dbc30c925d13c2286c50e90c114060b446df525f942e497607f81011b7d496e38387b6a13b42748294de789c203741004de188a243d46f34d119a22352c17e8de0999b32d466682fd197549661b9837524af15ac03d826ca4ab007413650af8b4a42ba929c74d0ea61d443d8872110420f7405e84110b8146be8d781d2a4a3155c1d5524f891e42ba926c09f0b3e0f7a2dfc6010b7d49261b88373248704ec31882fa9b0f15148264d8386e20dd491f4d6f86e20dd48ca4d2f8a5e33d630085c09983079c1ad4c87a48649249258c870d8e0dc435f836f06b607b43544c879ade49246c38cf51a5e1b3c10c86bf04123304153827904f6321c0898d830c2603fc30089d4a4970dc41b7835ca4930dc41b7835d19ea34bc923d24506e20824108836f0d4e4902922c54b04b9490e921837106de0d6a921c37119ea34bc02a86c70d7e0dbc833854b03d61aa41ae4d73813202fa67accf505fe35ca920c1ef06b548fe052828c85d30ba4404523d8cc60cca91dc55700c60ec291cc55721d943e622e90f8a46f189c0948426a46b04c40b04cf586e20dcc8eb830319e948ce026912aa3c317748f0523186d219dc406522f8efe1e5a89ec6e5045e0b6c89e522d808a460e1cb918320a548ae1298251058148a62188466a44f1bc4912c58f0c2518ae317862aa447193c1728310a4431bcc90fc24109f9468606e91a0a43b1ae43648612a43719340b7845aa3bb08c406b91dd09f14866030803901061c5c1cc52178c9a05bc36f822d031e1cbc39a87e7107a116c33483a50ade0f3a90ac0df01c200ba37bc2430ded46b6118840f2359484e3288173062948460b7864d08b11e3e3c1878e908b1e34422520f89f248343c48806a26b089c0d884ab226a13d2906c16d0c9e0c5276ecedd05520a9c7c54edd9df60a9476e520b9f6240841518f0c823b047460a52098306))) (q (q (ReplayFast.packedGroup 6 0xf7c3de8288a3d7165c3f087070f821eac1ef80030511433e09791ea909f139c95a460f80e2434a2fcc4a525a616cc36686bd09ce13947268611257a4b442fc92b325a630f470892b9219e108c210860f195e213c3d2828900860694694484fa5a630f470885391b4a38f42cb838909ce13a43d883dd07e638ac7e380711b0a434c12485511011183e9698c3d1c2214e46d28e3d0b2e0e2427384e9007220ec3d287b107ba0fcc7158fc71b0a092403086fa8bf34af49698c3d1c2214e46d28e3d2572138c274800907aa308c61285f90c0a183c511884f011e32ba95ed2d3187a384429c8da51c7a165c95c90cf089e34a49488e57083a0694657803910761e943d787b10e3a0f7c0048082a52f113c22192bd1a5130f661e929725af138c27281ed099d4a5e36692d30b661af43088e4d25ae395c86792db083a369471e821b09c6082c2749297184630fc1f984111c564b7451952978d9a4b4c2d986bd0c22393496b8e57219e4b6c20e8da51c7a4ae410d820b252e0fcc206840f1c5628d496ec3bf02294a5e10d820b09d23094209929714454b6e6d28e3d09ca13a41dd8e2b1c9a4b661f98beea5a313a42728c2109c630e436686bd1c9a18449684c3da5ae395c96985b31b4a38f436286bd09ca397c354843f08f61a5c61e52d789ca139c21a90fd25ab145450c43658a220d92969c4e709ca4b4c959ce570726433495952d39cce4b4c9298e5ea5a7369471e847b087e4b3a968c40d18754b3e2728bfaa59b04041f98a26a597152489650658d224192964c4e709ca113c2238e111cae446400b84349d331b1474c4da59b4a438c72b52678542499a871c4e709ca13a41f483e7004a148421d4da589ca13a46d290c519cd36969618da524fa399c15090e31cbe4b2434b843f16a14b2693e90e3258f1b1435e86a8a1c7438c94c8d28a58b1c843a99052a587139427480b10b620fba871d0e3258349f473350e3a582438c9588e10a1c700ec091838b088a438c1cf52c1839a397c0e392bf89c6139426744d38d22134a95ed2911cad4aee34884cca573433c27384e5150629fc20e92b79cae4ad621b92b3a52237bc1808d28a563139427483e907ce0054289912aa55f103454352ad81b2036c37d52ab8416084c954d289248a07ba953c66321fd4a9627384e525154a8e1a3835aa5430c84199529f80ae058294ec4a91515420e27284e9218a0f9c2e383e924fa339c2ca851b1b4a007473390d3054238ac1c3853921060e7a8cfc0dd233d4a6e27384e5180a12a4606529989ca138c0f584cea1c7438c0aa50cfa19e1b3435e8618a1b71b3435e8612a19f138c2738c07219e139c2748e4d081a2fb238cc71f0e31433e2738c088c1f1b8c20990db219e183a422c67b108a476294bc08f02294a5605285a70ba60d54149509da13a0212949c1310875332e6658ce6a523139c272928d826210d2945c393219941960f584d099974a2c299839b0f4a1ebc3d390690e3a1c048328cb919960c0c65f4ccb84f209bc6658c79198615640308cbb8aea32ec0405065a51614cc1cd87a70e02419427184e70cc61ebc38e929108ed33669468cd8a523139c2748187034a31e4640808319b20184946cfc719854a2e0228043197e32e4944c54b233949f627284e924cb16941f3525389c6139435384cca0cb14cc27384e9247233647e390651985426e375909aa45b470c2ba508980d20982747c09b24c939f673e82ff060239da73ece7d06063a3a830c09b0b2e494a749c5a71d2d3a1e1f98a229cf30c5c1624cab868e43ba23cc347062e0bca026c47900b2013402b8e770a7e32ac74483c71d0e39e473d4e85884e002c1d84e81a11248b273cc059009a015c73b82a90062180482987510e9e208438085750a0648b47414cab809a015c1d09061087e3a146558e931cf132ae02b804d07763a041e38e870aae3a0c02c8e770a7e00c473d860919561fe2939c74d20a5418602b804d00a639ec08b927d1d053a6620d84a525113a5e1a382929d271a9c94244799d320164026830307423a5c8308e930d4e4a14745859f08f213342238c030c7a11c4600447980b20134749809b088e187c091847908521f843e083dea0c316949394e97809a01641818c85088e0e8400a841b1d2e0734946928b25220fb48308acea5233a5c20d8e9308f62fec947c68309354a2e74b841b25154a3674b841b0baa4a2e2d185a51d264a2624d928788f62fea942c5a70ba94a0e2d385d0a503196c295527f8a6a414a93ec103142949ee2d283ea9d330f1c223830300b2013474d8e9924f617fc74a527b8c2a2ffa93cc5b107d949de297926324eb466c8294097812e1bea936c1a92493067410e523d837a128a916c5ff0b8148262ac806104c147ae1a382f8a363026c2cb83dca307155c03183ae9bcb155c91e4d5b8ab247ba6aac31705ed352e32f92088eb71dd43ad4d3b809e058c699c0250199340e247910099df00940644c7598ea1b446774cf9844a46c2677c2ff0606340a313c1290c4d33a62a0922c998b1d5482946278c4e10a2660c5a50ba932ee1698260996b1e8441f4c758da234ec65d837106de0d6c0f3830119dd2f0e1b8836f19812e3e38787ae8da333e463a8cbb24920dc41b9837506de0bcc8eb82f5004a148414a8d3306ba355469f8cef088a1b1c1b886d10d7e) (ReplayFast.packedGroup 6 0x1ef41ce4065829a14cc9488ca508920f0c1ce8e230f4a1ec40fa83dc801b30a4007803f029a14cc94884e309b213942748503001a31ac71a809b0b361674224839d0f4a049c65281a50786388c140806500ce391c1f98bef17e229f424184ef0e1a1cbc0c94281a5220f0c71186fd1c6a1f140fac3f31c8d049e948812701fe37120b8c57701061994333874b2421049e22480d9007e14cc1ce87af0e46072c3d3870118d6136405d81c921da38fc332866700be417a06cc53300ba0a02006c50b0a0630a4007803f029a14cc27384d909d210f41ce87a50fba05c463484c1193e036431384250852003400581270e0a07d46bd83ff9f8e0f3a140c0f51c7d072e01f81cb01fa02ea0fac7a520d200fc6ad82610d2603748f840d998d200fc299843d073a1e9c38087a520d21bf428184e709b213a433c847f01b2460c70d8fc71af601846ad8261243215dc71f85750c9e17740b6866701ea03f482f40d998d210f426c87370bbe11fc33c803f0a6610f41ce87ab104a1ebc39187a50fba1bf428584a90c921994333880d10221fec3ca80d907fe143422a870a81b307d406c828109f114363ca820109de0fea260c17118d230a4007803f029a14cc21e839d0f5620943d287dd0dfa14342858503070a1364260867908fe0f0c70d86b50bbe1c2c211845308aa4ab439b84a90c92199c408820109de38c239bc4e317f91c2e28585031d090a0601f84ab05011ad61e18e1b034a01f463484e309b213a41d583af08aa01947188bf114fa13bc39b44c1807e14cc21e839d0f5e1c8c3d287dd09ca13a4214800d023e2fbc0d2804909c61394718815b181e071c140c40f017505c62858c29001e10f401f814d0a660e743d287dd08f610a42128171023e1ec404d83db0f4e1c043d587f7104a1ebc39185030502130487681a709c6139460792171505130604d84e309ca01f402481a5098219946078a8323fe06441f986958e5e1f9c22d44c18c921a540ad81c7017e02ec25e82a3081e035c83142818a1630a4007843d007e0534299839d0f4a1f7423d8429024e10940b8811f0f62026c1ed85970f561fdc41287af0e4613642608049034a0a04324869502b6071c05d84bd081e035c11884f90ff61c3462e928918e10a060d28281078635241f98d52898330a4007843d007e0534299839d0f4a1f743d387010f561fdc2818577034e053433386650a1611ec214811f050231746214281a1ce071c31e84c0801f4a440a68dff1c0e14c430f847b087e0a043f28e2b001e165c35a8e10801f11ec1c48e8f0f861c2c3838749001e10a2715c4e709d215642ab8c639aee3f1c6fc47e59bfe139427483c31bf24b6470046b589b2318c2cd814d0cca199c2ce86b51052165c281803d087e11ec30f85310136310c3f287df0fc21d5438087c10fea414c2ba83db0c7a0a8c25d840d0c19310e2cd84d90b3a20443f5847b084a10a40b8845b074a0f3a349c1cb01fa13b405d4281a522381c0a6809b18c613646218ddb025e38ac6a18247050216542cf8d950d9a086c1a382f31cf20a3a140c43f08f6187c29883891d1e1f0c38588250e0e1d2432484250852154c2aa85570d261a540b882809c57026c298843f08f6187c1c48c6309b238f42128429001e05c47158e8f0f861c2c41287490c92154c2aa85570d261a541404e3d8fc21f041ef8e2b8b2e4a2470b4c43887e11ec62187e10f820f7c2cb82ff1c23385c9448d428e070e2462181290e0537be241848120bd36fe27384e5252536969488e52985330a401f8033007a382c6548d5f0a9a48ca614d2911ca6187c0a685311c72026c6df8da52596382c22184e709ca13a45fc8bfb17d60e7421183d318521e926dfd2911ca6053436686bd09ce13947318e490c2217fc6088c09083a2ffa6d2c2472512357a6b2c4e709d215642ab8d299b023f1c7134c298f620e241ee86fb1012016c1d48c2899cf1ec46df4c4789c613942578c46995f169c2e74c47896a303a621c47b0c4d30a62a890d31c4d284e09782f88e33139427490c48e0b13942748bee87eb08b43a383f489db1c6404043f587ea13b442543a380d215741d7414d9aca38441d192d71cbe053436686c50d7a138c2748e4d237e399c35486110d2e310c614840d188d0e8e6b28e110792359470883a31b491c0e383870487470e8c6b28e111c9a0fcc1dd8e2a8bf3139c272843521fa007c28e90d2874732bc673821b041613a472681150202284a0a6c38d0bf2139c27290831a52053422381431cae433487e8435259237bc28a907d002e0eec1e48e67049a0e8c6738e4d1c5632bc71e838700c6026c1f9870323d71f048d850838436082c9488e57087e397c96b83bb0792339c72681151c5632bc0808a2507e636969588e3c944b139c27284e9144a10745134d65a52e369401c8caf008a09e46b24da58a7a17e41ce87ab104a4b3c6d2861f210647ac3248303028e359495984e31cbe12a434b8adf2556399a959c691256547ae2fc8187254d420e8f58d291b4a4b3c31e92b51cbe11ec8418e3ca56b07ac2fc818702bd47ae6d2861f259e14f41ce87ab104a19248f586911cbe4ace27184e5099947ae23d8697258238f26d2c4e7256d30f63f48742909f449c27a45f99b4a38f49698597187a38442fc8e5f109e395c23d843d23d6187c214800d000a)) (q (ReplayFast.packedGroup 6 0x3c0068cb907cf07ac8e3407f90261bf48504065849614bc650400f8d8a1af403f86a900ca01fc006800f07ce1b34362821b0426079c12e826f058a0d8c1b085130a2a0cac19190e720b600948aa43e799c21a5c676439f85ee0d42007c06500fe003a05fc18f017343741bd400f8d9a1af4309814d0d9a086c137919d058a14b428985150a9a09e46df800f1cc637246c08e0b1952394c300806108862d9c5cd82cb1c7d003e10d86cd058a138c27284e907ce003c05c80bf0c02439205fce4308f6396a05ccb5d18a60b345ca400f89ca36f40078dc480cb01fc006814d0d8a1af427384e509d232e40b88d2d1a4614bc3548697218a34541c4859712be258c609847b1a3e433468286210a1e2084032407f801a4a249228cb8801f11ec609400d801a49f4006814d07ea01fc05c92c319f614bc9588d0b007e003a05cc07f001a4b0c67d83f51a4610849588d0a80ff0fd405c800d00fe05349618d35017e357c21092b11a8502fe9618d352562114c6a1407f829a0fd400692b1017e4a44961807f073e187c2298d9e873f4a4430f8e0680ff4a4429792c300fe36547158e0704960a842cc838b1d02380203fd2c308a60e7c331807e88a700fc297800f873616641508099007e003a1cfc52f073d0fde8e190ec873f4a446cf838509c61394221839f0f5620948328648817f4ac40a6852f258602fc1fb8da11b2a0e149488d9f087a0e7c3d588250c3e1a5c32443f7a562053494883f6884700fc1c285990542092c2878809210e1c7c3d28d7309720e7a1fbc599049614bc1fb83850842359472984430c3e423c1cf43f78b320a84125852f1c0e38ac1fb8e0a817f4ac40a6852f25864a4405f8d951c0e38ac705824b054216641fbc38b0d2e187c84340bf8a5e4b0c01f839b0f5e1ea4391882107ee36840d380bf054e363205fc4e509d221242ca83ef012a009405f81c721cd0fde150803f25221084729861f07ed10861c2844924ce42041cf43f78b32092c297838507361e943d48809104215c42e043f5801a34b405c8d6b09ca13a41f38513233902e6006814d07ea02e420f83f721c6396a20fc4e709d215642ab83ae87ef0fdc29a824709ca13a420f859507cd0fde96183f7007a14d4939441f8716187c40443f980c2213205cc3f90b32026400692c307ea0fdc05c803d029a14d412384e509d2438c1f483e71b8a007428d90d31b72155c1c584e709ca13a459a8b2f1666108c1d484210e110fe600692c3017236321fbc2a9053a36aa1fad27d001902e6006927d029a0f7c3a787010a6a003405c81711aa234b205cc14d01724a441ef875110421d4c3d682a3007a14d427284e925620f9c2ca8cf51cc6396c70b843d073902e60a683df0ea220843a98721054600f429a84e309ca13a41f484cf099a0f9c04a81c70d22165405c81030b7e393a1efc03d0a6a0a8c82943dd8a9a440a1e9c3f30745003e27184e50f5e1ea439183d2801b003c94c800c87a7208405f85c5038e134a1d7ce2f1f8e3622140c5a7052507d62ac8557039734c47e38d4880cf0e2c2218846801f34540078d1907e6346405a814d0d9a086c35e820b09d2321c680400f9a1e003c1dd8d0a801f003468a800f09d2139c6878fc719ee09241c4814d02e214cc01f839b0f5a494c69685970e92187487e8d1f083e019a032c0650b79019e68a814d09d2139c6878fc719ee09240b8803f0a660e743d683890e921ea441087a70e0201942de86350ae501963008d00801f343c27484e71f8e33dc124809b071205340b885f91a3e494c696852f0b2e187c8cc400d829a00346918d15001e348c68580b50416084c0f780651a46342c22492ce80cb05c42248531007e0e743d588250f4a1bf41c48c5b09ce1364272847b0902347c1c990cd1a0a093431080650cca199c404859b07a620443f581cb08ae116403383ae8397138c27384e9185a12ac56e417189ce13a42ac855719ee3f1c68740658c42138c3248691095212c4573832d06c5003e0a6800f1a3e11ec68c80b50436082c27284e907760f246878c7f022a4b32007c38d01360e2427384e5219a341487e8435049a147428a811f003e48cc8698c7f1a1e346401983f300c61bfc3d99182801b02d410d84e3041613942748c29001a4a4400783bb079204540328e471c4632941f98101144628a42538a2680cb30a421f8064824f0fcc0808a2480cb30a40068e99001f0194007407f834e43fa032d2911c6a10fc63480b50436138c273820b09b2139427481a71c620eec1e48e1b193e04540808a23135628cc5188a2f07ee05bc33c847f08a60fd2007d2911c6a187c0a68531087e0e2c06c86c50d7a25143a487b90e36003c2a486a91c861a5c601400f9c6231a405a821b09c6139c10584d909ca48cc1dd8c9f022a386c0198101145e018c8c1845508a60fdc03f8a33146211fc23e83f4801b30a40a686c50d7a4a4400783850a6600fc00680651c6a10f430f839d0f4a036440482471a9e4a243548e430d2e257a06cc4e709d215642ab8d7b1f8e386a032c03f029a14cc1c2929109ce1364274809b024e31ac0328449108e03643d287af0f4e1bf483487b10e3a1c8c38083df07ba072c24081711c463f1c6bf855900c2356c13092190aee15d432785dd02da199c6f741718aae018c1fc81710761049e01f843d1d1e) (ReplayFast.packedGroup 6 0x113c71f460b8c1619a441c8826990f038c15f4829900220a43054c71859e2bf25c0c2d7059a2e02635c6091f5531a607182370235319e8168ebb18b63f3a631c1e91a75093604d824c98c3080c107811298bb04cc17b4c5b8072018490485dd0101001e2ac85751026206483487ad000e0e6a629d22d0735310e11b81128e0701843d287af0f4e41a438e8701197509361268702987b137c8f84c3b845a469a036c22d00d91c7e117871e985314bc9304c218a5e35425cac4a9213d2d7620791dc95cf3b749054ae3845e45aa396c55f0e59121e255848695bb00f49344ac98a66448253cc3712135294e01f839c949b14bc9314a3186da379a517c6df02c9115e2a0845690170a844054a27806e49fa512c657245128661139196908f0e144234835849620d23d1c6e70f45108609f8420802300446c249658206041c735496384aa094c4afc35d128b0d8c459c1bb06a122c6299883a9093014c89748118a9a0972405c0990b320a1a3fac48f07d91fae02a8e1e8fcb04ac0b147e1809206940b047c38abe158436947bd8c9e0c4a3a5c0a501420b0a3a4c4f70f9a0ff239bc6c90d8618cc886472d8b42150c295471f859e0de485f88428e0b08dc070821c8dff156413046b586060bfc7a2467985fe0c0c7a1466785fe0c0c7a446658c560be231ac4e901ca08722a8c20d0aa1189e115818e8c1f22c4459852a8bfb1fd43f045f994a6053c57145df8bbe054c0a38a788bbf29340a78ac88baf08a41168a408b37186413f85e504d9155692286148aa717ac2954551846e07bc2eb80c102e9143616b91448a13035c20885db07f9141e052829289a71aec36186a8890f06c411381d4890b0b5c16d89d288470fcc5f9441fa5aa10d20dcc6df045a06e490843d786060c0469e43af987e30ec36f9134824f309461f840f146900462b78011001a003c0b88cc31a62013c17f84d31ae900460938059002235dc2b783af0a660e743d588250f5e1c742428d7f09c6139c30f83d70d2219243318477030e06ac6408c8887af034c2428d7f002235dc299861f09c6139427484cd1b020fd46bd92c324fa43146b68d890846330a008c4851afe049c02c838701a613a4298861f1afa4ac46bd83f312ca0f246448011230616546f84011806a016403184851afe187c298841f024e0e1c06984e509d225948c18c210f761ecc008880b012a0f5c1f78d7a890b139c2728393219a0c046ba441f89ce139409181211afe4a2c6ba43af808601140078d30824f0c0c09383af089e350a1d7c44f04de35da093c059083e153428a90fd075e4b5c1e48126883f48cc02c84e709ca440c8268127143210d2093c127088e3292093d2b10436082c1818cbf1a9e356408a81271aa50ebe22684471ca505563dc875280b30ebc0e581550a66121c02c852d225505560aa8d79075e09bc0e541558bf218d42b783af0396003c22385f90c6a0e3c0aa856f075e072c007841f090a189c01a86ff09b20e2c28386630cca43fc0c383bb090e1c7c4234507890a189c069857710321eb442383bb090d072e27384e903950ebe28484850c4e034c2b78551075e0bfc181850d0a0d154601b85351aa20a9440d875524fd0ebe27384e9075d142627384e91b723f1c6b8448789ce13a4631441f8246048420f86350c62141a242c3c30d69107e27384e5023e048c21d863483eb079c8b4415589ce139430f86210c6a433428340d9862e416a069c5510ab2155c06986270c1e1ad2069c5570ab215bc069800d001e05c42ef81f5034e013c17f8507025e166a069c5570ab21c1471580390dfe155427f850509b2113c180839d0f4a1ebc3ee872d0e3a141c952863501a6048c0aa40d38ab2155c1808507254a18d43828e2b007213fc227839d0f4a1f7428281410852062c2ab85590e0a38ac227814101a61bfc0c484d90aaa141401c84ff073a1e943ee83010a0e4a9431a842708b61fb43a387e90f4e1c042a98485090e0364407927d0cce107c2fe857a8a0f139c274867881a700e427f839d0f4a141c284805d0df6034c71f471f8f4a1ebc3ee872d0e3a0556213842902aa06c404280830446017c02e8c3d08b51c1638f83bb0aae1564181870503e91c7e2ab85590ade00340b885df0e17079c8e3470584de35e237fc4e709d2319c7e38c608d6b09cc6bc46938f5220842de46799bbe3f1c6ba463589ce13a46bf8fc71c45189e27384e919363f1c64445df89ce13a466c450d82e2069c28645dda0d21c52286c171025e14342dfc04f0b37079c0ad450d82e20034665929f19a9142e29085150ba913be0528e9683eb139c27481f489a704bc0f3906a8983029414844b9825e11f60f3904a88ab079c0af44538e3a1eea1fac43d250d091e6658cd482e3114c272800d19720fd469690af1a2a0e240a6800f19e614d412381711a321154685854908fa202c3808d0108ff14d4925447d87ea34b436686bd0b2a18642e8445588a613948578d15071214d41238171008a0e6c3d288090b2a167c67d80a505260bfc1a38d0487eb003465c84e509d20fd40078cf3048e053429a800d1972115468c4457808a0e6a22ac45502e2114c1c4850f104217fc2de869725ae348a22ac5970b3234549618cfa87eb431468a400f87ea4b5c007445389ce139430f86211a3e4a2c6824421801e0fd40f492be87eb)))) (q (q (q (ReplayFast.packedGroup 6 0x367e28985111b3d01e603c9185210a0afa748c0131cf13a3e3ac82609d0b1d743dc90a08eb709843ad82dc9d03134c1b14007800e399a73cc0a303ba0332733c58b18d5397e23984710665395e57682d3138931ae72b8c6b1f61395e30286011f51393e07f89ca9c9b018c71f4aff95fe2caa723cb1d1c870b445794e01a41a48bc1bd4aff85a22bfa6bbc2410a2614448688d789aa3041c71f4a9b806a3a424ecc34d015a46123bcc34d0525001e0038b388b3b08ac3bc410585a22bda003c0070b3a2a6c4ec81049a371b3c36682f705ea0d24099821c93b30e0413c825b04de180e6bb8cca820b09e42a381050c0a3ae2082c32b14b60cb419583231bce096c30185470a2a346c0824189812a0faa082cd51107a20dc39a877f0312190431e8e01020a08844d9835913b138060c7816d160d06260c481471c0203fc4e289b31c8e1ef2700c13f1c0218f418082f50f7a0d545884d1b8a8e14546b28d1b1c8604140c58221138a3d244d98e4785ca0d4c4e34e438c06354441e8735106e34ec3bf8e3d82da36fe0c783010f793546334864f1a7719045834a9b800e167413c86050a8e2a6c75c4b0983d6057a54dc00704b609e413786c91612198c6a88a9b163a0b445a385130a2217d452a8c8981ca446a54dcd51000e09bc13c825b1612198c3018b1d05a208ac1bd879f0e7e045c28b85130a221b0c36686bb016a34ec2fa80e50aa21aa425281ed19122a6a6a8c0071b7e2c2262ec0a5057d2c2612d827904de180c3028c5d1aa20cc45848a5a9aa31b2459582d115fe2d1e69d8d5096130ca458e822b06f61de43cd87330f062c245a3818e961305bc0b68b0908d62c2a5a3c14f06022d2c2358b07239a2d1a715c23704822a92711c1471c3f449c27c4c5d9ae20ca41988c5d1c37296416d89a298bb386c4e48c5d1389386e16d8105160205b42388b271642384627c814f224d380676783011dfd37c60c781f9039d37be2ac85749b570d640654d8184661de22cec59d000d32260a381d898c708ac083877908e22d7a2cec6011671001e003854704de09e47e88ebd00c2167463180f31b022d9464481169b031d8c2968df0991303cc2a382791d7a09bc7e880611bde1d8a631c54704f23af412d89d501fe3c346c08b650662299c6b28b4d029e3da22cec2790a2614442ce8dab0b3a03cc13c8c63199608f411b854704f23af41378fd100c21d8c296815f1911318e2ce80f30a8e09e475e826f1fa2018412d87630a2e144c29685110d861b3435d8e011a7617d407285510d5238fc2278c631ed138060798def8a5a0cc471f844f08aa3da2644cc891ed104ae36786cd03ce04ac0ad459d8a8e09e475e826f1fa2018412d87630a2a14b42ce8f0d01fe37bc1968df113ad37be4e48def1ae237c63208e3e9bdf1b941948331138a268c0b6822b06f61e6c3998c890c4d16762ce832b064635947b48d1b0602409268dc2f505ee0d4c68d4de78cfa17cc58d459d8b3a377e6b88dbf8c820b822cec3311aca3da422782e1939e0b6c59040078b3a09e400382e1022d332e6658db9842a044a170c59d000e144413c851305c236ae1c08d9fa16e35e2170c0b50b3a001c288825b04f209bc28b85130d861b3435d86c916520b845b286e115e217d4072855102361aa410f81e3047a12941bd8aa714ce1e7c0a3873f03b12bc60718c870236141c1a38205047a4a82170cb2904f21b0c35d866306520b842f980e515e2046c3548241094a2d7c6c6cf271b1342ac3d147798dce45043d142e181e6144c29685110bea0ab41708779103615ea6c2d0f30101001e0038b651b0319045a64007800e0cb4594400793aa153429682cf04de09e40038d7b19ee134c5b386451699001e0838eb5000e3a7a6bfd0b5207d35c65958b2d85b6275a2cec279165a35c408b832306560cb413c859d1afb19f46be8641139d35f6169864115ed2be657c8a9b19b3051c90b467d93ae0b4c57f459d8be62c6c32089cf0c1235ea287c59d0cfa143a58dc9d714d22c3c5a28b6902da13841ac83551552336458d4d7b9e1203fc75d4b69a3ce2da26b8cb2d065a35c41c0825b04f209bc6bbc5130a2235dc6bcd1590be935de2898c870a0e02941a980cc9aeb2d4431e8b4e9ae333dc2698cf599ea2da46b6c64116a135960f38d1b02b52cb613c8b2d022e32ea6a8cc8701c645bc0898333040a08dc951832098cf0b6c4e54c5d82da08ac1bd879b0e66063c0a789ce965b09e413786090a9a14b462e8b2d01e6319c1688b2b0c8240b47e792711d75319e0798c668aa30d741b180c10aa134ee28b85130d9a321c0718507014a03342a8c1e703da078c5de817f0aa20cca596cb2d19eb18f48f34c5d816a09e4137854d0a26144436186bb06520cc467a85f5138603cc57886a9094a07b40af8c5d05a22c0452c8a9f02da051c67dc22122c5317654d8a55028e3a247ab8c5b1e512bc628a85130d9e1b0c1ae83630376078c31a80c1052231741a849c393860b4c16889c893872bc416d89c299eb096c1378cf5165a321c052909909a62cf2596c6c30d762cb43548cf783da032a596cb2d05b6276267ac645166133660a380f699ab053c5514ccb8a2614443678c61022618d407185f4997732ec4e54cc38c9e19a2650c039194132ee16d8b1c9973103c5a14ca18102327e38b883a9913) (ReplayFast.packedGroup 6 0x3ad63048eb51d793ae6289852d0c0a180475c8fe3006e414c3a68815106a42d481e4d7f8a263aec82180370ff21d3440a88351afd03e602380a3221603e27bcc55d21113dde3ca83fc9ec707b42694f2796020b6c4e246ad8e5e1ab43bf83149b13362427b47a18f421e8a78ac03d258a378276fcf2d05fa3f820f9c6710a9d076612b8e7c83af075c0f881d8832b11bc5aa4191832a07cc0c84e9b844612dc50c8e9b0ffe1ff407f87330e7247920e9c1f903a53b4e1818f2d05fe141c1a38f4a9d3712dc50c90bb03b13a5e1e7846f1d173f1c03a82be9d0343b48e183969ccf0b5c16c8a069c7b2a54507c2d705b2283a51cc1ed06c5277e3708e00936b2e641658a4292cb26d40a389a4912b225416b82d9059a277a3f6ca3912c9001e00383cd0fd9380611591809af32f541648b86999701a437f4b9b9e2a0c047c84a4597360b2c5224c6b81463a5a62ec0a701912a5652182d517cd1fb600383c9000e09e42a744239f560a9c76c40078b16001a03cc2d7059a2de2003c7ed00f2001c13f8c6b0a2614442118a2d8bea03942a783bb1e4d108e2898a2d022e17cc07182b902362a5411b852d0a9e0eec4248c5d05363ddc2118f7898bb3ec47d28fa307e6497c837918297bb2d646654baf83860d425cbc0531cf11c5e38b80849723014c06647ed80f21fb40034a1180c232824b2cf7d05323b7a3f6c58b1422399c289832d04fe28b45c889650fd92e4615c8a95020e1fb25bfc0e718b92d1e2ac92090eaf1d5c2ba496592ca041c2608a959d360a6c7454a39854e0a6c7694a2d9f56036c15382b909823b62508ce67112a17cc2c5827f0572099406d8e5f0aa1177e370822b1c01154650e823b85aa2f742078be481b73eac14d8f7a80f308ec4f1823b022e09bc02880b5000e036c03c8d770a2e144c28886c30d9a1aec3648b470bea1df4072811b0aa2087c102823d046e1aa42ef91db066501e623a846d00f11a565f08d81187d01e66bb85470a9a144c2888117079e02d4858826f06521a5403c8d788d2b1b0c35d821f046e0d8c35484a514221a545f08d8d187d284653d8d8d15291a5612d814f031e1cc439987390f36076456587a315c9096e0b7816d175d08ee06d85470a9a001c288823b0702096c238826f14221a5416587ed94861c463208a348d2b2e643208b9084b708ec1c0854d0a8e0f3c1d2826f04b60cac191832d145a17cc1d98a410d2a28fc5218a3913ee05bc326921708b6051c3f689bf0f120d4c3de82e513fd1a56165871117322e5c5b78b93020e05b43278695240928b628b85150a26144436786cd0bea276403c846308ba08740758b7f14592fa651a863b14892dfe1ac835502be0bd409e4a2d96f613ee60e863b17fd08ee2a68547079e144444a826f145a284411d84fb1d0128b644a85f3074a176451687cd147e28346c684a509a629142598a348f9b0b545f28bdd17ce08c406b840f0dbe0ff43e684f8945b2254288833108da01e412281e509a628b416a8be10c8a2fa24ecc20f13b20afa5bdd1e718b129064d782cb14e128b651a86451489278e1c08d9e8efb2f941648b968bbf12946c68acb0bbe0764182877d0e75180e11686028e230b2c5cc8b6f14e21c445cb489596fe283416489e68e2308c4301c16d0dbe225206dc5470a9a001c16c82cd04de096c7b1871107020cac191860301b628b44f4864113c528b62888a11879e11a403c40db859a0b6436186bb01b627a44d289db13ca1b7431e816d045a27ac1ac86a9136a12940a3884e912b13e43ff87638e661e0c6df40db8be6151c2a6852d0bb20f3c1d280db0c1218146198ebd1fa21d8c32080611aa1036e16c80db112326c42ebc6411355036e16c85d701b501e62f986cf0d9a0ee403a801d00f1175e36e85d70c8228ca2ebc22d09f21ffc39987830c8238f44f940db93f229044488895145a175c0b686e309f2462c3ff87fb0e661f240c783fd0282052c06d92ad0e2a0202388c0071ec61c446bb8a0985b20b5c50789ed8c82281a388c0071ec60b3416c82d70a8e1534289851116f60c9c3888b47047a35e2388c6c30d7617644ef8a0f13da282c2f986dd0c7a193c5028a11081a1aa425283cf074a11bc388917114112dee0038f63059a0b6416b85470a9a144c2888a03168e17d45c08a6d16fa039408b811b079e078c1d98ab1956233645bd4f63859a0b6416b85470a2614441968329066211c4831906b0bea03947b1506b85ae0b6416690630a8e038c7b1c1170236078c2ef815f1ec33d8c7b0506393be269c4f68a0b140e17cc0b686e3045a053c8318a04a0cb0b943de4b4784b609bc3648b469ec718243028f689ec33d8c3008f60a0c7063c2069206a07f2c345b2902582da40940c8814f16994096327872f0efe0c4c1728b1906aa18f45b34fa98c9e05b482f4f6d8dbe3d1611684f896b309b400980771cf218d2188c327161a09fc12f8b290d9e1b0c36682bd05720c4410f8225045e2a9c4ea916f03ba4922188c64f16521b841bd879b0f3e1e0c39f831124460b8c58c83510376070c5538b5923e62d3238fc25f1652144c28886c30bb20ccc82a82650bea2bf438f89d51e87039408b811b0982080c11b835106b53c9e08b811b080a08dc4244007800e2ce277fc3011ed93ad608389ca9d33079c0654e9783ba03126b2c04f1ac9)) (q (ReplayFast.packedGroup 6 0x1f96152825704fe0a5c15c8feb1dda0994071852d0fca08f41998fa50cc615ea3f2c5150d9e1b3468d8fe105fa3cb402781e70fc9087e28c800704ae162c13f877500be0a5c15280f90a2614442fa821f1912045c2608feb1fca1824516ca7b059229c2414c9d9043904ae68d812b1dbd1dd628c800700be0a9412b80f90122162c13f82970eea0ae477680e3030e144c2a783a1023608dc066802502ba3b4a3bac519000e095c07c80910b16144c2888a2c8e3f01141ce412b809e04aa188cc3b231605b40a78b9c843f144c28885f5047e0c8c367827317b90766371882909f1017e28c80f9000e095c28985110122162c0ec805f14ce0cc41958c8916ca0c442fa405f8a3203e40488d7703b22d7c00382570b1609fc12f822d00be0cb41948b29161a1b9c1bd879b0f06484c2368b5480bf146407c809103b2061c00382570b1609fc02f837701221c7a02fc1d916ca2ca402f83231975076628c80f9012235dc3ba81d919960cc410f8a649ce70c9c1328a549997146407c80910b1614b400380f303b2332c73987751aee36045b0880b8c822d2a0ecc7750a32001c12b80f90122162c13f825f1aee0764194822b0dca0dec3cd87830e66087c585816d061e0bf4313421f86ee3604206880b1c8d07663ba822b05a21464003825701f202442c5827f04be35dc10f8e731b022d8457d826503b22c2a10fc519000e00dc07c80f30a5a414c3a9871b0102018c02e87750dca0b4412b80910b1609fc12f8d770bb2087c5b08afb0be609945a08b0b241a05943c386091eed087e28c8007006e03e4079852d20a61d4c38d808100c6017402d877504561b9412b80910b1609fc12f85110bb2087c13685f313c6103459749e389f21ffc3fd87830f920ff475c8b44843f0ddc04885130a221b0c10f47758eea278c198832d14b1278e28c80f90122278c6bdcb2b0c822c82665c03721391dd628c800704ae03e4048858b04fe35dc0798ccb065a0ca459387751ce635ea3bac52d0a2200dc82987530ea21c6c3ba808105ba016c156826c9ceb0ecc2fa4ccb8a3203e4048858b00be39cc6bd8cca9ce718143048ebc9997146407c800704ae02442c5827f00be332c12f8d7716c22c2c90687870e6a0c0c0c84d7b8a3203e400382570122162c13f8ccb0dc6462c0b689e31601332e04885130a221b0c191821f84ca0c5c7a185f480bf1464003825701f202442c5827f1aee03cc289852d0a221b0c01b90530ea61d4438d877501020b7402d805d00be0ab41b685f504da03941918317022e046c59384c1043e080c11b84db06a22a7c5898147035e33168e4818e817308ac0a380b9032132ee8128b0c901717cc59747618dce38020c4cb2705a22bea07cc00701f21d8415282a30312095c2c58ae71dda202c049808b0a2614b428886cf0d9a09cc77185590aea204c8348cbb055a0b2c2fa8895051e0a44520838106a60704074861b137e051c7684cbb85460a947bc83c31e01202e289851104fe0ae444a8291064649523b9c81320d23de23b0c00701f2062459c41d9a41a05b48ef418983120a94151858b1ce9062665d81d90311100616989ca83b30cac2f981d907e2162c29682730ec218143008fcd1e0e2b743a686fd0f620e8c8d89039080240f23b0c52d1cea00f4829874d0dfa3a941f88fcf07460f0c81d41d987e2162c12b85150a5a144413f832304da004c00f83b505ee07640b087bb209233120ecc16103b2199c8c186788313162c289852d0a2217d415681890ec21814300877305723c1c56e874d102a202c7f147738a5a3c1c01e8add0e9a1d4c83487ad0a5a3f347bc9039077e0e6c81547618312144c28885f519760ab42c583770a5a09cc73a803d20a61d443ba82dd020614b482987530f5a1d3483482ad20863f3c665903b077e3a8a0c4c5130a2217d4156858b19760ddc12b852d04fe0ae43b086010ee61d343a888150eea39cc775859903111d8628985110bea0ab41bb852d0ec23ad482987510eea35ec16e4eb9a41a2c12751c52d07363aea739c2ad05720b7440580ff1d4532ee12b8cbb054a0a8c2c58e7315cd3a9608189ca9ceb3c34739c6091e1135fe923874c8ee7414c56e80371ce506264058835050e06247814761806e00f473a42df963e0b6c4e640f9800e14542898eb901f20b7c0238761054a0a5c7be84c1019603241a981e7004a0be476f476185be01f41958a6706460cb481f42df8b160cac1bb82570a2a14b4288827f06460cb412f876104da0ab415c82bd05be0a9414b83811aca346c76f42df94ce27545868b6505be08a4906816d0ee61e1c3a7873520a600dc020818c81f3001c75c85171afe022407c8d7f0112011c28985111efa17d419586cf0d9a032c0648239004a0284053821d080a0c8c1d981849aff162c12b851104fe0c8c3b0826d1afe0a9414b8fa48ec31b3c3668013003a01cc03b80c504721d8274fcea505723a7a7d2c27f05723f943048fea9d73001c35d8eb9054a0a5c44a85f31f4a40b402380cb019202947e8502d9f4a3ae444a85f3000e0a5c152858b04ae1aec13f82b901963f4667b81e31fca13f42a84fa59d723e8e16c8f9185ae280a75cceb91672270c7bec047019209cc5bf4da7808a369a75dd02d0c1240da75cc0071672095c2c5827f138635fe15685f305723ae475a8d7f1fc9) (ReplayFast.packedGroup 6 0x18542e5832d171217a44f84a058c9e0ff626e83fc93e318f45c549e596da0b945b949b78dbe13e2479c63d1ad923be2078b2e8d5b001c35685870c7a2cf42e5861491bb2cdc2348b328d5b0cb459d44f3a24e13ca0cac4b504521b7c0ca80ff234906560a386df032a387a02fc1830641001e02f832b000e2a1c02f89e50d5a0b6402f832b000e26a2356c05f0656001c52d467d96fe46120b2c147029e2b82003c05f02ca1d8400346258d4e1bda287c14719a90596502805f000e2af40b2832d0a86152c2878b390bbf28741658b868a1f1ab433e85df0c0604e4304807d230e28ba0b2c165182a017c196805f140a2af42f981650a1e2ed40b68625108b0d645bd46259866290c26d857195d2051c07b8e9b17960d5462c450f943a143c1ac8571081e18f461a45718c0618f45db450f82d60fee2078bf282d71b7c3018571158905962f9816b02ca2814287416b8be6059402f8007065a2af45028b6102d60d6446e416b93a608a42f985b30a5a0fea0b2c05f000e150c1968abd140a152c371862505b205ac3048c33081a27c409c918902c905ae003805f03b22af4502800700be0cb42d9862505b208b40b546258dc6061c58d8a0b0c17180c4e28571153a0d6431e8b108ae308b427c87fd0e72051c70f8c3b03f203fc0e7450f85b2286a1fec36b10890fee2ec8b61161623cc4778b4113a62a940a380d708221384327816d06d61b740c7860b0c7a1cbc2b8877f0f921c3440687bd07f60cec0d886250a1d05ae37185d902d6270457e89f883fb443c27b416b8dc6180c4db89f109f205ac0a387fb0ffa387c61d87c90e7207f40fc816f07fa073c01984529417104c5054afd82da388a561c9b516c92af6191805e941710344e64a0580be279611f80911b3d276e56f8603158526be58386031695199e4d7866693871ad478b83011f25114e031923b08a602024dfc9c305962dbc4df8b74938727dc4ff89bf82da41924d9c9bf05962af24d7c30106063e5246ec63d16c519f633e88d9859a0b644f44761a11a1bda356ce570bf30b3416c89da8bbf177c16c82d315f5177e4f282cd13a50c467428f78827305b436e8139240a182412dc735107a330a0ecc3590ba5042e0c381470bf102e6120908d09f9017e085805f0172024404981d9043f26bc16a8a7a83b302e402f8091021601f40ec832908da11c412d8bd505aa1d8451f41d98172017c048810b152a076416a80910e2107660858bd48173042c02f8007165202444ea82cf15fa02444ea809314ce01f40ec8b5f043e2a9c05c847116c902e637080b883b317cc5a1840f0b390746849819282d708b40ec410b82d60b6c16b81d10216017c03e80070126386c10f89b30dca02e210fd14f0ba505ae0e88b1d05b2280a0b4c8951385042e02f810b03a20b6416b8a0b112a17cc502807d02d2024c4d34169881a1b8c61d814f1ccd042e02f80070b6607444e185f305be042c242840d0126167470d410b8126386c4e185f305be01f42ec8b2713921b8c209810b1ae20ca4188410b9392035c11884130dc6237446c81d914da2d742b887fb10021f2439485090216026c8ff8c3b02de05a40b5814b23190746048805e832b07e40e8418982da1ef202fc05f0be6001c2a4854b0a8609fc0c4805f000e152c2a1827f04ca0654356821f16fa097c54a8b9305aa2e642ef8473135d2e6602f85f30d5a087c0ca8b9305aa2a54003854b0a8609fc1328b7d0572097c2a4851117323a5c4d74b9985aa28fc370855114e12e4e3568bd497030f3c2348fc696fb27dc16a8b9e96b31b9c6c44b5597ce29ec5f286df14e12bfe0b68a2d828e28b257cd0dd0c4d2ac63208ae0953f2ed43208bac94e308b490746ad80be001c2a5854304fe17cc2a481890d5929b637184f889e31b8c27846678cce3c7233cc679173528b611090f1031d1ab60ca82d717ae0b5c3208bce8c171b7430543b58fca09fa0cac05f000e152c2a1827f04ca097c10f83b513aa2ca4586822f032a0cc4533816d18c638043568192832b2754594822f0a96150c13f8265161a097c5b286e10fca0dec3cd8783242606523f2c26506650ed602f80070a96150c13f85f30a92062402f80070a96150c13f8265043e3c9c2a485111ae20ed416d86dd0572097c2f98e97079e268c7e3920d0f0e200c115816508d2182427c89d2876b017c003854b0a8609fc13285490a220ed23bec4731c351dd626284a0876b0ae412f85f31d2e0f3c7e384690255087e02f80070be6152c2a1827f0a9206242a5854304fe0af4132911b066504ae5938a59045a04aa0c4c3cf08da3f1a095ca59164e2c0458f8b2b0dc61034907405f80be03e644a89c313aa02166388b2880bf144c28885f51aee039400385490a96150c13f808501f2017c1e7811b076a0ecc11b826d065204ac3be818905922e6455e8cd9172506265f38be319b22b2a095c2cd05ae2e045588b7c81f3039408d823701f2299c5af8aa7079e0ed41d9826d16aa0ca466c8b6481f306241e783b5076609b41948aff01f235ec1688e7281f303e41688af881f32a7c66c8b22810b03943678327047a2d648b740078a3203e4048800680bf28b416682d714d9001e3ba8519000e017c14b82a501f203cc12b85150b1609fc12f821f01c60ae41328e9f1dda00dc042871d10361f9411f832b0255))) (q (q (ReplayFast.packedGroup 6 0x17472381690656296a0b4c05d02d2391a244c1af21c10ea636786cd0226030c0ee80c120e1074e116814f0966213a0b4c32d09120ea40b4823f00ba074c28e85f70a4217d40728187000e046c242815f0a1e0f347b041d380ba074c7234553845a05b436e8603028e182412d818e83a72cec00385f703a62d8c24283550dba154c2ec84d3098a19045838b17140a2d222f7c5a10b9d074e0e983a986b233d20e9c1d316c22d3c55486e30751074e36e8553030e143c0af880b0bde074c2f8c6411545074e35d835505ea1b7436181d30752129447488e7160e2c5c35489af05ca1cb43048f488bdf18f45a883a91555154e191848980ba391a0e9c22109ea1ffc3fe87330e72074c0c744858b4217421d4c22d028e335425a910903f21d020c1c5ef0aa505a602e85f702d20cb46be805d8bd2017459c412b830604ac6a541ad803600a4066405d80ba11c402e916500ba06b43be832b1ada29a21d3c22b074d06b60d68ddf030e17cc1918de7240619044e78b3f09c218f45a8835906aa2a8c28780f7162d0b863208d1a835b11a402e412b8c620c8202ec05d000e04ac59381ad08ea0ca453282e116150e9e0a380be85c305b411585f10bda23d42368b5305c2063c0a78b4a85c319440b686c30d921cbc3bf87e7191106b6095805d164e121404880e3035a446c53241ad835a0b7e0c3847685bb09941908c8705da141a0d6c12b16961b2400385f10bda23d402e8b27090a06b4585816d0456024407186e5023638ac0a480be835b02441328183190e0c841768507022d04ae02e8007025606b416e82df074e0ea423a85ed0be22274530832914ae08cc17043a988ea296216fc4751c3506b6095805d05ba06b416f83a781c617cc20680912236297216fcd81163906b62f685f10be6001c6b882df1c360e9c1938f270c9e10340d682db04662744170ca6d19b21ffa0d6c36b081a1b8c26d86c30bb22724591823101ae2d740b98a6d07a21ffc3fd87e9101a1c3422c81ad0912106c2518b2485bb04ac2f982dd081a11bc52e42dd80ba04ac2378d8114b104ae02e812b06520b8490186e30be60ea407182dd081a024408d82371542335459f42dd8dc6480c11682dc87530ca4901822d0be60b7c20686e305bb387c6c082dc874f31c416d88db11be14aa170c46d02550b760a78b2082571b8c02e85f305c204ac304840d163e2d145828cc30f4220fa095c05d05ba08b453687ff10720b8402e85f3055a04ac3018f2685bb3604595412b81e616740c386e305ba2c0409587710272330c834920885c3099402e85ed0d920e9c170809115e2045a170c5f31ae20b7c2068d81045a1b8c59181b905c10e9e13285ed0be217cc00386c903060c841d380910752352c1e0827f08b7097408b43a984aa0e4c318852a874f08b416f840d14da1fec3e483a71b0227221d3c25505b6142446f83a50a5618c46a5437793ae180c4e2405d865a2cdc53885f3139a0c8c1958377055a176426d86e300ba2d5c5348b45161e05bc116836b0ca213e43ff87fb0fd21e0c406845908b6106c1d483a70c161d6c909460b89b61b0c2ec80d716ba1c341e88489035a128c5ad405d8dc629c42f989cd06460cac1bb85ed0be20ab400385d90c1603cc16e87770e36017452b889d14c218f466c8a6b0ffe0d6453682271491017611692032316387c01a808100ba018c03089e28c171b8c53885f3139a0c8c195860b09b61b0c2ec8a5d14ae268c530836b02e6193c11880d709f22d743ff87fb07a21fa4406870d08b212240d6841b0946298a305c5f3139a0c8c371860a94e311b453883230be627341958a6916c22c3c371816d169e35d61168e1094e317cc53889cd939a2d04208917513a52736206841322ea2732538c80b065635b48ba86dd045a13e43fd87c914e20c8c2f98603138a14245824a7190161144156831106460cac5388d6d8c82297a538c6dd14e234ea44ec89b113a14aa47ac8f111ea14aa68dc8e711d214aa66cc65102e61b0c36487e90f06322266ac22d0292449c88441b982de06e42238e1e9997094c1288c869977143c52f81531491322622c91cd08360b8c3194c7190ce21942954b9b800e174257dcafb13a5036e5cd80da98c706f40f74bf385960b245014bdd85aa2de25c9c77f0f792e2e047811696c719046ba48ef91de272a2c1c0a90521001e5c98583000e17a45b185cb167a2e2c1648bd8973f190460f4585864616125cec4a3041a119a5cdc2a51fca0a5c7d547458f1a1d12356ca6f059229da2c2c0910b35160e35680070bce16142c186150a9615241ff459b822e166c5c08013003a2e6611b80cc87ff024423683ff04fd16165c98585000e2e641648bd70c762f3a5ccc5e9171218ec5c143418cee0d025c9c6bb0d5a001c11f85e90b0e0c8c30a854b01222e0608d80e10b3516165bd86ad000e179c2c28b630a96152404883cf04fe3f1c2368b3a96f718ec5984b638b0a185258dcb8104fd1fb677687ec8d5b2c6c35680070bd2272c5a1ca030592278258dc6ad000e17a458d8b2985aa0b2c5bc4b1b8d5a001c2f48afc962313248a64afd963a0b3c5794af5963e0b3c57a4a5594aa0b3c52c4afb964e0b3c57d46ad800e161c35686150b960cb45524abd948e191451b4aa5943e2a7631e8a20945f0d1c14746ad8d5a0b2c00385870bd2) (ReplayFast.packedGroup 6 0x1b7c11684db0c9e0c4c4078677177513ce31e8aea89d7052431e8c02867703ec5c281b906b203ec55980fb02922e0a12dcf0f05363c7a0dcc0fb027206545c341498dbe052209cc05d01f601e42eb80fb00ba0b341ac835502722afc5bb8323035e13cc5b841398bae03ec02e85f7000e04e4242832306aa0d6416681b9155a2abc0b682e50f7a1e043c691d91572131426941b986b2051c11086dd059a057c5b5816d0676063c2b7825a8273175c07d81b906460d6411f805d059a13ac55d8aad0272180c03e840d0236039455a44eb86460d5402e82cd09d6154c5b544eb96e62db44f281af09d5175e07d805d059a2e2407d805d059a27c21bbc5ab051d06e602e816b85b20b344f040fb82d645940dc80fb06ed05ae0dc816b0bd2017454a805d0bd2175c16a87108baf17a45ea43a997ca0b5451f42dd9a8a19a20dcc1b900ba03ec0b582d722ca2f4a0dcc05d1f4605ae0b580fb0372459454b8641151d05ae0dc85e905ba05ac54c42dd8372017416c889083730b740dc82dd01f6175c305918f1996038c11c835306b217644cb8c5717920c8c36b86771766475462780910751182e1ac805d05b22af22ebd17500ba0b6416e89c1064627e455e8355140215c60d784f385ca13ae0a3816d0442063c57f873105461dec18242dd85ba13ac2f4835909f513ae275916501f617a416e8c1489d70b742f485f3064613ac1aa8165174605b4558864109e5154615282a31da113ce51a8bc5184a138407b44eb85ba17a427d43778bd2305219dc1471ec10b768ba805d05ba0d6419d42dd8646017416e82d906ee19044dd437780ba0b641bb8355044205b40a38641031e27ec39782e517250dde02e833b85b22a7216ec05d05b20dda11dc05120e906e62f48c1a82d30a9414b8f2c81f705a407d8332829333540fc814881f745d407d416981f605a42f686c90122038c08d8117040a0b720a4c149222103ee27584db0bd217cc02e81b90bae03ec54a8c3314862ed454c816d108a15c207dc5d7037205a427585e90be6017407d8b7d0aa213ac2f485f3055a176416a823104762d544db87ff09e61f3207dc5d70bd203ec50e431382da1d8a07dc5d7037217a407d816b8c822a4207dc2310dbe136c2f485f30bb205ac207810701f62ea41b5864f02da481431e872f186a1dfc406870d06aa0c4c19d8bc082d717a4301816b06b22edc3228bac8baf06e427585e90be6017416c85d7186626c44fc816d045a1b8c70f814f146d175e02e82d90372175c16c85f30c1610343208a228c170b6430183778c8227ca0dcc5e900ba0c8c71e8169064609942f4805d06ee087c2f4805d09d617cc0dc8551941a0ffe2a88d80837308b436f84eb0bd217cc02e85d90d920b543e6823b074a04ac5f181b917c10dde16b82d913d905a60b48091000e332c87580290036038c08d8b99022d05a62f485f300ba001c0b4860b21d60ffc02e85e90be60dda1ffc99d05b2225a1bbc3ff122e223c45e837712e50ffe16c886d10f60ffc42f460b8c16266c16c88928c17182c4b8888b122a0ddc45d460b85b221e4435885d07ff103430141698bd21b24191808521d605a449d82d5111d05a616b82d910e50216129825104aa47b202ec05d08ea021202ec007010a05a41ff860b00ba0214196847115f5182e003808502d2182c1ffc5e70b1e024430a8117237e09741ff460b80ba0214196860b0b36021402e83290f4205b43a08b008f43053c11681690bce23bc70f86e716390b8612e8b80810b0b84239808485c305a4170877d16c22d3c3d08aa91656065413b8d808f432cac25a8d8c8efb1904598474195da0b3c4e241958bc6001c0ca45f18462103c27c42e18656021652d8b3b010a0b842f88169000e178c91084cb0baa1d022f8c05d0be21dde57e89ca8e8307b430a873b879a045a2f8c2e102d2001c2f183590329143e28e85210be90bbe16788d285c317c404282e10e7605a43a082210a1e488425284c50eee2c7437082ee8eef2c845a486e1036246bc1bd47418442143c58e86e106f61e6c3cf87330e7e063c0c881f91c9e073a39dc2e106c5166e5908af7059e273a177c22b074e0dec0fc879f0e7e4382170c5f1010a0c8c5b1850f02d208841709221094a1a9c30a827d022e02d40eb873b0e66063c0b68d3a85c30c8c5b1850f02d20d542f38641139e2cfc5838b1709c205b407b408594b62cec59b808502d20b8402e80070d761644048845b0b350b8604287770efa1d0458e8169000e0b842948527046e1b0c3648d8d094a164404884d3022e046c06191bf242a0f3c177847708ba18ca170c5e50bc60b820b4c16916711df63a08b1d010a143c11687a30f361e7c399873f031e06440fc807d022e02d40e785f08eef05a40038b390ee3178c0ca41d38db2074a3adc21502351d06042816900ba001c59c86bb0b3b02442c8811704ba16120cac5d522b502160b4805d032a2bec305859d032a0174042860b94aa268a2cec9d51392179c477859c89e73364188408580ba2bec0b480850bce2bd4207859d16390556513815524750dde2078602832b06541ac8b69032a0d644794195864605a40ca8b6513ae29a45a78b6115522c3c2f38231028e12d40b68b45081e13ca0cac323101617c46b686df02d2182c2f388ef135e06541bb460b969a2c340b68cd482d3)) (q (ReplayFast.packedGroup 6 0x28d63798618945305bc370837d0f361ccc3f48627088e4842512d0dd227d28263718a08941b1ba43544a098462104c27c4a058d4e07ba500c5e70dd608dc8a945678ace1b4a163c251058d27e6117837c821308bc8a8810893e727e44f982db05aa2d324fcc9f9140d27ee52182d516c927e651a82d7139d27ce5908e6717c127c65958a0f17cd26f64de9001089e3cea4f6c44b1ffd173628885cc93d3104489e49e7a00240642228f3a93cb168c2e74587a33e46843ca876e8afb15f42c390b893c7163c4f0c6f10c31274689b8efa937f1fb44df48f38a8223ca46fc1e911bd1dd634187748257197c09549cd8bc245fa4e4c53b15b927063418b1082fb05f451249bf9ee626dc82c829d1df90de65978b37081a2ce20c9c19321ba0de244bc443089e3c623d0c8970f4126f622684491e6120d63e9881f0b851d962cf8765106926de7b9829f20b120be22e813c8c1b44fc417860c9363027c66641cd9daa3c440e68f88935f1524242470980d21c224d1cfad088e3c6a4cecb4d1696103459f499797fe2ff42068bea927719c41e748f580c2018c7b748f38a7214cc7d848e98a6a14ec2a0903691cf113c79f48df809e0722469cf351e763cc41fa8f38912f111c2278ffe9123005c699487b9d663a3414f8ea090e7405c14f8fd690db0ae41584717907600e438b485780c601847db47318c621cc2425c0411cfd108e21182a51e120a8c21148459f0e0aa477b483f8fda017241ccfd3053e3e02414cf83053e3f52407c4ab17f504d609a84349017006401380cc8fcf08cc11588b68f9b3d942218f548f4715046d3460d8dca18323d0c8571e711e4e37190e88f1308cc37391428f0b0a7478a47718dca38023b6c5631ce90d0e1b4864f05ca212c3c487930f7a07e41a1476790a2352a3b1c06904c51d6e84585f0898f131c8a647598eda1e123a4c79b0f3e1ccc39f82208ae30c7413f44f584fe13d42b84743846226da3a0c09304fd10c621884768ae31b3c3668571223e09b2398c13b08711c4636c87488e1b200c2f846d7840613f2110c221028e37c2356c2870eb23de2312c49b0389182e36186c9173917d6139832086f71b841bd430f82da0c3a2f1c5630771175e78f83011f2d16a607284048b3b0bfc7a5458580c621322b8c077032915961028db889d71444275455f840a1d6a27ac55f0aca09fa279c12f209513ae28985f4899714e465041958d9e1b0c36686bb03290ffe2d483ea8753028c050821c86771b3c36682b9057620a2189c6cf0d9a0ddc2c1908485c3004c00a80f0856316ac14842ab85ca473209cc3cf08de0ee207dc0ad043903de07b847300ba03ec07b832b027222542f982ab05ae0ffc1d442ab80ba03dc1958139141203ec07b832b17ce19045f04195a1f609b209cc0f7032a04e402e82d7059203ec5c34139827203dc0cac0e3011a446a09cc139032a03da09cc0f701f60174166832b17a903ee07b80fb0bd2017409c82ab05aa2782155c5e9032b0cac5bc413986560ac207dc0f70bd208f435d8007064e0b8207bc05d027203ec07b8a6f059a2a1a07bc0fb027203dc356805c81ef1aec00380fb0b3a03da0a4c203237504e609c8195099605241ac805d06760b245ea4149832a017419d82c902720c4c1558be715962f840a48be485570c4c26581950272017419182ab06aa2ba45da857117950c4e09c819500ba0cec1648bd50272065460d80fb09961aec07b835506ee0c8c0038195090a04e402e824102ca0c4c27e87ed094a02d454f816d19f62ac2265c1950272306c0ca813909f50726098815a8373178c2ea4195832a017419d82c901ee03ec00386bb0b220c4c2c28bd6832b07240ca80f703720d6400380910b220c4c08b861504fe46fc1289055079e11dc1c784ea8393001c07b83130392132c23b80910b22045c13f904d04a241541e781ad09d7117439b44cb800e03dc18985e70122164408b904d1635072607b81c924420654353915a88b7094c12a8935175e246a19dc33b01f619045c1431384f2116a0dcc4cb244103de07b805d03720b2c4d441b981f629bc07bc0f70372017418980f703720cee07d8b8881ef03ec02e80f706762f7419d80fb13c10cee02e80f717e50ac65f9805c81ef04e407d82b115860cec4f485e7171a13841ac8abf028e0c8c5b8816d01ee0d545bb433b85620174189c2cb143d0ac60dc8359039203ec1aa805d02720ac4312915a856326cc1918221028e26fc3c387810e7e1e3415882cb13fe27dc14181af05ca0cfa158cb7513ce06bc05b81ce8373001c3b8805d03720b2c09c8be8839303ec0e486bb047e182c15541c98556179c275805d06760b2c0e48a2909c203741ac805d059626f4110836d06aa27f414181af064627d40b682e504021e4419f41c989d60d6402e833b05960c8c4dc82cb039227ba155c4eb06b2017419d813906aa0aac5728bc706460a0c0d78bb105ca06243c7833e85570d541ac832309e5072611686df06261ffc27a84a50ece05b426d836d028e063c39784d30efe16cc9068189055e0ac417f874303920aaa279c4f30c822b842b88bc489e72b140a48bac89d713cc07d833b09d6175c35d823f0c17001c19182e18122164417081168baf01741658a1a89e713ac09c8c1489d713ac19d8139000e1dc41b684f306a60c8c60e85d91746) (ReplayFast.packedGroup 6 0x1ec455d8dfd0fb61c8c3ee86fd015e144c26e84df1c1e153c55c8df7078632544158d9301621fd4702861f15d210ac223811f0fd63422212c07115b902be03880af1c1e150c70a85471a82382434b8db309c2136c30282a5106a1052057c0711c12138426e84df09b602bc702861f087e10943ef87d3082a11fe3048db2815f02bc20dc4db156a11a45fe42899b66138426e84db0c1210543e887d90f6220641ec850308fd02be28a8e09015e38542a58d41089a342487c8df70aae2ae437e881308fe36ca057c4e109b617fc2fe84151c0a1f443eb86fd0fee2ae40578df7089a43e468440718a5a01c4144841b14ca010c5248449072e1e9452b87dd15d1292628a852d1cc2348452487d10fa61bf43d38ab9072e389422190f91ca1299620d852d15e20e6c52bc7a50f4e1bf43e98ab91492398472c8e2d0892117455a4a4989c2136c2ff84148837152c2968a490f4a1bf455c841a9493115c1cb84491ab9106e2a5841b1a8e295c3048db6883714b42a58ab3083629245328ab11aad29260228a5715e218246e1441b883614b42a5851509c2136c524845d10761e9c3e9841701e62b1454a90f4958b32f41818ac4956b137c5fc4ab38a5a138426d803f15e20e6c3d387d3082e04040818dc31493117426f83c317f21124653428980e2145429684e109b60a24524803f15e20e6c3d287a70dfa1ec43e98ab9039210542ff8ab50a96355c6a38ab31a992ad672c8e2d1c822ace247845d086529262968a4908862ac657487070f560e5a524c0710512292428a85130a5a138426e8ab10a96355c9278d4d1566351c55c87b50dfa1f043d283db00060e6a559c4df21f21174678844f17f12ac603882891492129427084df09b62acc55c8ab1089e41fc3d387d3082a17fc72c8e2d08ba2fe2559c5130a5a138426e84db0f6a1bf43ea87c10f4a10541cd85ff00060f6c5754ab18a2a138426d8ab1082a17fc72c8d2b21f238b2558c5150a2614b427084dd0fa21f4c3d887a711620e6c00183db15f62ac471990f91c312ac6289924f1c420f0c6514a498a2a14b427084db197a152c67585ff082a1f443e986fd0f4e12f655c907f072e110c562428980e215bc12b854f05122ac452b80f30bee18242e984bd0196332225ec4dd09b613248a78c0e851314b40228af10a2a0e6c55887a502061ec40e48dbb0606370c6818cfe8393138426e8ab480e3145403881c90a86151c55987a514921ec425e8cb119062aec0228289193a328c2479101060631f225ec7a70fa61e943d885130a5a138426d803915e212f455d841702022b9465e8d57249e3532572c0f30f4a1ec455d852d00722bc428a85131b4e0a7c1818ae519ba2bd465b4ae595ca2bee689924f1a392b9657280a7014a366257acd0319b52b960f49168958b337465b90f919ad2ace296883b1962320c02290d894931eac3fb8a491962329c22480ae94931e9437e85150a5a138426f803915e22924224844f1ca2348487c8ab31c4929263d587f70a5a12f40578a49020e371a25ecae51562041c6e941c98a5a32b40e48e5d089229240838dcc839314b401c8af11caa14540cf91011a4e113c0cb419f89c2137426d848f1c7620ec3d287a70f621f4c55d83db082e1054732809b01e617dc67280cb0992174a038c52d00e216cc2c5854f0096067c22784431a4e39540d29234833f138426d83970f4e1f4c20a86051b99065e26e84df09b630dc2348c38815f137426d8ac480e314b4572804515e2115c3d287af0f621d5437e80af0a8639640388197060634aa0cbc5190a2e138426e8049026200bc04a83db1c82029c0588ceb033e36a2038c4e109be016c03883ad1c5902be57284570f4a1bf427084df0606349c057805b00e20eb471440af8a5a01145788e550262012463784570f561fdc3d287b10a32145c27084dd09b2136c57a802f1cba02541ed8e3b015e02ac22484bd032e071c0e44af58a32145c28a84e109ba01240989101005e123c04a83db1c752bc62218af095cb2b94732854b1ac52bc61ce90b315d12bae7308ceb1c82493c72c4ae989ba137c30f842495cb150c2a38d689493138426d841714920e5a0bbc3031a11057630f8c650a32145c26e84df0856047c0918d09009e07a401780c702ba05dc0d0863495bb040c6d945fd89ba137c30f843f15ba17f42124add89ba136c34b843f09752b2e053802e957f18146d9428989ba137c221861f157e0a22562c69709752b0e0d288de957f42cc2124abd82021d9255dc4e109ba165c1ec4ab989c2137c9284ab581360f6a559c06307592ac627084db08ae292420b475188321f543a84a5789c2136c52b476580660202125c24b0ec92abe1198b58955b0ddc6cb875e9557131437b4aa9847e45da550c5e913c52a7e058927895331bcc2f384fd040e102254bc00720b92a5600b8cee9523006401380c894e3413c1364a6b94d60c0c17f8f4094db0d3c8f44a6b9e260c047c74a598bd241e44cfca590581260e31582f493031454330462d8c5a260c320899e8c5b191431e89808c5318b431486d294d310fc7cd4a658892298e2218fac94c3300c31e8c0094bb49ec2e380e705852966073829294af115c524841494ab168c2ea4a498faa1ea20eac223016e075232ac68506a10ad606e82b48ca71954329852a94870b6c89f4a3f8bce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c0f4859100e2000c094848f03d20f341e381c909c2137c0028e051946388401c8063075a1bf43d290d9215a3962002c0030252123c0e4807103d20f341e384dd09be187c0ae82890f761edc38e870715d210ac22180050016325408f808082bb37dc0ae8c988513138426f83ab075a13fc000806315e232520f4c1c909c2137c7148e5505120f24707853d08862bc4574800103d10a2672a81c91c52138426f83cf195a0f840318ae903d3496c1d641c987760f0c1e08cad1c1e39540aec0390a7a2bc2094c12909ba137c26d8c49015e11c43208c4a825304a40ae41978c823142094c469032e01c400181c90252123c144844f0886347472a81e919ba0e4426d895107b2101c1d983cd07b5101e26d90d7079a328a0f4c1e908de057a144c4db17f904a60cb80710006123c14483e103920e441f2812887c344b41e38e55088e349a094c3b3000601c427084dd09be383c7028df7079a187c2238c951a12018c1d687bb0f6e1c74383842b0252376412a83d908ce06040278abd19a50f6e2b284668513123c234828887b3158432b852a851311b427084db1846000c0fb81ff0d5e310423783b3151e352c5d58cc3107a20dc39a877f1b7d07260ae83e3032f138426d8bf1098a11ac5f58bf70c762fd20aec46909ba136c6074003800614c42e040af89ba137c61b40038006057405741778306100c20480a701da00ba0aec3dd237e4b2c0bb815d196d05de1dd807124660f7427084db02ee320c6a381011572105c3ea87b482ef4b2c0389233225600c41dd830309be31f4686810108a505761818cbc815f000c03883dd209a48cc6b4842519d6040465840038a62137426f80af0006065c01f815d15e20e6c7208e590f4a05dc37e8e611572123c716845d1809065e05780030a62065c2218af115d200e43ef8cb10f662ae41e18e2c832f33ac639853109b239640bb8e610836113c695804f03d2237c0c381a50342066c65883a9018e03cc38b41778a6212942248a57072d057601f8ce70391000e03884e109be136c144815d0006105c20a80f30bee174424285950a4216940cb80cb02ee02dc56691bd15a1065e26e84db229e270460741778a62138426e8cdb07b21efc3d887b30f4a12f2001c53109c213743e887d30dfa1ec43d38ab9073620ec83f83970062000c01f844908860f6c0bb85d1032e0f8489780a7216a280406443e199ae0f0c63b419799b638dc7198c9d1586344a0bbc5210b4a38cc70c90f91a250576298807109c2137426d85d50ba6165429085a50bee10543e887d30dfa1ec43d38ab907b241fc1cb8e191a26110c87c8e32815f01c470a80af19a636cc0ae81771a821f5c3fb82890532364c942869109ba136c94486a71a12382422684ba82ef138426d860902061062057c56f00e2065c05785d10baa1bac0bb8fdb09c2137426d90b5138230ba0bbc5f70ade138426d80cb01e610643e887b1225247dc6c983e11bfa44bc028804f02ee35021f0c4e109ba027c2cf83e0815f138426e84db0b2a16942d38dfd1b26027c1f087bf0f661f4c55c8df7080e032c07980ae880f124c4e084068927138426e84df09b631241d98c2e880f138426d85d30bee10520cbc07109c2137426f84930b2a146c2d185a10b4a169c6fe8d93013e0f843df87b3157237dc203914f098e065c2348471189a18ec62544078196315420384bf88d20ee2249c4e109ba137c2e885d5229e032c9108469098a30ac85785e7080d0f7e2e885d50bce1bac34186d30cae4a021d0c51b0ba101c6038854d07be0e8425f84931a7214b42a683a1097e124c27785ff0a8a0bfc18184f303da2122279cde31a2607b427944ef89de371a2e0c5ff09c2136c20a87d30fb2207c40c857b0aea18f428185bc8a8b138426d8abb082a1f4c3df44ef8bfe138426d8697082a1f4c3ec881f103216f42818c28892717fc27084db079213bc641810709261062277c5ff054a13bc181870b18f913be27084db020e1d4451344bf874215242a6851309c2136c6b48dd30c120f2465881070ea200dc17f87f91be613bc6d4447f825e0582212c4df07920eec6588e2d006e114a1d0c549074217fc3048dd287430e842a4854d0a5a138426d84150fa21bf455c8425077638b2212c4e109b610543e886fd15721f5c3fb81c7084a12fc2a244258b82109423f45c1997a0c0c0f58cb6897f137426d8425097e337a2a2c4dd09b635a46ae84bf8d2e12fa1d0c5490a9a138426d83a11ad217fc20a84938fa21bf455c847f8776351a1d0c47f07420c0c65b82ff02c604bc667447f8a9214b40ae8dd3084b138426d85ff055210543e987d9103e20642e085c30a0618f42b943df80e215142a48e650c2a373426d860509be30242348c1482bb138426d860907be040c3a8411f820e36ca057c47f083101c6057807102ba047a144c4df09b623720aec6a70a9635042a18e0f09c2136c1448dfd0ba617dc20a87d10fb61f743aa815d19a60f7c6d9415d8a26029c857924f02ba42d2144c54b1a82150c1448e0e823f02bc03884e109b6385408f84250fa22afc20a44258a261ec43ee8abb1bfa029c92790b507da0576702849302b9047e0388cd300e2385428a84e109b6109420b87db0e46047c2a38d41055200f41818de105fe34246c990cf1bb1047e0388e1509b6138421284170fa2) (ReplayFast.packedGroup 6 0x4a3a30bc5db0f25056e38486170e120c8c1ba8527005a145c0148523071a147c00d838f0ba217542f486f50656419c17b815b06aa0a4c52c90cb04360cb413a82730d3a1b4c33084511cfa199c33c8a6b2476155c29990c68c2f256437a86168e130c8c293802d0a2e006c47188c905b202dc83382f706563bbc76a82fd02b63b12205c5f3071e0e44077840a8e0f179c20146d7837a4742177c2ef10ce0b2443442ef85aa0bba359d1ad0e4a467a357c38f072605b40b7890f1a9625e2350c23517791a6e11a8c62892b1b4c24a86868d171a8434d86d28d0f18a421c46578d3a0d92311c227095607f2306c2f5105d182e34e85d2852b16bc1a782948bfb16842d186d2897717a425d45dd82ca054c52845c78b42169c89d45c593aa32e45af45c1a39e0ffc2e045c394da0e0c36945c18b8e0b022b2c8e911e63e842978f9e8a8b27c44fd8a0f1659140601f839a89ef068c58444f38de202ba248c5a7092113be021839a89db039406f83ea89bf00fc26ec5330ab2314a25ec61501ee175425dc6eb0c31125e3a580cc89271ae4364861889230a0414780a9058907460b781d1243512362f385e288d7038c16244538dd6447202fc65f00bd0fde1fb88b0885f0b948ec878f239910b62d6849107d910ae13282c4885305b46ce8188884b0a340748aac88371124529441989ce468a20bc15f1379105616d84110c190206031855d010217748f7440786d605b43a343e3950a0f869578a7c87bf035c4f443db89ee1fbc246410d8596035408643d987ae33ca1dbc5331c7d03ee14680a901f5002e2f5800a875b29843228b9e87571cc46a54389925e24b401742fb9152229c01742e9832208ac8dc42dd845628a2168c58f0c290b1e29285190ba90a1e12982c684130dd437985e90da507fe1b9837505ca2bb20fbc53b212a272204cc20903fe36c414382d106e20dd40fb828f0a420dcc146802505f6375c04c8e131b06334415390ef1bf60e242ca806f04921b3c35f8e0d0c261564697852f161a2c64174881c84130dc46d880991c2607dc6c18cd103fe0a1c1678375051e14841b9828d004a0bec6eb82a70432082413e8113138e0b944e2428786de36c404c8e1303ee360c66882a706e62c041b88b1306ea0a3c290828d004a0bec14341ff9b62026470981f71b063344153837515e507de04c8e131b620dc41b983751b2207dc14d8aef15da07fc8eb828683ff0dcc1ba8aed06e22bbc68381ff050f0b946eb41ff86e20dcc1ba92431c06111c57b40999b6235bc6c88099052e0a2469f40999b6201bc1438c9300c235bc0fb8d91051234fc01b81ff013231d2144c371041208441b7928906ba0d6c9228a04850f46d469f926b03ff0dc41b991d70c4507de03782af1b2107a6115822f1359003e2cc85c48003003c654800104f2357a007c0011abe07fc007803503ee01f40f4814d01a63924366821b0d7a082c27284e91b92186408d8609020e28ac444888d010228f438a871d0df6206c1ea8c21050e38e20ffc00104f6357a027c2490e110006027814d0a6a000472486091b91013e14483c71c1500060ff82891c161c6471c804f01a615d4409881b0dfa1d548298a27000232a41df8e270f8a0fcc72442898a82013c6d341ff99c207fc65482891c160c0c1e5800c8513338401e804f0a82414c3a987ad14a6113c2218da51a450a1e93e8e6283ff338401e804f1b9203fc0ff8e39013602f40fb84ec83ff139427492c31b421e1429d92651cc507de27384e900c2018c694404f809e368414b8dc8809f0c0c6918dc905463384052804f1c9507a609181211bd64a9472941c98246111c30f8428833f113c2218f46813302640cf850109fe3a3c143419fa0a6067c3a68503102a0a1a0cfcd7f20a5065e37a8612831f28248558a4282bb053c116818e823f39bc17f8e6a815f443430c4071847e4702023c0471595000e26e84df09b602bc08f8003189211b40cb400588061014364821508cd000e002800302ba01c40e48403080a1b0c10784a280e30574002819f080605741c980af00e2136c0f4842d12a2060a0cfc11f00060f041dd83c31c1e32b429e8449033e39720f4c4df09b6301a0bbc1c322f90576057811f09be136c2708c2d08da1904618411f815e00140388ab509c2137426d8c2312f630e44be83b3023e182c2168182815f11c423484dd09be05746258641015d0576234800509be0574094c6ed025105766058c0d0c762fe2094c4c50dae1dd208fc4030ebe11741db820f094601ae343868b0a55001608f8469000a000c26d806b1cba04a4707844917f904a6002800300d6397403884db17fa44ac22680571a4d01ae1e380710722047c26d800502ba05dc0f484e109b62fc426e8c0f07ca254408f8005072201c426c845d085e125c2168bfd030604a422484091a4231b466f820701ca435c0358ca682ef138426d8bf109ba303c4a881f708ba10bc2168bfd02ee04a4224804f1a4107de26d81e997fa110c2248e5082bb0e44002811f09c2136c5f884dd181e0f8c704815d1c2a1a5c60c86830d521bac55f8c1482bb319427084db17e21374607895100e213641ef411f89be136c60380050006137c2388473156a302c540811f089a04a41e38e5c8253113c2268e08823f1acc0fb81ff0d5e0b72005c0e50811001600180710252)) (q (ReplayFast.packedGroup 6 0x3f0c04f859f05b21ab2068c8ff05b60c2412a922b0d86094c12882bf041e0d44364808510a6093c185893912360b947f88fc31f260b6406888a50666180c2c990230a6a15642bb906d24e9034647f922b04a2094c429830905b60c2c49c82550d860afc107835112361b8c1728fdf06d603442ec823109b60cc449e8343067a30f423789328617095491586c304a6094415f820f06a2214c195832d04aa0cdc4cd830b12550cde12a86031176228c185c2e5071a3fc2143d22b0d9202141438931121a0cac19688ab0c0625d2184cd8105b50bee143825104a6214c4b842db85f623fc143896d081626442ed84e104aa09441298ccb24560afc44283910d921b0c068820f010a0d44488892706d60b6c49b832b065a22dc4ca82290dba0d0c1728fdf067a10a216dc36b04aa094412982db0dca08bc7f88fd71f720cdc19c83090616417a205c25104a6214a1c9c65506b50e4617d88ff050e0e4c1c8888487270bec47f8287082610444b64391881a21e21c7c25504a622ca1c4c22f08290a1e07785f3050d0bee47f825500560084013825104a60064665922b239e214c15f86c90bb21b0c068820f010a0d441c4838f098e11cc2388941123a21d44ab890b129a0bec4ad84e106d219ec0da82290dba3ea21c7c251004e17021c4c8ff04a2009c2e088ff2456094412982bf040e1aec1c484fc871b0b6402e438991fe332c9158251239e094c15f80d10d92021410786c3094a095412983511282231c48e8875121613840d78223071211a44a5438984aa094c1a8891d06d2251c294802b08a205cc87a874709461fc4245894c858f149428c85d1049e094c54889be83870b1c4df402d838600b21afcbeb081a2ffa197c2eb06a10bbe281869285d3156429a8576855715042998f8a835b3cdc0c8c3031f0d056e20989ca818f157402740bf8b1a179c4f0402d84aa094c34783508053128c24e868309ad008e1158a250c4d006e3e9847500461f64373801b018e1b946c0822b0e9a02fc0a7897c80371f4c23a87d308e200b400d8029018e221c16c82ee805b006c06384130fbe21f431683888037031c3ec802d081a006c45c402d8fb20e3c1c885a912de1f7c1c48967094a129c1af896a8037031c016801b081a05844be814f0be21edc1f987ba80531f4c016801b0fbe102c252847108ea05841748029130e25e41c4814f065d00a617487d3005211c41c9839102ee0e341c7816f035a24a44be814f0ce20f3c03e841d0322056c39783250efe0aac489441d8ee2031a197c38d07261efc7ae41ad85d21f4c3ef840b08ea12940638389035a449427842e98fa611d429385170a46147c44e41ad871a0e3c902832f235100a63e984710fbe031c3e9802d071a006c1c783930052261c4c6847512fa058445c814f083a3d7433883cf1ece0cb403e86090c0e0ba40ad4029881612943ef80c70fa6149c01685170a460e3428f801b071e11d40b08389065e0f3c03e81ad005222bc30788b50f6210743e887b68713031c1c78391081a104c3d88389089621f42d48966871325a41c4887e8897031c371822d02de053c427440b8fbe102c1afc39307221c2436b81770fa60cb41af440b8fa6149c01685170a46147c00d873d08e211d40b0844b0816261c4bc860f130a129c0a78f5e8897031c3ea89548817006c01687d308ea0584238838d071e102c4be88af035a01f449d440b818e112c20e898d116a1b8c205444b871a0e4c814904108963d722f8c38d07220e4c7ad84431e9d102e0b78d74835b031c371918b1876053c35740c7818e1f4c23a87df0fd606b448b8989117a05cc3eb840a835b031c3e9847508e20bbc20587510fa6164c1c6838f220a12941e7807d035a17c2177c01b005a05841c683930f4225f2063c7d3018e2a8437380c70ea20bba373c7d308170cb40ad40c78fa611d4238897f132622f439e888f0816031c48182cb11ed102e44787eb122e1f7c4c4817320a21b9c20587311ae918b6252862c8fd70ca43e947d78fa611c44bf8993029e2be41bf47518fae1f4a2f8c62d10f906b60d6822f0dce1d442f891050966259a39ec7d30b261cf2197c5930fa5043e20e8dc4805308c43e98663071e0e443718a09065e104c40085f10e5222b4014810e8fbf11b43e945f181ae103c84885f08fb702dc1418ee48fb311c43e947d78b1e1cf23bac0390ee91f5620988768fa7257432089488e7b0e341c7873c8fa30e341c9844f20511efe2218f508f770e341c784431e991ede1c7839107263d6c7ae83f31eb11ece1168e1e8aaf14cc5648557211d1ec642f8389115910562ed8414865f0b6c16980c702b6227c1978904805303442024023805a008c014801b05f51e4e16a80b719f11e3e10986d284970abc1254775993e020a3b1c55d0ec51d4611886e70ea213e440087290ea208c41c7838d0b220f3c03e87cf035a1dd425d82ef208e24023bac97711fa035c16a810e8ea3103c0d689428e0f16cc4db4389871e0e442d441ad871e0e44383415b805a008c014801b0711031e0ad80c7125e06b486f473d81220f3a0adc15b125d121e39e84868e9b0e3c1c9816d02de244c6a58986818f031c43b462d896a129c43186d71105031e49780c702b70d64196862c818f24bc014801b018e056a398c40f082625ca38ccff305fe3e22384c3910726) (ReplayFast.packedGroup 6 0x12d4407428395a6129c56742558a4214542e841d58a9217420e9c06100c601620e8ce07254a376a0e1c4e315aa138c6238bfc837b03941e2840882f3131490f41678bae0c0c2ce4163881e104461f415186de1bd431441458a9a4672016c123088a109a010c02d004202fc016824f04a205142c88740828b0544010802d028a0cca0a8c021005a179c12a824f04a2017c0a883270b22458413f86d50d721bac379807d0bea0a1c0b3821508120e940b1893d1c0222fa0b1c1631266074445241639c0218f44604151805a00840a2c6f522c104363808d5b060e345a068c05f066503167f882ff1f0d01b676a82ff1ddd00b616388e08043008443a802d08e2251c320895a809f051c762402d9282103c4a84021804223842fb82c6804f3cbc17f8f1080430344036802102c6009c4a888c7046202140168151059602dc086872910021e7450c837f127e246c342845a805b0214255814511b60b3c898402781a201b40108163010a009c4788927119e02dc0168355044604344c589990e4e06c4186873903a9009e01380210032031404280d100da093c1298231009e230c46282cb005a0d5446688d10e0e2e52027c231010a013c0a880b7021a1ca44008a19123a00b41aa898e82a3235c01688ec809f08c426d808501aa0db40d884ab028a235c472885b06aa178447d8a190db22e5433a87110ff60f6c3118597101a190c02741458462021405b848702190346036802102c602141b6886110f22164442886f044e138406e85e1005a22040d884ab10ca03441aa889914321b645ca86750e221fec1ed86230b7616dc406804f8c720cec1ea8151028a156c02740d1859244c4438406d8042058c127802704a6006406280d100da131c432406d810a0db412a825101aa0b2c16788c311ca23c446d8223035e1384196832b11f2226c36f8f6d00da0df2068c0d10042058c042886110f222144328227035e0a0c8cf876f0ed6200c3c683450d5613e2068c02102c60214068896d11e2233c1418223016e467c392810c81a3009c0108019018a0344042825311961f6c47240d191c2021414186b3016e231a010c30906b2258418483530386058c0138085055a0084078830b01a225b447889270506467c3b5878d06820b9448883250c7a2652068c35906a608e41b7825504a2034448f83d11246017c4838179071e193c196892a82f3139c33a8925124206f40bc821d1146059c0e943d186a60d64068891f0a5200ac013852508a20f441c786730cea24941f590f524790f46326865112560c94483438f810a178436c84db06da1d6a068c941010a0e3c3b7919f05060cb4068438f8db21c32185c08510f22214432886f0db219dc141919f0ede1dac401878d068a07c427c43098386255c0b18309110a1e244384309810a0c241858789133225b41ab892711e20a0c2c3919f07a21dac4e0878d22ae262a185c085126224fc1ab891b11b60a0c2c3919f07a21dac4e0878d22ae24d2184c0850612254426d86d9071e24c418589090bc2181a1c7c37f22621e7c3cb84a90f2a1da44a08085234227348cf82b5249a1f1c3878762861302141b685b1126e25b436d84e10bc22b8c4fc879f0f2e1e6439587950ed220c43e791a1233e01f43048927071e00b4478867313160a8440691e309060c22304c24f04a248c432789950b1e09fa2d8c7891259070e04281c3059216c416788da8c0f02141b6825504a2017c1948933127a193484587428b630b2443241c382c602141ac832b065a0c8c06882cb110a2174449860310d5034606888fa82c7070c12a824f02c6270a0e1c24f04a62a44470914f038515ee0db81ee8af302c42d8829083f71e2c0fd456781da00ba1edc1b1044e0f6a2b1c063020e361492f44ff8af613fc2bc44f38ac6159a00dc01b09e517c600d91d2808f006c023406b803601aa057c01b015d06de00d81b68bb3006c329457d803615f20c1c01b0305170600d87368b7b006c396458d80364852295c01b2321149e00d90ea8a47006c88b451f8036443228cc01b21a9145e00d90b882ff006c0bf4175803605d20c0c01b030100be00d802e8a13006c29544f191b226d2263c4c7052e3ba2263cf7b05323b62258c3031d85127615c883e89170c047bf433b84aa093c12883031dfd064e115819286731b0c30c421184221e3a119c22f0671063e119818e86270cec189432f837e0cba225c5e90855106e29e841a83d308cc0f4420989c6082220ec0a514d9000e0018dc081d7006c156808501d507f611381fc862716ac189441586d630f2205c22523e5101e8648e8a872321cc7c3438d8a7216f21bec8eb100e017c20388d4867b03943af4339859e0df20b1c02b0032058a164c08505920b2c438430d867212dc1864339919a12a4467430d8962262a185c6730cea19dc22d43098f2e1da43cf836d01aa08bc421830d04010bee2c8827e85b71f044d842878fce24dc11688a481a318f447c408591fe0b6c0428ccb07220bec207840b1115021616d88ff01a2332c91586c9010a21ac143832b065a21743018892850f360443840d191fe0b6c184828724561b24042825304a2176442980d1122a2424371832b065a228448c8f6d0ff62d743e4850906160cdc12a802b049e094400c83111ee2058435a433782de0c043d9430b84aa09441298fdf1fe2))) (q (q (ReplayFast.packedGroup 6 0x53413c81150296084c0e18c9b01ba325c30f855680b704540068001023a07b404a814b0d9a086c35e84e704161394274813f021e3f1c1e083c3002205340da80d300b6184c08982c520ce004c00a80170772146c28e82910876046417b82f902820cd40e98162823302540e181ca80b7043c1e0814d01a602540a5813f078606d427384e91f8e004408a800d000204740f681c30d9a086c35e820b09ca144428a90d300b6007c21d861102320b140a082f7039737a46ed827719210506183832304c603e43ae8db50f5a0e62087c09504f202540878547027e0f3a087c09504f6025413c813f022a0034000811d03da05340878e2f1baa33b46598e170a62018c722410f829a14bc06980950d9a04fc0b881150296084c10d84e509d209e4833826f002a004416282490396050403288090b2a165c148810e82831e944098ac91bf2050483d41cb81a6070c30f863703a20fdc06e4171870a0e1c6fc413f87ba025208ac09507ba045208ec00d257e000208ac0950296084c0e18447089e074206ec4e709ca32449458ca4812b003400083e7027e04740b88cf3012a19c40a685310cc6111c00680010436082c27480dd1a864b5c1e492b1197e32146a9811503f6353a06ec44701ba003400084e309ca2b243d588252576192204ac13f02e233cc091844701ba04741c584e509d2072c1e683c904e605346a18d531a62034c29880431592092403487a50df6202437e80950b2a0f4c1f78d4e839705c4679813f088e04746428063006a072c04187150e3a1bf43d783991a860f1c958814d1aa637946a741cb89c6139c16f41b3836610520b8c13f060605c41e382c7088614fc1e6811d0592018c1438d511a01047608e82cf07820c0c0b8411d827e0e2c06e8d49039633cc1e083c3088e048c0a68c850a62074c01a811d0f4a211c1dd8d42823b092437d809501a6092483488090df61bfc08e8285055a35ac1598d34859f0c0c68742c9860631fa163c3031a150a1e68c83031aa509de069814b0386341401a8533088a211c3818dae84b31c0c423422b804a0a4a0e1c30105c6070c143821384f605c20fdc1011d0d070e00683e7000106d60da8043007231fa0dacd0b006a325a0d8c0ff1b69058e64b8cb31916096463c414b84f610820a0ce170c0236d209fc4e509ce0a1c94582cf1a3d037630f862101ba356208ec5970b32353c9618d34821f0fbc6cd40dda54a34f202cc1631845003600684a50d8a1af435482c8801b0b24271800d09ce301c06e8173174201641938a8481bb138c00684e5181e03740d881b515aa0d5c5dc40dd801a138c02c8a85021e086c105832b17a603741178a1b0126046a06ec36709c613a45f884e7180e086c26c80dd0f361e7c3c18a3104022e1406b8a1b2226097c909844b17410376271837b0662305a02cc4a50d22138c272800d181e254c4a784e917e22cdc2738c0709b205bc06e8ad525560d641ab8bd317720d9c115867b036a01645c2811d029605041eb814f05c6130c85387f30f224ab4100411d89c6139460781b50cf608ac1b384e7180e05bc36684d90c4e33140fd872e81bb139c271800d180e05bc2728c0f166e06c4516821b09c6082c05a80b70232286a006c00d038501661b480dd0e8a0d12006c2c906b2047402c810f0d9a1af4272800d027e36049128276827f2f442538bce801b043c25284e509d2499418592ab027e43fc0f3858f001904fe27384e5027d04769538059830e043c2fb84a509ca070c18480930b22053418680d3058e047429a857510321c6c3d68457192e00dc640808300c2016208ec4a50386436c006924504260472163c6c50d7a49f43544213a5224a941ec413f850e04fc94582c6827f139c272828725160c0c08e400d8416084c0f78247027e0032186c6cd0d7a1844185c20b042646fc96581ee8593138c2728309181e30642568bfc821f043c0e1411d89ca35646a183f51a9d043e08e82c9021e13a41858b3117fe0d7c1a08bce8617139427484a718222fbc59a8bd105ae10343c4410f89c630545e984e3166e0b5c2728c0f09ce301c948810f17f90b2627182c909ca303c2738c0706b230641a98bb906160c942178ba08617138c31e8c1685931394274830b05922fbc254835917ed0c2e27184e506b24392164c6e3081a0b22184c3090966129c609430986da300a164c11d09ca0d6494d813f0612069c164430982de1eca164d29d150504762528213041604740f781c2823b129436286bd06121aa418482c91a5a138c27284e921ca047418585b917ee103468c42c98612129427182c9254a4b1c186811d071d0c36252830905924b1c27184e521ca0df460984e917ee10342ed833b15b61b8c95284d907ae09742a3814d071e0c3430084810f122f641a98323065a2efc5d38343183d0e3e1808df486fb1394259836d89522fea1a0c2d70f110cee25584b718250c3627284e9218a138c08e90e5061616e45fb840d1c610c2e59a84a916790b2618484e506160b2472d84a50d8a1af43548697089a300a185c1c309ca13a486284e31c6a11045fd8b3117fa2ffc2548c0306b22f3c16b8dbc8613139427490c509ce4914143928b237e0b1c16782c90606353a167c3031ab10b2623d844117f50b1e2728d151a3e0fd4685428787ae33cc17f8d04838713940e182838506) (ReplayFast.packedGroup 6 0x146c16b4421885e3b3c73483a91d8d1036511840d14650ff676782a71ed10d06156808520ce144c003834105250f6e16a807501c60ff41ed842106ae310c15cc2b904b9108603a80e307fa10840288116885f3b041538f28884301d407183fd20ce045c003849687b701d407183db07fb012c138848120cd0f6e03a836301c6310c217826f08d50afe352811884b7072c330421f843e01d42a59067002a096c140c26f065a03dc160425b88960d54140421f80ea096c1ed92890a9609bc4ec83dd07fa0ca4198821f0ba61a7435389f3029e0a1c8529283057e0d44103924087fb152c1f7c0f708f50f6632e86590a11096e9228074821f02c41f7407587b20cb408780b100ea096c1ec832b021e0fbe1b6815f0579096e1ec832d021e096c058c3590161016e73e86670cf229ac03188471c7e1e9c16c805a84b7043c065416982d2096a0c2ca95019206140e843d985aa043e048810e85af1484330410fa16e043a15cc5130a0d043e13f8075021e001c24e904d04fe043c07b82b904d20b5a087c10f022d0ebe3428482857b154475f82a71e3d043e89d841d04fe099407182ad010a0dd415e810f092a0d6a15ed13b083a0dd42434285988a0ebc5704267850e113c22690348353198408c414d89220b0203ac3ef00e904ee012818480eb03dc03a82730582124409d83550ba504ee03a809105a9047e353836280eb01d42a483d904fe099c132826906ea108408f832d0662087c2e986a703520a1415e8335077611b40a689f32092053c32383fd0276111478c843f1e35111614b82a309610ff63338e7d0ac619e2142c2ad010a0dd4336813e83530ab404283750b4e0ae4222411f884209fc132837501ee174c34e86a30d4e046432581a921920b0c1078207050a0d5412c8a5d09420cd427e8c3307fa28740818107023d0ff616c86dd0bf643044fa89fd07fa28ea142c5450c8227ca0d4c549250501d60d4832d09160f6413f826504d201d2058c0b1050a28dc16c8c44816319143208a4705b2316203ac0f707060dd41e780b101de0adc03a833508d2118461981190d3a0a1654e82d909f502c61e7837505860a147e39073239602c41aa820b130232ba142c3cf0702116c2308284835309fc133826504d206a41f7c3750cda19bc125860b173604620a6d1c7029a07840ed83ee835306a419944b386ea0b0c0fd84a9869a02b414041a986ea04e424f81a9033a03bc8e58499869a0452232c4650309122e1ec80e3214631842e3827f04ca0dd42e885d3000e1a7424543d98932152421083d88933126419680f7095236ac2e9436d86da0b64255c1650bba29fa254d2952275126613f826704ca09a424c849e894f1a74351811889330ae424c449fa1920b5c09c833289331d2c1328375083a0a0415b8495869a122e0fd84878666120e336866f0231120600382c488f74a0c16041a18baa19fc284419b8336068408a44638ada145a22dc463079d10561e7845d08ed0fd629082f687530fd416683a885ab105416a82d917a9112e2a58cae888b0fa42e742d7879e11b4203421f888a0b5c10f4445934e0b6453d443b96522d0a217c00704b90f6e2a583da884f3c3c1808f748843171c0ea44159f2228721fac3a905b2316a1f7c18502290fae2a485d487d3176409f43db8b8e17421ecc3d7090a1d2a1ebc053019101e603c8d7887ab164407c43d18122225200dc5110a36147400d84bc878b14cc62943a980c2156401c8533168e15d41658d8487230c5c92b438f80c2156492e437d828209b21bdc30309150db61b6814f02a626821b6c9ab028e26ea1b4c423108a405a1b3cedb1f5e3e221afc82920150d1683089c88687169c5174341804a17c219dc0db07210cd68b680b5098e3e1c14e8fd6861b058c17b421189320842185c06b094106d60b88362822706d462a410f846e038c087811285f31bc42c7911c85bf3db4855837e829708dc0a542cf868e2142164c5410e3d01de03b807302290b1e10790c320ae17ac204413b827618c46aa402d8c3e00b214cc02502c10a1e3e6843f08923d4a142c20b04ef02b408a415187d60fa42d6849e800300040a84263800213ca12cc0011305092e00085fc848f000424a421d80021a1a10dc0010d41084e000868a841700042e141fb800249b207dc00101f504d6000813483a7000433241d180020ea20e5c0010c51070e0008a70836b000438241b180021f0a0b8c00114f1058e000862a829b00048fc414b80022ef20a0c00121f504fe0008518823b000430d411980021b4a08ac0010439043e00080c3018205d411a837501c6087435081b704ce19f206ecbf5143e103c60b40d3a0de0f4a04ac3d307e647ac3da40658e9e016e380907a80231304289825c801b187c032400181ba025402d827b029a0004299810f01a6152c833801702960f7413c81b504de004408a811d0386074c42382590f5e1e9c6d7871d0e020bcc1a98d168003016c04a826f04361b34162854b20ce0054159827b029a034c0068001023a07b41ee8247002213a42729265038636d40e88dff1b2a14c430f838b0532092a087c00d000204740f6809500b609ec1ee8247029a09bc0088115060e03740e98d5b0eba1c6c3d68765108e06c206ec09500b60f742a590670026003400086a706ca434c0b885d50b2a09ec13780110492)) (q (ReplayFast.packedGroup 6 0x18fc32089c3020e07c20cbc16300f20a020c2c28b068e0f641904169943a430450d41679866270a0b1c1b900f20b5208ec07902c603e206dc079037203e41968079037203e41b7800101b609ec19583810fda05941ac835501f60a341068215002a047414d82bc82cb01e40cb40db80f206e427880f9000209ec1958d6501b605a414d816386b2061206dc07909e203e491f8355030902e603c80ca809742940254087810e459a03cc0790e76000203cc079065611548ae8079065601e41c181b901b602e40b181ed0ded058e06d81b900f20cb407b800104ea11ac191827b02ca058c0b4416587060dbc20e80a5041613040d8852108d219820b1c4ab059a058c1fa8a7e82c7053c0a98a4a81b706e403c80db03b2036c03c823f065a03dc00081b904fa06f462f85810a8609d42358323070609ec05a836f078e052444885d31016174412a830d0d4e0c2c125866108be067c14240db80f20cb407b800104ea11ac191838304f60dbc06d8353247e09640b1816681b706e403c832d01ee000413a846b06460e0c13d823f06de099c0b482a504b206f406d83e302ca18140b342a580f20cb4000827b064603dc13a846b0372099c1c1827d06de16042c581491122202c18680b186a21a240584267870602d407b836f00021074052820b098248fc2bc834d036214841aa8661078e117c25184d1050a43dc152826685c3157c00d42bf8a8e46720f8c67914d6393473e40798002164c000807901ee09d42354079837201e20e2c4d3027d06e62c8800082d7126407d413b8b5e06e2025c68f175d00060b58615000204ec025832d07a104ee07b816b038a04ec0c6c6eb0c2504ee0e28001012604ec02583d106b20d54191818c838b05ac30a804b0276065e27881858c7a0ff20b5c16b065a04ec025843a82d703dc000809302d61a8c09d818506b20d541918619031b000403e804b07d213c414d823902da0b2c17281890f0e1e0439a877b0f1a063418281f1057d061607b816b0d4604ec0258619112905c60f1818482d7174c0b586f102e105ae09d804b0ba603dc8c9843a82770244000401b83a20332000c0010c2a05aa003c01d027500060b5801b0dea001c01081970b92172c19680f706de0d5434e811907b2012c1ac86a722c20cac1c082f104fe419c0098015002e0b84232927b022a071424d80010a46196c87a42f18b92172c37a836f02320f640a083410a4609b4000801d003e49ec312419782d6065c00d41b9869e0a3a0dac1cb21e9006e025843b000f05ac30a8117000e0774061804b23ee4914060823702d609fc128825f00de01dc017825f00de094402582d90036070c19182f1065e0d720b8c1710c31065e37a919302e32a5c0dc4007822e05ac62a8339032e001c07b825d065a05c41ad41978c26065c375836282e305ac025827f036a0c8c18f832906c603dc0b841b584da06542b4819703690ce662a816b0096491413f825f00de0ce4375869d05e20df219cc27f06c60d94191826c85b31adc19c42cb85b227fc1658b7485b30b6416689dc857f0a5c19f42398bf20afa0b5c04b0472177c025823902d50ff652282d9059a27aa11cc239022d0fa652082d9059a269214dc29b1482051c4d942bf93ee0b2c5b7429b85b20b344b2423985360c8c14d836f009608e402983e918d6204413f8381057d0fa611c88110096014c73c829b047e0dbc1edc27f057f0afc0e1423987b601441f4829b06de032c0648239003a0744195845b03090fd60a38ab687d30a6c1f483da850b2e0c166828487d3014473c823f049e0dbc2af83cf023607442c680cd06a6079c12e85110a2a183485840f1804a03c21edc04b075309fc92b83ce85e31a7435182f086db1b041a58320868305040e140738d4e01ca178c25f00de0c7c19480f702310afe288912a85731a7c15f429b809601e2140c3530195016e1e7846d0bc5012e02585e92326016a0b1c2a50536109a02dc05b009612ec1ae4085889e0a1a039c207041e4aa202dc04b0502214c13490cb041e17a4156808506ea016c3758655223a058c291405b80961854025828110a609cc15c804b0502432c429807301ce0ab404283630a560cc4137826504d217a451a846f080e016c24f85492232005c1fa84bc80b725142d1868f0d120bc41f584330a5a133402d819f94d643dc14382fd033d0ae6025828110a609a4865820f0bd20ab4042837505720bc41a8848320a90bc62d186890a110ae6025828110a6099413490cb00e6152424f4281850212ec02542b78832196c2844281809617a48c98280854f148414942818502012c2f4835d068e024c1399079042a186435c86f10bea0cca140c04b0976012c30a82810a964a12140c04b0bd2464c13f82b704ca012c14083330bd20a9c37584b322390a9e13f82b704ca012c140833306ea0d741a681fa850309a42f48375244e169c11d835d069e120a11dc5e9055a02141ba85cb07d108b68e58fc680eb08b44d3404b809601d41408075009609bc64382d4843f0bc41a880b18d1a1422025c07507b6087c1a980b1009609c41a040b187b601d410f83530572428c19680b0843f0f6c19680f700ea09bc235832b04f2087c21082a704760f740af836d085e0ff474483a91ead10861ed832b00ea09bc19680f708d6087c1ee82790476057c1b6842085af) (ReplayFast.packedGroup 6 0x150680c84471e7509362a0824c82ab3aac7c3900702aa4052126ceab1f0e401c8098ff1201a3bdc808803700c609322a0d013087e4042296c53f0a7a14c47cf42fd99d20bf2295c5331d0114a60d180490fc248d4097863289ab0ccc26a876708ed0d2e18d834b0231102607484088217051c4ed810a8a4f0dc41794523a0061e8c7c5404781d2011c202451d8dda487a28cc2cb20b6082a095c1010f09020673e80811e4501ae23b812b0665012e025806a87570ccc1d580d082fb05f41794517a0263c1407f8eb689f71e84852802689f33ffc21f900089e7279c22089ec89e300e40218e7689d309fc194925689cf0c5c70e44e584fe0c9c92b44e384fe138682a802689b71e8c7fc44d9834e11fa26ac32706520342232cffd202a3aac2328fb881a3034423b44d19f0e1e8c7fe44c784ca09fa25ecb8f1ab512de194826c896739ec1808ea68963097c03744af84fe0ca40e1417f853205840bf812f064103a60748566822b066408a4399873214f44194299802a0a62251c4a3089229a2255c449087e40c2251ca631f39127e81984432089127617a850f04b10ade36086c90d960ada24cc2630a1101ae03584a2892f07ac88340a98152066a13bc0a904ed05ae2c1816a892b00043bb44918afa425a123c45f048d122e0658171819200740b842a180020a821f2cec502023cda150cf3f1e560a8476241b99b0606e428340ab81560fb2059c3e50165121e4778b36878b145483342ef87360bbc1e241cb839610ca1a8c5e906a10136736804d1d59120654389a9082229f223dcacf016e2852233c13705ed11962ac83f68307060c20143a18a420e82231ca0308222f3222dc4d308c5099e5fc8a7f04ce2f3a225c4431f4d11160a9814f149d0d962f985e2843f0fd45e7836517f906fe0df821e887717fc79f41dd83c6077408a43ab875611da218c4d50ded06060c083c308cd04de0998136850f0f0c6a54085810a1134143442f9e7a0c047fa4425868e26fa20ccae11376104c56f43fb87f610621c9c3ff084900fe1c98043007e3b121fdd0c107f62872109c05d042510b63d08437004d109e2138f8a88530c0c79b43fd87fa273a213c3031e790dee4d48a8708262a12013c37b004d1076022841c884b201408c442387fe10b408c4421884a26fa1c3c045070d0a5608c846b05290a1601f8284883b00f40208ec68833286c5f884111829056e59c815b166d0ff65a5841316990fd659d8a5b163a0b7c59b43ef8af226fa1f4cbfd142a104c5ff43d3940e441451943d18172129a1d0c5150b9d0e7e29382c487273bc401d8f30870f00fc76a4239979e300453f823917f10e0628883a086bf00041af43378dbe0cda1b5c00110a908ee2e4823a86cb00043c44351a45617c21a6c00122290a9631782a482f31bb40bc43418dbe442219fcccb00410ce61b5842883ef0aa40fb43059e223cac14e8ec480bb000402e42fd86063d42178cf81200a0aa477842d580023c4479f82a91d890b465fe8beb081e2852166cf311f020bf47f642cb9f020c0c7984137826e04520e0c02503820e7a042c085205e0a1a15ec50b015d0ade15b8118854b0d2c17a40c18182030c017414b86c6052c1ae42a3966e1e2458e429b87260d8a0c9d2030325027e7de90131fb2403c04f9008852f2f3c3c48bfc851746fc63a40e1879e04e4070914a85070a0c6078bfd095e2b52142c0431d7d0a0687a84a284cf05bc0c9423982de277a106cf3706023fc2105cf8105fe3fb20fac5590eae356a0ecc51b077106f602284dc813f167c04f83f30fc60f4a0b1c00102c5031e1c380c6837316bc08c411d8a4204720cfc001198e37441548d3682c706c48024141800221ea08ec5610cc102e66b78162811b02e40468091022e491416841138d3a295205cc08d0de2163c8ae809104fe0ca412f806f0292157c89482d902260df2046d15d0282047411e808d22ba02e4899859104fe0c9c0a4855f0c2a0b640dc86eb04be01bc1be8e91068104768ae811d028316442aa411d8122457405c91330b2209fc128825f00de05242af861505b2044c0dc86eb0d4e172c0b4861902820474910819f062e0d442e0835b0182030c218802e8373097c037811306ca09b40cf831712bd06c60008838833f08fc19181c282d31bac2e580ae82cb18f454541638002362c8fd8cc6823b097c037826d0cae0df2071cfd31de20a8480240db8a6614bc80240b9a2b635bc254915d23ee038c8898265012207ec85b833280f3010c788400180f202e40dc800101b6150c13a833107dd01e605c81b900f20cac07c40b98372000406d85430b2603dc0b180b904ea0b040a68355195d02e60b1836f0002164c07b81b901b6150c03c83e909e205a41c183230472047414d80b902ca0d54165825905ca06243c0877b060a0a5c1518ee682cb06e40b24169995e46541aa80f882cf16943af410f842a09d416240ad815a1de206dc0010b26059c23981b900f2036c0b4810f02c505a613d800081b7059c03c80db19ee1bda06dc16701ee036c03c8021000209d416282c1042a162c199818506b6453c1ae4167800206e403c80db04ea473c13d816704fa41dc211810702d1065e1a382f50a42141a0b3c07901b603dc0008275058a039c0fa91cf04fa09ec1ba81b902c60c8c1c183c1078e065c12c81671cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x26fa002c0f108d211b402d83c300fe01ac13c808b011209cc0498005008e034426c80ae808f0c8c27d847f1612082c2248718800b09f4139827902d216cc010800509aa034419983ab00ea0d241a382eb005e011c07480b2800b11441918a7f02f601641f8800508fe48d410583970f4a1bf43ee80f707463e0c17f8fee800b01648fe83fd004e42941a1800518ba0c140a3841906b20d4c1d082f4815f42344de407f80b6024c03580f108da11a4057800100fe19048e2407f80b6024c139806b01e211b4234817100fa00041e1807f015e0174228814d204e3f14188864105a6275a0b8c05d01f215a406883470581053623482790116024c1918383029a48d43d1844a829b0dbc4e190a504b202141a9835509ad02be00089f314fe0ff45a78b4b0646180c583407f96be2d945338b4d0dbe469431d8aa716ce0d5c1ac84d480d703c402d808b04fa024c010849300d60e7c13e827902d217dc22882730786053403f80450aae02bc40988190dfa1eb4850839d089e3cca0b4c2ab1f0214d4801407f80fe3e2a0a6cff91f6a42843dc881920f6400a07bcfb3246e3eea035c05b04fa017413980f12326278c045809306660a1c02f885105d601aa03fcf831ed601fc83d40f182d203c419683290cc6016c13c808b04e609f4049807d0786053407b817082f73e1c06284d9085103de12a85190d4e099c216923501ed05c60b485d2829b19bc336814c82d303c4194866300b609e4139827d004217dc16c849313c21b3c02e852d02e21a440b4861d0a52009c05790a5102e084c412864882e303c402d827d13c2017436785f7065a0ca43318279011609cc04983630a5a01f428581710a320e1c133839b0f4e1c0405784ff161248d42a940f785d2128a078c05b078603c402d809308ee01f407b914f0dda1a9c37b84fd040e397c085841704cd03de2e980f181e2016c049827d08ee00840b48a3501ee0b64249807d0a521a9c37b89bd047103c602d809304fa11dc51a85e701ee1b3c16c8493041217dc13c808b011209cc010850b01e20c1c0bf817b0f4205f2078c3330dee090c27b802705ee03c4233417b886e43d40bd85f4829b017407c814d097505f629682cb0aae02bc409881920d21eb43b182c91f0502be2ab8def084d01ae1a8849480b701ac057805b00f7164c23683cf065209fc2749259045a01ec1b283ae80b702bc0358593079e19bc336805b0042152c34e828904aa1262035c06b00b6008423987611cbe02bc8a786ed0d3a1a9c1ad84fd0406081c0be83cf0462057c08584e284630dcc131854b024d07a613784e082fb16042c58127a50617442b180b08217017421580f880d702bc02d802102161a8c34e86a700d60c9c23781a7024e0f042c0858b04f605f44de81e9069d05f602e89f301f212ec042837504b5049e035846f064e0f3c093856b04fe101c92c84a90771049e057805b064e126a035c10b015e0084199837308ee197c2538127078209d403585bc824f016c05786a30d3a042c19984770cbe12ec1b9824b094e16cc1e7845d07661db403a84c725121e82085c0af00b60c8c195835906aa0e448e3810b079e09ec093802702fa0bd2093c6a706de0174118812682170d641b7846108ba0ecc1098a7f00b2049c0858f36872302bc02d835506460dbc116848d072209fa116c26f04ea0f3c11683a8887b3dc41818f2485d3115c3d38701093e12ac21e82e924723f2224fc49f05d248e47e544bb80ba03e41ba81188937152c1448388891b162c1c443918a960e261c08255090a198425342df9d8a0c047774231810a117c25341e984aa42b40c140af80b6174a03ac059015e07a403a8bde815f1a542c38d8105be0e245194075846201d202dc3910de245842c880af0b960f3c25d89e100b636b427440af872211b437891610b220084285848d1f8e457c057448d8b220f3a1c8c3ad0dd645842e585910bee167c36180f7079e149c1c8827f25120974833803f002600542c785e324f6117424d88d3091a13cc168448d9f723ff426e9014872316442cf83cf075a172c01085e9072201ec246459f875a167637591788a4f1a9c1d6430d8a4e0c322b3c3011fd90ee613f807b08ee0ee42b384e48b3700042cd449984961262109c7a1042602121a7c059035905360a6834f058112362e0845d091916665908d81169516560008026880f15ac20383ce80cb019482945458776101228bc0ff1d91040e28b81030a89101e20383a88b1f28d4234848c873f0a6491a8180867f110c80c430580020c12178c00105e106fe19f839e833f00ac0df40ed81da46da05cc0b9033d0aee2d582ba830b094c0c2416982d218522a9c4ab203910361d089e50df206a2093c00114fe2d345518b4f1696154c5834059824e016420642df951a308c16f8c268b0f2f6c5f0861717bd15b62c083c30ad915ae2c083cf0ad609fa208c5c51416274c2088b408afb3b342238f0a80b3104c02c456d84e615b2081c107020639c22bacb1d18ce2ce22b4c05d029a03e22b3c0ef03f50aee15d8582856f1ae415b43a797fe300453f8bcf159e2fe436e816f074d04de09b82f288c7118c5ea456386e60c6c125456186063a322adc44d087e3d722abcf2106063daa2aac3c904fd15467508ee502023f5a2a6c317004d151e82084471ebd151675781011df1) (ReplayFast.packedGroup 6 0x15246604065808a14d40008064825b14d42ff812d03ed053613d861482970404508410d8f4a1ebc3d390690e3a04320a4c33304de05fa0a0d1bf000904ee00083671df20aa480f41399fda0c047984137978631d209ac5a503a9047e35c831b061903de2d181a081c3040407b40df891e2a7a067c2790015030e0749146818304d411a8476803f008400b801f152a15ea058c0f9004d02be5798401167102b628380ad03dd02a627c8449067d003e6b98823001d027e00584b104fd00361c5800c812729b4506408780ba489c07c40818ffe1ccc0b6815c80570dbc0054019803200ac0b0407f937e109411582f280f70bcc17a8025054d01de20e828480b71124674405182320c6c12c404b84a605d4025402f82b2055c129802f036e02a2025c293052203ac10d403187ba0012014c8e72009002e00581168037046418f837c8017002c02c84548017045c014827b001608fc1918383155200c41ac88910abe006c029804b011a0d54179813880970d54179823f01e613f455583c108d21a9c21a814d004e29ac73e867903e200042c288968063002c5548383064600a413a827b011a00c485b8151093a0d4c448807e80632aa411f85810b16164c8b284fd0292157c854846903da074406f805106c2202c0258430801700a42c0858b0b2609d413d8059011a01dc018800b046e0d5c0f69177027221441e38085019e265c10f400b8abe0524018805906660234405835b00f60bb428483c7013e0d6c1a383c10016053402c808d01e602040438379197610f402d83f91e2d021e000814102c6215c26588e68103053404680f3015e0de417e805b1f3223d4049407b86b6202c04680b1064206143648579067a04e2018c05906660c1c04680f304821bb48a7855f02f21474448835b00360f1c1e08469086a047c018814d00f60d2c02e87a1074d01ee0f880810cf101de014859300b20ccc13a827b011a0d741b1823722ee01ec2af808706da258c03b813880f70d8c11b8a3906ba157c90f808706da1ae44b1832100ef0d741b182eb0181014607090b48053045c03d8051046e00a4046827f0292157c6348635229e0d5c273813880a301ec11b8c69005209fc04685d3018601dc194805122560ea203bc07b18d200a409b807706460ea203bc029011a01ec2e981370a9e030c13f8251046e046c2c681490abe18d403b8c6900b20ccc1ae9055063e09ac0cf813b0df212fc1e7413780f607b4061802904fe08dc0a48c690abe02342e981370646014489541378c6a023402c9055029604dc0f4414b89fa44ac35b851302d6257a03dc14b02ee00a40b4827f1122355428a904d00f505de0a58169065a0d6c34281490caa0294014827f10da120a0a5c02904fe05240b4808d02960c8c18b8265063e0d6c14d8685014a21b42bc8119067a1bb409c414b805201640a5833282d305a4191836282d300a41b1814b847e42dc2af801b00a60ea209dc13b0626046209ec55b0a8d03de2ff838e819b2cc459a84ad16790146288854f172e070a014c55f02920334014811704ba14544088051049e016407b823f065a0c8c37b811b0b1a006c1a982f5082a04f207bc55f04ba144c408805104de093c1b1814b06ba31a42c6858309da452402c80f7243e1adc337832f066503de0b489bd179e2ff41848d8c819f023406740cd8052045c02881ed147208fc17040298052045c408805104de157c066823f06b2006a066c55f029214740468169137a03340f18635132e0a5a066c35b019a1a1405384a1050603da014c55f02921a7c352811704ba014413781ed225e145404680cd1122006c5bf80a5047e09041ad829b099e07041a58029050213ac22e85a882d3023402e846b024f000458e8e431671041658e8aaf166d0346354910708b5033e000805d16422d342358104813f1a8c1c08126811f180c5fe40899b0a15da02cc089034a027c044805903ce42f2044c08f0112016410b821906de027c06880b5248a0a2a044d0bd00b3069c067823d0b1609ec193832b22ee033c237847508e62e2c6c3808d00b2027c0f6808f030e0234079814d02a2429404281d9032e02240b14151811a04e6013813780020de44e1411583b60452067c08f019d04761a38136819f0c9c04f823d022e033c0a4808722ee030c08e83dd07b5047609c8ddd0751037e06f82910576146c29086610529038608e8392813f023c23a811701c2361c05a823d011a069c193832b04f631d408d80e508e611bc04f81d9112203940468379138610dc179836302d2021204fc0e1022e361c0d38327065609ec13a823d0236033c0be846f08e605240ce80b518ea074444880b518ea027c2c1852105ee165204fc0e5013e135c14d843702d20bca04fc0010b2a10dc179815102ee0a0c04f41d9933a1662070c117047a07641ee825d0a2245dc07041d9847a033c13f823d033a045c12f806f03a20c9c1d48b91022d05f61e084e482f70bcc17a8171802e0f120b4c0e501be133c352817709da0b5c211414d8a7a1f2a07bcbfd1b1a2f3a03fc07f05ed03c65a58789164103460f681dd02961afc36386a8816714f42988537206d02be0b181411c9a0d7a049c7131c7e3a52044c717028101fe287830c80eb0a34147801d03b101ae29f884c80b30e2402c405b9d2a0c0c74140598bde173420640478626)) (q (ReplayFast.packedGroup 6 0x153c24b802103d6134c2b681c4801f01cc01080ed001e017c0f38359229e0d5c0f081eb03b6134c50692270d0202ac07c828f00ea14448ce89bf02b60a8a055c3570cc601cc1ac914f239603041fd814506d202aa060d1cb00560fec23282a304de0da203ac3290cc603e40fb81bf00aa0f7409680a907d2119202fc5890afe19ac0f581c4801f03b4039802103d604642488119057e07841ab80ed03ce01cc0108359229e1a440e3805f02ae05640cc811501d603a407c80fb07f6003a02fc11904ea0afc07681eb09a6441c0f0835703ce01cc1ac914f066603048778175138200ac2908a130642017c10a810f25261d7c03a83fb0499046607681eb220e01cc0108359023201540d381488233453c1ac807301da079c1ab81eb09a606340f081a704fe0ccc1da831d01f603064df815b018103b696580730009011e354811903da011a055c02b054501ce11b915d0122046a00dc6a306ae095400d80ab2512152c8d9820d090a005c0e8401ba29e0fec00d854b00e612140b385d080370d5c8a783fb2396095434e86a30042001409a8549135e03b40c1801b077902ae0628f87142610a2032c6bb00ca02aa060c02b07e902ae04681510009019604685cb00ca179c1ff801522560012032c16b0c31000e015800280af1804032404b85e64b5417a402f883e10ca00fc3c708e608d400f805703de11bc1078475077603041638405027a067c00081b6803f00bc11a805902ae007a017c02f22561524269818d0a2a10e41dd847300b2008420483fb034e04f2017c3c708e6133411a802f259607bc0dd832b06b900be055816302ae0564896851300960074017416381562a7c23984cd046a01640f7846f041e11d4060854502c204f2055c473099a08d40b180ab03de0eec16340ab82c644b428980ab20ae066a0b1c473099a08d40b181a703dd058e0ed820f08e613341ee846f08ea03042a2813d02c6067a08dc089023507fe0b98ace836f15040ff843f1e7105a613481b681a3008413f83bf01a1058e0b18169053a0aa47968fe908823f9a0ffc44d0a81057619a8e9306d101be037815c82eb01bc0ba40c180de0302028c06f00a1006e037801a805f01bc017411580de045208ec06f0239071603781c483f701bc245417d80de05f20fbc06f095d072e03781ca836b01bc0da41dd80de07720f8c06f094d07a603782b8833701bc0cd41e380de09620ecc06f04950756037821c83a701bc0fd40fb80de03ea0e8c06f03a5070e03781d0837f01bc0e1413f80de04fa08cc06f023106de4cf81be81e30ff407841a98a920012066c32d075a164402740af8056153204fca890c8229fa027c00b009d023e3208ace801701bc048800a809f0cb4195832303aa013c4f78ba5174629cc04f8ba1229e032c0478ac0813f104c7b687ff0ffa1ccc39c8359158202dc110404f86b20cac02789a9065a075452780cb011f02dc195802b02be05cc762404f86560cb40ea802b011e287c1ac8ad9019602dc027408f865a0754320808f229e032c195802b159e11ec027c15f009d023e32083e9011d00ae00081a9015e017401581b708d609d4139826f013d02be037800103b22c0c02e802b011a272c0f1825f04d202bc58e822f03d20cc437882f90476296c2d98b3d02da1b6c420879b0f321e0c4188315061e192c35882e502321a6458a868f019907a600081d483c701742ce802b0002023402e82c1167a078c59d82f90b4e0fac00241e380022dea0ecc001065207563be8b3a838301bc24141bd8446089453b8059140506de0008574824f02344e5402b824e00ac057c6f500ba45e2015c02b000202ba0d4cb31065a190459d402b824e02440154173838e051c2228a7e824f049c046849482c318541fd4137860e4292096c1a724690446096919b139101a62ae8069008a092429c838508ae06f40d287a30f4a16d414f86fd20d220243e283b11ef21d8c8cf82e702e61d643de400f937e405c77b8f871fae00f429d800e819f11ec59840b980de033a04cc06f001502260378111001501be05c808900de097c04c855481730f740444099878e022604c8279026e02e404481d4826f02d409b4099811201bc0d48559013214cc1b9836f191a01841fb8d110ee9022636786bf035215bc0b080b5178631d4922861304f21b4403780990d8e0dcc365836f097603cc02c83330cc60224647830118f5058636386bf0d960dbc0db8161097506de0d4856f1b1d06a60e081b703520dd41b781d918ea02d40b083d483b309ec0d441c1836e33f40d4830304f634da0dbc1c1178602e40d481b703ab34dc3d1809883830afc0d441b78b222f0c0b086c70d7e1b2c1b784ba835306a405a8dcb038206dc6b041c1838249bc6b341c1838235841818d24838306a405a8dcb036f1b1c1b886cf04321afc365836f04f20a241ad8c430c2612ea0d4cdcb000201bc1b883750da2338c6f68d831b460abc0ff8aee834b14cc89c408980c200e429985590111036631880d881ff03fc77e8101202d03fe07f81071e1106862818572833f0de40468486823f1b2408f41858bd246aa03bc39500ed05fe29782ee803300640bf417d848e06d20bbc3d1137d05d61478293021e09da0b5c5430b4a16442e841698afa10fc2268eca82c7268c21f844d1e31058604890bc82bb1bb423481a882a3) (ReplayFast.packedGroup 6 0x1ae43538047036d00660468549003228842ea85a113c618f450f40198bee019c1ee808d0a920064007809925962854826802302a60c1204cc54905660054895408386ba003c1ad403b883a3b5c01d8f1280ff10cc21a8515002e4a34945906700fd0206007802280cf049c59c4031805600b601883e7005900c679b8099032100b603383dd00ce00c40164067835a019c0188081010609fc06c80c48107019c02a812c810302042b7808281030f1c7fe80670262404c062844908fa0282033c0991f0e10a40188eab01323e1c01b80a5202a069c03382ff24fe3fc409782990b7e0572033c0a5202a40440188eab0ea61eb404080671ff902060d3809901020312052c099018a404404c83c71ffa110c25c83c701433ff47c38ce902ba005426c409980620264016c02d0105026604c81451e6d02660508031202a0f740164031806209e40d64031812209e41e4800500621342041c27b202900b67fe8eab014a026479b820d108e1ebc38e87a50fba41a401c838505c609bc0538fb92022092405180612412048c0e4802d076e1bec04180d5045206ca053d0a504de0c1c6ad8fb8813302940d38ffd1d56211c3d587f70f4a1f7402a812d2022187c7fe8eab0072057c23f81c7001e3fc491b83e7202602645498399066e130a052cffd014a3cdc02a8443025a4042052c44f1ff9028e25e8846814309ec0c840998d2e46cc80b4093834e0202047cf8d01170bfc7fb4087806614bc07040858dc219a465a82328087011427840418086010454d4081825e4a7a02ec2a91f09014e3318aa505a218ec5fb840f1831009609a89af0805007600383c9022d001e1e480991022014c064801d00a6028c05081d303f60f1c00e80a30142074c003820501020c8c012401d878e02041eb80a30142074c00e85710646070c012c1dd0489007605380a5004a007422883c704fe008402983bb209a46fc061851102c209b419d815500ba1d2a003c1c30ae2001a040c0cb078e0f7413f805303ce11cc23480af03f501fe015802680f337941f982db0f6901d6379808d00420af430a406580562fd45f582dd17d9008e0478023001626e2011cacf00ca01d456b841300462b0403c8a4f0dc602047a2402380460c9456c402380f22b1c56c8a4f00ea2b5c2368acf15a205bc015814f004501e623a8ad880eb01d41968ad880eb2b6403a80bf159901d604689b900ca103c6c08ac680cb2b542388ad880bf04bc23c4051806e212a025c3e5020e145a023c17d036a0754185845f042100c674c8368805f1e8c7c6400380060ce200fc0030401006e00d80791f01006e02280411e610066375917a801f01cc8a7800f005e0d5c00f804723960064352869f07f6012c02e80511385006602383572396006c00f8031005e0064007807306b2453c269805f03de083c4ec82c304ca04741fd89c280bf081c11a87e50589012e017800f0359011e039801f06b203e400d8357006200bc007914f035a056c21083fa8037007c1ab802f001e01cc1ac914f00361a7435186c900a2009c000807f01f1006e00f869d00e60d6435184bb0035007e1ab8031005e0064007807306b21bac02386a70d3a172c2e48591003e07c402e85e9000a44ac009808b04fe15340ca401f80421b241ec82b700a20ccc11a869b03de02b40e5820f2196009c2cd801f0109011e02385912439011e1ab8031005e01cc0108359229e011c26985e70bd212941bb89bf033e0412023c1e909220632018c00f00e60d648a7803106ae07b4023804b10a2017c00080f901de104409e89f280bf0d5c02581ed006200bc0078073229e21440db83e90359012e017800f004e011c018802f001e01cc1ac914f000203e407784111385011e018802f0032003c039835903ba067419983190216009a018c03100e60502018c073004200c40f6849080631bac7b18612805f00bc1ee8073000a0532017c3dd005600bc13d80b304de09e400c800f00e60d648a78031202a3ff47dc8eab0072011c83f8f36808f01842ac810c806347d432083e8805f01cc01840198dd2006433681d900e600bc0d485d0805f0064336832900e600842e583570d3a07c4032851f13820014236804b005e18ca00cc67100e619b400c83dd008e021c049805f00320d5c19483dd009601d2049c6e90042024c068408786520d5c28a82f5008e114c00c83dd001e01cc8a7802707ba000403fc9c323961042023c01907ba0ca402384d303ca077c1e484f4808f0d6400c83dd001e489c03986e906ae0ca40f180b0803319b41ab807300420d6400c81f3008e021c02e81c1027e19fc3408168808f0064194800f008e114c03f8026812709a40e2407f8dd20d5c0398359229e078c42884d30bda07b43d0807f01e1011e00c866d0dd20d5c1948331001e01cc010835901260bcc0f182a509ce214400b80250266134c0f2827f0f42011c03e818114be064c5904093803201d6007802680330d5c1948663001e01cc1ac869104f209bc00c817b00ea021c4de84b3027210bc29580390a0a0e6203ac4d305820b140738092803319b400c805f80ba07a200cc32902f6132413c801908da017a00cc4a5001e01cc1ac914f03da0064259405f886a05c421940198f420f4c16f8101052d003e03980ed001e017c13980490346125c1ac80190665017e13c827d0792))) (q (q (ReplayFast.packedGroup 6 0x2d1c2898813055a13047e9800d0acd00be0028003005a09bc1ee8fb5010e3bc2014c02100ee004a010c013000a000c01685390052019c137802080530014001826f00ce00b42ff8029116200e401940299d3a137c73640219d623bec0a58fbe802700b400980211f0200ec7c580371f0100860148021000a000c01685ff005d00860028003005a00a40098011004209fc01b82cd05e206c418b8196806f001400185ff21b200ce0bf87a70e0218f427f40298022109a009c005000e004c74680090065004e0028007005a00a40088ed51f1604040094029800e00a476a83031d8900a60168101006e3e2c009c013005100de01680030222109a019c5611cf500be0298b388017014c005402980a601ca00fc4db1f05004e00985ff000500362ac9069001a356c09b8ffe8023004412b83c90e1609cc13e83c3000a000c00f82a905e23b7477980431dc1007e00883c90e1609f41e1800500061e8c77890031ff200f493b802c80230014385800984ae0024008806d01260f9c778805b1df1004617f80030052007c04980111fe900a61e3801f8012000c29d8257005a272402687530f5a007c09585011fa6082c6558ffa803f27243a987ad1d52106c1f38eae80230444016400980060aa412b803300d9000e00f80091d66000c0248010803f002413c8eb28013000c004814504de00a47e080030e163bf4810900501b6007c5084009806a00a48108003001226fc1f3901f006e4014224808f084a017c017807a806f000c7c680930115002601a8efd1f1a00dc0149021144e1d4c39080ff001201aa01ac70b000500ce38589bf084a0162014c3c70ade0f04019900a8023136404740038006408479f827b0109000e041807f01b6018c80283851e7e3acc01a84ef0f4a41a401483031f1a02241378fc1049201840238d5b2412007c90c8307055a035477e818b0102004400186fb013a3f72044c3011e7d020e79f8083010b0c0c7c6408384de01fc06d8063200a3acc5088fc080ff0f7403f40818246048480d90a51fed01fe7c683031e7d018e79f830304f23e32019d02100c6401429e87751942061c13d8f8d06063cfc047812f0b7e03fa00fc55901ea03f4080803300c209246e780db200a0e140d2883b09ba1dd436e87a520d2356c130816d23c2209c4168783003e0624092809680f309e4291407787ba400a026c53b009901a61a3805980f60c8c041405780a601da028c059089e0a82021c05700d101067b08f3d087600b2010c04300420102017c0511f81006601790048017002c00c40778016056a03ac00b19ed01ce0058a1c80e3141c2d581b880df02e406540678172032c05c8e9907ba00ac0f689bd002d01967c58f6b1f1a3e042ff84dc80b300040714053800a456a028c3070145013e00a81470045002600480bc80830104789404d807a0d12023c5590349005e023804d17fe164400b8614809b011c01885f707d2013406580cf005611cc0af81ff1d89013602380310bee0fa4238914f0759011e598808d00b22ffc00a80730046457405a808900e22f3c3a4850c800b004c0058004808b3b142278ef0807700e40228e8c804b01dc01d4021808a014200cc0b7143a16e45104015805600840128a85003229dc00a9201220900560128015009a08dc023802b003229dc0128789150901364d48a87003229dc0c78a84808f0094542801522ee0f82012c021151611c4544863b14fd008652d8015150e009453b8047229e008c286879f0e7e00840bc8a83081629fa010ca5b004a29dc00a8a87008e453c011850d0f3e1cfc3cd87e9037a008454486e5135202dc2348a8114fe1934026879303ae07e42238458809b113421f81cf03f21162023c0210056009453b8a8506fe1e7c4018a8914fe0d040404025802a013a010c00f004229d41aa8a7708e22a140118a5b069a29fa010c471001e2a140118227035e005454386e3005629fc25a8173091207f439c837b07c61e6404880e506fe42a453b4015802a0066196809e802f004c0024015802a2a1453b802b14fe005c8918a8a802f005453f8a8514ee00ac0079115004500562c88015147e29f200ac0150026456a00ac08d1352035c53b847115121b842c885f70056296c0c28a6f002a008c05b89f902121e6c3cb807d0fd21da41e782b508d20e94540864d22e60014042814d0aca07d200ad14f02c9004e00b8019078e17dc009802b005a15241e48007077644ac00a8021004a179c20186190dd60542012c0f30056037493d8487004a02dc011800f00a5009677a8e6d1df63bcc298907b20de3792010c549005600b489580150776001c1e483c705b2124c00c8a3508d2082403a8067056204a42a8807f009a040477a8efb00f23bca00bc013003203cc015802d0a92174c846825507021214007811303e2008c06583c907764b2c1e38103004a44ac1ee89d107f6005c0e6846908e61bdc03790f50a6a0074240804708c60c1c18f804d00ca3b841ef81f4802700640798013004215241c0848501ee0702009c54913c617942f483c922560f7400984b705f500760158b3b16662cc400e8b1c80cf16940a8927b07da131454c4047804600ac05b80cf1352280c50f82dd142d007616e8a5a803300642a485d30702121494185d1001e149400e89cb0196152401592cb225628541ee801702ee) (ReplayFast.packedGroup 4 0x4e00b8007034e000403a89bc801f06ac009400b801e069c007870b0002005400183dd00150056944800f8002019c002801504f63cf41b58301001d0056000856f04f20032007c0691fe9002e00b8009800214dc2d98009001600fc4de87a100a2011406f8015005a0b3c007844f02863aa47f68ffb04e20f0c310859701363ed40638ff8801f09e473d400b8b66002c178844907ce04ea004c029001e01f4004800b8002015401340098b660004178800908923b5409d800b03d6008a014c0010a6e16cc00789bd0f42014402280df00520052016c2d5089e0bc2014c001001600fc0a78f311e6a20ec04d87af0e46012c05d4027961248d40544021800200841ee83c7002500861ee800100060f2c1df827315ce00b4010802707de0ab401782a91f0600a47b5402f9de63b84014c7731499009e000805d1de90086000802d00420aa47798ee101a62932010c02d1daa3e0c04a8f6a801f0084007804e8043003c3488001000a00840018029112201bc7888027053e047c79592a3068e1bbc038402980020014001853705aa0a8413c827b07ba01a473d842f1e6222c43d387a90e0220840208017071a19040d04021801e057a006c013004200341ee8ea8801b00a40108013000a000c297802d0bfe09bc01788110e163ed412e8f311bde)) (q (ReplayFast.packedGroup 2 0x1e4526881b0eaa0024012838700223e02004c5650002414c03240078062000402b4003806200141e183c9079a09cc015827900021c2c01a801f0036019493b8078800300140018007000601d40058003002e115400089bc8007005c005802100020024001400b8026069c0058001002e001401683c7001d) (ReplayFast.packedGroup 1 0x3800108e211a4239800300560074066800c80070f0c1e483cd000600c4002827304f20004015801f0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28264 : (runProg 6 (evenMask 217) (s28264,get4 s28264 0) p28264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h26 h38 h58 h84 h86 h88 h90 h92 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R Z7527 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4847,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2015,Z2015⟩,⟨Z2872,(R Z6544 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4030,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,(R (R Z5023 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2303,Z5962,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6739,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,Z4340,Z366,Z366⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z5341 u86 86),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u49 Z2510 49),(R Z6116 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7007,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),(R Z4668 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u92 Z1644 92) 94),Z5462,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6280,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3574,(R Z7205 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3813,(R Z7564 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R (R Z4875 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2095,(R Z5818 u106 106),Z2095,Z2095⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6579,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R Z5080 u86 86),Z1086,Z1086⟩,⟨Z2345,(R Z6002 u104 104),Z2345,Z2345⟩,⟨Z3217,(R Z6779 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z414 1),(R Z4486 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5366 u86 86) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6155,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z7054 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z604 108),Z4733,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u100 Z1754 100),(R (R Z5621 u38 38) u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2727 113),Z6336,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,Z7255,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7819 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4899,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2143,(R Z5848 u106 106),Z2143,Z2143⟩,⟨(R u58 (R u26 Z2981 26) 58),Z6623,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨Z275,Z4118,Z275,Z275⟩,⟨(R Z1177 u88 88),(R (R Z5118 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2373 u38 38),Z6038,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3253 127),Z6885,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4590 u38 38) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1469 u30 30),(R Z5393 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2551 49),Z6195,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7097,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),Z4766,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5684,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2776 u38 38),(R (R Z6375 u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3665,(R Z7318 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3978,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R Z4946 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2223 108),Z5890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,Z6695,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1205 u20 20),(R Z5175 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6088,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6918 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4618 u38 38) u102 102),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5413 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2622 113),Z6222,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z7155 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4804 u38 38) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1897,(R Z5735 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6418,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,Z7421,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R Z7535 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z4853,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2028 u104 104),(R (R Z5804 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2878,Z6555,Z2878,Z2878⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4037,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1048,(R (R Z5027 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2315,Z5968,Z2315,Z2315⟩,⟨(R u127 Z3163 127),Z6746,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z374,Z4426,Z374,Z374⟩,⟨Z1355,(R Z5346 u86 86),Z1355,Z1355⟩,⟨(R u49 Z2517 49),Z6131,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3325,(R Z7020 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z567,Z4684,Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5479 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2688 84),Z6288,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3579,(R Z7211 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7748 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4879,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,(R Z5822 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6591,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4088 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R Z5086 u86 86),Z1095,Z1095⟩,⟨Z2351,Z6016,Z2351,Z2351⟩,⟨(R Z3224 u122 122),(R Z6796 u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4500,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5370 u86 86),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u113 Z2538 113),Z6160,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7066,Z3395,Z3395⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R (R Z4742 u38 38) u102 102),(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z1783,Z5629,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6343,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7275 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u58 Z2153 58),Z5853,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z2986 58),(R Z6640 u104 104),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4156 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1184,(R Z5141 u106 106),Z1184,Z1184⟩,⟨Z2384,(R Z6047 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z6894 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z472,(R (R (R Z4596 u38 38) u102 102) u106 106),Z472,Z472⟩,⟨(R u94 Z1479 94),(R (R Z5398 u86 86) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2573 113),Z6200,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z7104,Z3465,Z3465⟩⟩,⟨⟨Z680,(R Z4788 u86 86),Z680,Z680⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5703,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2781,(R Z6388 u88 88),Z2781,Z2781⟩,⟨Z3680,Z7364,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R Z4950 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5922,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6713,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4288 u86 86) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1248,Z5190,Z1248,Z1248⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6094,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6939 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4628,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6227,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7170,Z3536,Z3536⟩⟩,⟨⟨Z715,Z4811,Z715,Z715⟩,⟨(R Z1919 u102 102),Z5751,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6428,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3719,Z7484,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R (R Z7546 u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,(R (R Z5808 u38 38) u102 102),Z2040,Z2040⟩,⟨(R Z2906 u104 104),Z6560,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4041,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1072 u86 86),(R Z5039 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2329,Z5980,Z2329,Z2329⟩,⟨Z3177,Z6754,Z3177,Z3177⟩⟩,⟨⟨Z380,Z4454,Z380,Z380⟩,⟨(R Z1363 u28 28),(R Z5351 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2525 113),Z6138,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3333,(R Z7039 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4710,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6310,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3595,Z7218,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z7756,Z35⟩,⟨(R u15 Z767 15),(R Z4884 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2125,Z5833,Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R Z6604 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1135,Z5091,Z1135,Z1135⟩,⟨Z2358,Z6023,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z6803 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4522,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6172,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3433,(R Z7085 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z622 15),Z4749,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),Z5647,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6362 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,Z7290,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4918,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6659,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨Z1191,(R (R Z5159 u38 38) u102 102),Z1191,Z1191⟩,⟨(R Z2397 u106 106),Z6062,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3262 127),Z6899,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4606 u38 38) u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1499,(R (R Z5402 u86 86) u106 106),Z1499,Z1499⟩,⟨Z2594,(R Z6206 u104 104),Z2594,Z2594⟩,⟨Z3491,(R Z7130 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z693,(R Z4793 u86 86),Z693,Z693⟩,⟨Z1871,(R (R Z5720 u38 38) u102 102),Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6394 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3689,Z7395,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z999 84),Z4963,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5946,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6727,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z349,(R Z4298 u86 86),Z349,Z349⟩,⟨Z1280,(R Z5316 u86 86),Z1280,Z1280⟩,⟨(R Z2475 u44 44),Z6103,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3295 127),(R Z6949 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4638,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5441,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R Z6240 u88 88),Z2652,Z2652⟩,⟨Z3545,(R Z7181 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z726 15),Z4830,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R (R Z5792 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6442,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3741,(R (R Z7494 u88 88) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7553 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R (R Z4871 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2055 u36 36),(R (R Z5813 u38 38) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6571,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4046,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨Z2340,Z5995,Z2340,Z2340⟩,⟨(R Z3201 u30 30),Z6761,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4462,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 Z1370 92),(R Z5360 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2529 113),(R Z6144 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,Z7047,Z3353,Z3353⟩⟩,⟨⟨(R u92 Z594 92),Z4718,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5506,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6319,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7250 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7779 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4891,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2134 u106 106),(R Z5843 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 (R u26 Z2972 26) 58),Z6616,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨Z268,Z4108,Z268,Z268⟩,⟨Z1168,Z5097,Z1168,Z1168⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R Z6866 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4542,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R Z6179 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7089 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4759 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,(R (R Z5676 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2768,(R Z6368 u88 88),Z2768,Z2768⟩,⟨Z3649,(R (R Z7313 u88 88) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R Z4941 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2212 u44 44),Z5872,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z6667,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4269 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1198,(R (R Z5163 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z6910 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z496,(R (R Z4612 u38 38) u102 102),Z496,Z496⟩,⟨(R u94 Z1542 94),(R Z5409 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2598 49),Z6212,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R Z697 u30 30),(R Z4798 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1892 u38 38),(R (R Z5724 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6411,Z2806,Z2806⟩,⟨Z3694,(R Z7407 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5005 u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6733,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z359,(R Z4306 u86 86),Z359,Z359⟩,⟨(R Z1286 u90 90),(R Z5321 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2479 u44 44),Z6110,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3316,(R Z6955 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z545 79),(R Z4652 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5455 u38 38) u102 102),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6260,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3551,Z7194,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z731 15),Z4836,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1989,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1989,Z1989⟩,⟨Z2862,Z6536,Z2862,Z2862⟩,⟨Z3756,(R Z7522 u88 88),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7528 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4850 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2874,Z6546,Z2874,Z2874⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4032,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1025,(R (R Z5024 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2304,Z5963,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R Z6741 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z369,Z4360,Z369,Z369⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u49 Z2514 49),Z6118,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7013,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z557 79),(R Z4672 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨Z2684,Z6282,Z2684,Z2684⟩,⟨Z3575,(R Z7206 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7615 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4876 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2096,(R Z5819 u106 106),Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6580,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1088,(R (R Z5081 u86 86) u106 106),Z1088,Z1088⟩,⟨Z2347,Z6007,Z2347,Z2347⟩,⟨(R u94 Z3218 94),Z6790,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4490,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5367 u86 86),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u113 Z2535 113),Z6156,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩,⟨⟨(R u92 Z605 92),(R Z4735 u86 86),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5622 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6338,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7263,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7830 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4901,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u58 Z2144 58),(R Z5849 u106 106),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6624,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨Z284,(R Z4126 u86 86),Z284,Z284⟩,⟨(R Z1179 u88 88),(R Z5120 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2374 u38 38),Z6040,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3254 127),Z6886,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z463,(R (R Z4592 u38 38) u102 102),Z463,Z463⟩,⟨(R Z1470 u30 30),(R Z5394 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2568 113),Z6196,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,Z7098,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),(R Z4784 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5688 u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2777 u38 38),(R Z6379 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3666,(R Z7325 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3980,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R Z4947 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2224 108),Z5914,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,Z6696,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,(R Z5176 u106 106),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6090,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),Z6930,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4620 u38 38) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5414 u86 86),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2632 113),Z6223,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7156 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z711 94),(R Z4806 u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1911,Z5740,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6419,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z7471 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R Z7537 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4855,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,(R (R Z5805 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2880,Z6556,Z2880,Z2880⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4038,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1064,(R (R Z5028 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2318,Z5972,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6749,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z375,(R (R Z4434 u38 38) u102 102),Z375,Z375⟩,⟨Z1356,(R Z5348 u86 86),Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z6132,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7023,Z3326,Z3326⟩⟩,⟨⟨Z576,Z4694,Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5480 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6294 u88 88),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3589,(R Z7212 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7751 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4880,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6592,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4090,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1101 u30 30),(R Z5087 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2352,Z6018,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5371 u86 86),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u113 Z2540 113),Z6163,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7068 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z4744 u106 106),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R Z1786 u36 36),(R Z5634 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6344,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7276 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4906,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2154,Z5855,Z2154,Z2154⟩,⟨Z3018,(R Z6642 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4158,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1185,Z5145,Z1185,Z1185⟩,⟨Z2390,(R Z6048 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z6895,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4598 u38 38) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u94 Z1480 94),(R (R Z5399 u86 86) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2574 113),Z6202,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,Z7105,Z3467,Z3467⟩⟩,⟨⟨Z686,(R (R (R Z4790 u38 38) u86 86) u102 102),Z686,Z686⟩,⟨(R u100 Z1860 100),Z5705,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2790,(R Z6390 u88 88),Z2790,Z2790⟩,⟨Z3683,Z7366,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z952 84),(R Z4951 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2274 108),Z5930,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u92 Z3106 92),Z6714,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4290 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,Z5191,Z1273,Z1273⟩,⟨Z2454,Z6095,Z2454,Z2454⟩,⟨(R u127 Z3292 127),Z6943,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4632,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5434 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6228,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R Z7174 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u94 Z716 94),Z4812,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1920 u102 102),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,Z7486,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R (R Z7548 u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4868 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,(R (R Z5810 u38 38) u102 102),Z2050,Z2050⟩,⟨(R Z2907 u88 88),Z6562,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4042,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1074 u86 86),(R Z5041 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2330,Z5990,Z2330,Z2330⟩,⟨(R u58 Z3183 58),Z6756,(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨(R Z400 u88 88),Z4456,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1364 u28 28),(R Z5352 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,Z7043,Z3341,Z3341⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4712,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6311,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3596,(R Z7220 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,Z7763,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4885 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2130 u106 106),Z5835,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2961 u122 122),Z6607,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z244,Z4100,Z244,Z244⟩,⟨Z1153,(R (R Z5093 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2360,Z6024,Z2360,Z2360⟩,⟨(R u63 Z3242 63),(R Z6804 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u49 Z2544 49),Z6174,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7086 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z633 15),(R Z4752 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1796 100),Z5648,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2753,(R Z6363 u88 88),Z2753,Z2753⟩,⟨Z3644,(R Z7307 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4919,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2203,Z5867,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6660,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4256 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1192,(R (R Z5160 u38 38) u102 102),Z1192,Z1192⟩,⟨(R Z2398 u102 102),Z6063,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),Z6902,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4607 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u94 Z1529 94),(R Z5404 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2595 49),(R Z6208 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z7131,Z3495,Z3495⟩⟩,⟨⟨(R Z694 u30 30),(R Z4795 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1885,(R (R Z5721 u38 38) u102 102),Z1885,Z1885⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6395 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3690,(R Z7401 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4982 u38 38) u102 102),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5947,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3124,Z6728,Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4299 u86 86),Z353,Z353⟩,⟨(R Z1282 u90 90),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2476 u44 44),Z6104,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3298 127),(R Z6950 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4640,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5450,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),Z6242,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3546,(R Z7188 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),(R Z4831 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1978,(R (R Z5793 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6443,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3742,(R Z7497 u88 88),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z7555 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R (R Z4872 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R (R Z5814 u38 38) u102 102),Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u104 104),Z6572,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4058 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1080,(R Z5073 u86 86),Z1080,Z1080⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3211,Z6762,Z3211,Z3211⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4470,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 Z1371 92),(R Z5361 u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2530 113),Z6146,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z7049,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z595 108),Z4722,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5507,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),Z6320,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,Z7251,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7780 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2135,(R Z5844 u106 106),Z2135,Z2135⟩,⟨(R u58 Z2977 58),Z6619,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R Z269 u38 38),Z4110,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1171,Z5098,Z1171,Z1171⟩,⟨(R Z2369 u38 38),Z6034,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3250 127),(R Z6867 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4544,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1466,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1466,Z1466⟩,⟨(R u49 Z2548 49),Z6182,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R Z7091 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z647 79),(R Z4761 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5677 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2771,(R Z6371 u88 88),Z2771,Z2771⟩,⟨Z3651,(R Z7314 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z3911 u86 86),Z88,Z88⟩,⟨(R u84 Z906 84),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2214 u44 44),Z5882,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z6668,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4270 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1202,(R (R Z5164 u38 38) u102 102),Z1202,Z1202⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6913,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4614 u38 38) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5410 u86 86),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2608 49),Z6218,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨(R u94 Z703 94),Z4800,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1893 u38 38),(R Z5725 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z6412,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3696,(R Z7408 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5009,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6734 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z363,(R Z4310 u86 86),Z363,Z363⟩,⟨Z1287,(R Z5323 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2493 108),Z6112,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3317,(R Z6956 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R Z4658 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5458,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6264,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3564,(R Z7195 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z732 15),(R Z4842 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2001,Z2001⟩,⟨Z2869,Z6538,Z2869,Z2869⟩,⟨Z3758,(R Z7523 u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7529 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4851,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2025 u104 104),(R (R Z5802 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2875,Z6547,Z2875,Z2875⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4034,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1039,(R (R Z5025 u38 38) u102 102),Z1039,Z1039⟩,⟨Z2313,Z5964,Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z6744,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z370,Z4364,Z370,Z370⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5344 u86 86),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2515 49),Z6120,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R Z7018 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z562,Z4676,Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5477 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2685 100),Z6284,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3577,(R Z7207 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7630,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4877,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2104,(R Z5820 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2930 49),Z6587,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1089,(R Z5084 u86 86),Z1089,Z1089⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨(R u94 Z3219 94),Z6791,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u1 Z423 1),Z4494,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 Z1427 92),(R Z5368 u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2536 113),Z6158,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z7061 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u108 Z606 108),Z4736,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1765,(R (R Z5623 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6340,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7270,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3869,Z7837,(R u1 Z45 1)⟩,⟨Z810,Z4902,Z810,Z810⟩,⟨Z2145,(R Z5850 u106 106),Z2145,Z2145⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z6630 u104 104),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R Z294 u86 86),Z4142,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),Z5124,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R Z6887 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1471 u30 30),(R Z5395 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2570 113),Z6198,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R Z7100 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z669,(R Z4786 u86 86),Z669,Z669⟩,⟨(R u100 Z1854 100),(R Z5690 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2778 u38 38),(R Z6380 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3668,(R Z7355 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3986 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z948 84),(R Z4948 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2225 108),Z5915,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u58 Z3073 58),Z6703,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4282 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1236 26),Z5187,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6091,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6932 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4621 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1553,(R Z5415 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6224,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z7159,Z3525,Z3525⟩⟩,⟨⟨(R u94 Z713 94),Z4809,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1912,Z5747,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6422 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3706,(R Z7472 u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R (R Z7539 u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4856,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2038,(R (R Z5806 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2883,Z6558,Z2883,Z2883⟩⟩,⟨⟨(R u84 Z184 84),Z4039,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u86 86),(R Z5029 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2319,(R Z5974 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6750 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z377,Z4438,Z377,Z377⟩,⟨Z1361,(R Z5349 u86 86),Z1361,Z1361⟩,⟨(R u49 Z2520 49),Z6135,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3327,Z7034,Z3327,Z3327⟩⟩,⟨⟨(R Z586 u28 28),Z4696,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5486,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2690 100),(R Z6296 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3591,(R Z7213 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R Z7752 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4881,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,Z5089,Z1129,Z1129⟩,⟨Z2354,Z6019,Z2354,Z2354⟩,⟨(R u63 Z3233 63),(R Z6800 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4518 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5372 u86 86),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2541,Z6164,Z2541,Z2541⟩,⟨Z3420,Z7080,Z3420,Z3420⟩⟩,⟨⟨Z618,Z4747,Z618,Z618⟩,⟨(R Z1787 u36 36),(R Z5635 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6350 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7279,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4910,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u58 Z2155 58),Z5856,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3024 63),(R Z6644 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4170,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1186,(R (R Z5157 u38 38) u102 102),Z1186,Z1186⟩,⟨(R (R Z2395 u102 102) u106 106),Z6050,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),Z6897,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z474,(R (R Z4602 u38 38) u102 102),Z474,Z474⟩,⟨(R u94 Z1481 94),(R (R Z5400 u86 86) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2577 113),Z6203,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩,⟨⟨Z689,(R Z4791 u86 86),Z689,Z689⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5717 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2800 u102 102),(R Z6391 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3684,(R Z7380 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,Z4955,Z969,Z969⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5939,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6717 u88 88),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4294 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5314 u86 86),Z1274,Z1274⟩,⟨Z2468,Z6096,Z2468,Z2468⟩,⟨(R u127 Z3293 127),Z6944,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4634,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5439,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6236,Z2645,Z2645⟩,⟨Z3540,Z7175,Z3540,Z3540⟩⟩,⟨⟨(R u94 Z717 94),Z4827,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1922 u102 102),(R (R Z5790 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6438,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3724,(R Z7491 u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R (R Z7549 u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5811 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6563,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z194,Z4043,Z194,Z194⟩,⟨Z1075,Z5051,Z1075,Z1075⟩,⟨Z2338,Z5991,Z2338,Z2338⟩,⟨(R u58 Z3189 58),(R Z6757 u104 104),(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩,⟨⟨(R Z401 u104 104),Z4458,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1366 u28 28),(R (R (R Z5354 u38 38) u86 86) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4714,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7764,(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R Z4886 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2131 u106 106),Z5836,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z2966 58),Z6608,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨Z1154,Z5094,Z1154,Z1154⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨(R u63 Z3247 63),Z6846,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z6176,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z7087 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),Z4753,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1798 100),Z5650,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2757,(R Z6364 u88 88),Z2757,Z2757⟩,⟨Z3645,(R Z7310 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4937 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6663,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4262 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1196,(R (R Z5161 u38 38) u102 102),Z1196,Z1196⟩,⟨(R (R Z2399 u102 102) u106 106),Z6064,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3264,(R Z6903 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z481,(R (R Z4608 u38 38) u102 102),Z481,Z481⟩,⟨(R u94 Z1530 94),(R Z5405 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2596 49),Z6210,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7133,Z3496,Z3496⟩⟩,⟨⟨(R Z695 u30 30),(R Z4796 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1886,(R (R Z5722 u38 38) u102 102),Z1886,Z1886⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6396 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3691,(R Z7402 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4014 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4993 u38 38) u102 102),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5954,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3127 63),Z6729,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z354,(R Z4300 u86 86),Z354,Z354⟩,⟨(R Z1283 u90 90),(R Z5319 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2477 u44 44),Z6106,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3299 127),(R Z6951 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4642,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6244,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3547,Z7189,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z728 15),Z4834,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1983,(R (R Z5794 u38 38) u102 102),Z1983,Z1983⟩,⟨Z2855,Z6444,Z2855,Z2855⟩,⟨Z3745,(R Z7498 u88 88),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7561 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R (R Z4873 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,(R (R Z5815 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2912,(R Z6574 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),(R Z4060 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1082,(R Z5075 u86 86),Z1082,Z1082⟩,⟨Z2343,Z5999,Z2343,Z2343⟩,⟨(R u94 Z3212 94),(R Z6765 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4478 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 Z1375 92),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z7050,Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4724,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R Z1736 u36 36),(R Z5601 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6322 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,Z7253,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7800 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),Z4895,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2141,(R Z5846 u106 106),Z2141,Z2141⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6620,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R Z270 u38 38),Z4112,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1174,Z5099,Z1174,Z1174⟩,⟨(R Z2370 u38 38),Z6035,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3251 127),Z6881,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨Z1467,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1467,Z1467⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6184,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3455,(R Z7092 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z648 79),Z4764,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1847 100),(R (R Z5678 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2774 u38 38),(R Z6372 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,(R Z7316 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3974,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4944 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u108 Z2217 108),Z5886,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),Z6691,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4271 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1203 u20 20),Z5166,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6079,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z6914,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4616 u38 38) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5411 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2610 49),Z6219,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7152 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u94 Z705 94),Z4801,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1894 u38 38),Z5729,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z6414,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R Z7409 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u106 106),Z141,Z141⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5021 u38 38) u102 102),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2301,Z5959,Z2301,Z2301⟩,⟨Z3149,Z6735,Z3149,Z3149⟩⟩,⟨⟨Z364,(R Z4312 u86 86),Z364,Z364⟩,⟨(R u26 Z1296 26),(R Z5324 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2504 u104 104),(R Z6114 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,(R Z6957 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),(R Z4660 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u30 30),Z5460,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u84 Z2680 84),(R Z6268 u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3566,Z7200,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z735 15),Z4845,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2002,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2002,Z2002⟩,⟨Z2870,Z6539,Z2870,Z2870⟩,⟨Z3759,(R (R Z7524 u88 88) u104 104),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R (R Z7532 u88 88) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4852 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2027 u104 104),(R (R Z5803 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2876,Z6548,Z2876,Z2876⟩⟩,⟨⟨(R u100 Z174 100),Z4036,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1046,(R (R Z5026 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2314,Z5966,Z2314,Z2314⟩,⟨(R u127 Z3162 127),Z6745,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z372,Z4422,Z372,Z372⟩,⟨Z1341,(R (R Z5345 u86 86) u106 106),Z1341,Z1341⟩,⟨(R u49 Z2516 49),Z6130,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,(R Z7019 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z565,Z4680,Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5478 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2686 84),Z6286,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3578,(R (R Z7208 u88 88) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7734 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4878,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,(R Z5821 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6588,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4086 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1092,(R Z5085 u86 86),Z1092,Z1092⟩,⟨Z2349,Z6015,Z2349,Z2349⟩,⟨(R u94 Z3223 94),(R Z6793 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u1 Z424 1),Z4498,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5369 u86 86),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u113 Z2537 113),Z6159,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z7062,Z3393,Z3393⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4740,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1782,(R (R Z5624 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,(R Z7272 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4903,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u58 Z2146 58),(R Z5851 u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 (R u26 Z2985 26) 58),(R Z6632 u104 104),(R u58 (R u26 Z2985 26) 58),(R u58 (R u26 Z2985 26) 58)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4154 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1181,(R (R Z5139 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2378,(R Z6046 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z6891,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1478 94),(R (R Z5397 u86 86) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2571 113),Z6199,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,Z7101,Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z4787 u86 86),Z671,Z671⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5702,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2779 u38 38),(R Z6387 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3670,Z7356,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3988 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z949 84),(R Z4949 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2241,Z5918,Z2241,Z2241⟩,⟨(R u58 Z3082 58),Z6704,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4286 u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1239 26),Z5188,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6092,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z6933,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z512,(R Z4624 u106 106),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6226,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3530,Z7160,Z3530,Z3530⟩⟩,⟨⟨(R u94 Z714 94),Z4810,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1918 u102 102),Z5750,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6426,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3716,Z7477,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R Z7542 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z4857,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2039,(R (R Z5807 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2884,Z6559,Z2884,Z2884⟩⟩,⟨⟨(R u100 Z185 100),Z4040,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1071 u86 86),(R Z5038 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2326,Z5978,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6751,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z378,(R Z4444 u106 106),Z378,Z378⟩,⟨(R Z1362 u28 28),(R Z5350 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7038,Z3328,Z3328⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4706,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2691 84),Z6298,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3593,Z7217,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7755,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R Z4883 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,Z5828,Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6596,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4096 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1130,Z5090,Z1130,Z1130⟩,⟨Z2355,Z6020,Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R Z6802 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4520 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1439 92),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2542 49),Z6170,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,(R Z7082 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z621 15),Z4748,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),Z5640,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6352 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z7288,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4912 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u58 Z2156 58),Z5858,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3025 63),(R Z6648 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4174,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1190,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1190,Z1190⟩,⟨(R (R Z2396 u102 102) u106 106),Z6051,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),Z6898,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4605 u38 38) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1482 94),(R (R Z5401 u86 86) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2593 u122 122),Z6204,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4792 u86 86) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z5718 u38 38) u102 102) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2801 u86 86),(R Z6393 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3686,(R Z7381 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4957 u38 38) u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5943,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6718,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4297 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R Z5315 u86 86),Z1277,Z1277⟩,⟨Z2469,Z6102,Z2469,Z2469⟩,⟨(R u127 Z3294 127),(R Z6946 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4636,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5440,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z6238 u88 88),Z2647,Z2647⟩,⟨Z3542,Z7179,Z3542,Z3542⟩⟩,⟨⟨Z719,(R (R Z4829 u38 38) u102 102),Z719,Z719⟩,⟨Z1923,(R (R Z5791 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6440,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R Z7492 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R (R Z7550 u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4870 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5812 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6564,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z199 1),Z4044,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨(R u58 Z3194 58),Z6760,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4460,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 Z1369 92),(R (R Z5356 u86 86) u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2528 113),(R Z6142 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7046 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z593,Z4716,Z593,Z593⟩,⟨(R (R Z1733 u36 36) u38 38),Z5503,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6318,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,Z7225,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7766,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),(R Z4887 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2133 u106 106),(R Z5838 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 (R u26 Z2969 26) 58),Z6615,(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨Z261,Z4106,Z261,Z261⟩,⟨Z1167,(R Z5095 u106 106),Z1167,Z1167⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R Z6865 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1464,Z1464⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6178 u88 88),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3451,(R (R Z7088 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z645 79),Z4755,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5651,Z1808,Z1808⟩,⟨Z2762,(R Z6367 u88 88),Z2762,Z2762⟩,⟨Z3647,(R Z7311 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R Z4939 u86 86),Z864,Z864⟩,⟨(R Z2210 u44 44),Z5871,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3056 127),Z6664,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4266 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1197,(R (R Z5162 u38 38) u102 102),Z1197,Z1197⟩,⟨(R (R Z2400 u102 102) u106 106),Z6067,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z6907,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z486,(R (R Z4610 u38 38) u102 102),Z486,Z486⟩,⟨(R u94 Z1536 94),(R Z5406 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2597 49),Z6211,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7135,Z3498,Z3498⟩⟩,⟨⟨(R Z696 u30 30),(R Z4797 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1891,(R (R Z5723 u38 38) u102 102),Z1891,Z1891⟩,⟨(R (R Z2805 u86 86) u102 102),Z6410,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3692,(R (R Z7404 u88 88) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4016 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),(R (R Z5003 u38 38) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5955,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3128 63),Z6731,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z356,(R Z4304 u86 86),Z356,Z356⟩,⟨(R Z1285 u90 90),(R (R Z5320 u86 86) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2478,Z6108,Z2478,Z2478⟩,⟨(R u127 Z3300 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4648,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R (R Z2671 u20 20) u36 36),Z6256,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3550,Z7193,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z730 15),Z4835,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1984,(R (R Z5795 u38 38) u102 102),Z1984,Z1984⟩,⟨Z2859,Z6535,Z2859,Z2859⟩,⟨Z3746,(R Z7499 u88 88),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7562 u88 88),(R u65 Z25 65)⟩,⟨Z758,(R (R Z4874 u38 38) u102 102),Z758,Z758⟩,⟨Z2089,(R (R Z5816 u38 38) u102 102),Z2089,Z2089⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6578,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u1 Z213 1),Z4064,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,(R Z5077 u86 86),Z1083,Z1083⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨(R u94 Z3213 94),Z6777,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨(R u92 Z1376 92),(R Z5365 u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2532 113),Z6148,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z7051,Z3375,Z3375⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨(R Z1737 u38 38),Z5605,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),Z6328,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7254,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7801 u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4898,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u58 Z2142 58),(R Z5847 u106 106),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 (R u26 Z2980 26) 58),Z6622,(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R Z272 u38 38),Z4114,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),Z5100,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2372 u38 38),Z6036,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3252 127),Z6884,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨(R Z1468 u30 30),(R (R Z5390 u86 86) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6194,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3456,(R Z7093 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),Z4765,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1848 100),(R (R Z5679 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2775,(R (R Z6374 u88 88) u104 104),Z2775,Z2775⟩,⟨Z3663,(R Z7317 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3976,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z917,(R (R Z4945 u86 86) u106 106),Z917,Z917⟩,⟨(R u108 Z2218 108),Z5887,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),Z6692,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4272 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1204 u20 20),(R Z5174 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z6915,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4617 u38 38) u102 102),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5412 u86 86),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2621 113),Z6220,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R Z7154 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u94 Z707 94),Z4802,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1896 u38 38),(R Z5734 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2820 63),Z6416,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3699,(R Z7416 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4028,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R (R Z5022 u38 38) u102 102) u106 106),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2302,Z5960,Z2302,Z2302⟩,⟨(R u127 Z3151 127),Z6738,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z365,(R (R Z4334 u38 38) u102 102),Z365,Z365⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z5325 u86 86),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u49 Z2509 49),(R Z6115 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),(R Z4664 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u28 28),Z5461,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u84 Z2682 84),Z6272,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3572,(R Z7202 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z737 15),Z4846,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2003,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2003,Z2003⟩,⟨Z2871,Z6540,Z2871,Z2871⟩,⟨Z3760,(R Z7525 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28264 ok28264)
