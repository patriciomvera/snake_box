import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s35486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 1098979475289178150) (lf 57349)) (node (lf 56628540203047) (lf 16643981336) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948497) (lf 131955757547606) (lf 16174948497) (lf 16174948497)) (node (lf 13724936103172250681444) (lf 972888583004946506) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 92368171745412) (lf 3506557) (lf 101167015886898) (lf 92368171745412)) (node (lf 4362412049) (lf 9150449837458353291292) (lf 4362412049) (lf 4362412049)) (node (lf 51133398278219) (lf 1044940126038065160) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 828743704423596040) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 6862891436130552741904) (lf 882808888305942588) (lf 14161191059)) (node (lf 102816351084699) (lf 8264979110216524578862) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 972882532805312532) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 9003056017858387312648) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 9298122862643030704144) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027664488512300269574) (lf 8855301946572114755638) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3490139) (lf 945847187387596838) (lf 1597587)) (node (lf 1035927981531652230) (lf 1117024657037197336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361344659) (lf 9298122896727891165262) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 1044957723055947856) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 4496719896) (lf 1098976173398655026) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 8855419025868775440412) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 12819300364) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492573) (lf 747672312182259720) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312403) (lf 9150341744470226436112) (lf 972880879779774524) (lf 10537312403)) (node (lf 68723839311925) (lf 8265105211006091182126) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 122607895887910) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 101166478606348) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 221199) (lf 1080949679992307736) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 105565599039546) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 12819300460) (lf 16175194343) (lf 16175194343)) (node (lf 3391797) (lf 945857086750343188) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 936849888971980842) (lf 1006706695)) (node (lf 1044936279962468488) (lf 8855220867485170778140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134154513055892) (lf 9150666047623862812768) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077785) (lf 1044953873624399960) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222795) (lf 123151745187875) (lf 909835988728627270) (lf 11745222795)) (node (lf 11437260579116744491030) (lf 1080956277062271016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827023) (lf 118760074313740) (lf 1827023) (lf 1827023)) (node (lf 139105000128700) (lf 936849886690279432) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 48929945346057) (lf 1080943082922737680) (lf 8560262136579375169606) (lf 48929945346057)) (node (lf 516143) (lf 1135007169977434164) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 122606687453222) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 118759604551692) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 1116988373152940056) (lf 1826967) (lf 1826967)) (node (lf 1654980) (lf 9298167921729048674362) (lf 1654980) (lf 1654980)) (node (lf 7584161873) (lf 909834883244310596) (lf 7584161873) (lf 7584161873)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 945849386410852394) (lf 13356032135)) (node (lf 1433647) (lf 7600878299267658596380) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 105015709597704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 127558314983528) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 114909770817673) (lf 756683904919994384) (lf 1098992670636671056) (lf 114909770817673)) (node (lf 136901614297257) (lf 9150666016837537234984) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 1004396185324437524) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 909801897694150664) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 8265006115321614434320) (lf 1098992666073202768) (lf 10537361555)) (node (lf 680003) (lf 16107044916) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 93464864456746) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424537) (lf 972891874627551244) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 927843783054671896) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 8855419045659984740416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1098986069003329604) (lf 16846332147) (lf 16846332147)) (node (lf 3260743) (lf 828755801064947750) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 846767996659007526) (lf 155655)) (node (lf 100617059377319) (lf 1080977167783411736) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668972421186) (lf 131956025983066) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 122609103241290) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1006739467) (lf 3408255) (lf 7674692309255023198258) (lf 1006739467)) (node (lf 1369129474180055056) (lf 119857237147676) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 67626072694811) (lf 122604674187272) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599019) (lf 7969660047360073564168) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 8043483056850111528976) (lf 8560181066288524214332) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 8265006131814288850990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 122605479362580) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 101165002031116) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 8855446040869469945872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 131953610063926) (lf 127008023109831) (lf 127008023109831)) (node (lf 1126030764498567338) (lf 108864470450246) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3309867) (lf 9002758786880050085908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 972868786225610790) (lf 1409359877)) (node (lf 57727112241161) (lf 7084306414808068325404) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564352149) (lf 9150666037728258162766) (lf 14564352149) (lf 14564352149)) (node (lf 16712130791) (lf 1099000918584492112) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094371930116) (lf 85766403686428) (lf 909830491170488380) (lf 1206980094371930116)) (node (lf 133053122240658) (lf 9298167905236374257692) (lf 133053122240658) (lf 133053122240658)) (node (lf 1567320846489067610) (lf 107764957872140) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68726792364093) (lf 7674611221371986198536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910035) (lf 8264925050528321617936) (lf 103361341521980) (lf 1677910035)) (node (lf 11658900736126696718364) (lf 9150566940944269787182) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1044928579017981964) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 864783491727163416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698537163) (lf 131953878499386) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 882810542942093372) (lf 16040943791) (lf 16040943791)) (node (lf 3359031) (lf 101165002752020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 1098979475557613610) (lf 2617368583)) (node (lf 12550791339) (lf 837755296490618908) (lf 12550791339) (lf 12550791339)) (node (lf 48934106488855) (lf 122605479125012) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 122610042896472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13892968591) (lf 12482797626) (lf 1098987173078532166) (lf 13892968591)) (node (lf 101717107957927) (lf 105564391079976) (lf 101717107957927) (lf 101717107957927)) (node (lf 106389051217826615441096736) (lf 14966030348) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056863) (lf 101164197445640) (lf 1056863) (lf 1056863))) (node (node (lf 84628054144109948558278664) (lf 7896026197850478526480) (lf 9002956974950468698186) (lf 84628054144109948558278664)) (node (lf 1564847) (lf 981886979388424244) (lf 1564847) (lf 1564847)) (node (lf 66527500738601) (lf 122607895920682) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244301) (lf 134152767569932) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 105557411659800) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 117660629778496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 945863680263340100) (lf 140753663541480) (lf 140753663541480)) (node (lf 3506497) (lf 8560226080294565445652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 972870985248866346) (lf 22541666164743)) (node (lf 131403384971431) (lf 8855256896282189807644) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 1004410478170505224) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 134155384815724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 114359947894926) (lf 837748699420622864) (lf 115461069832274) (lf 114359947894926)) (node (lf 136352328261814) (lf 11677368366) (lf 136352328261814) (lf 136352328261814)) (node (lf 843843) (lf 846758100181942292) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 936823496532164616) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 113259361976336) (lf 1098993765584830546) (lf 12550627475)) (node (lf 1728707) (lf 1080977167783411764) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1099000916034355242) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375389) (lf 1098992666072973324) (lf 3375389) (lf 3375389))) (node (node (lf 15101075617) (lf 1135009369000722456) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434513) (lf 9298167925027583557696) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 1004418178912763974) (lf 16577880243) (lf 16577880243)) (node (lf 3195211) (lf 765703203366191142) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 891803992932794406) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1117010363385823256) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698602707) (lf 136354475212896) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 111057922941002) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885804043) (lf 107212047810576) (lf 882803390747803698) (lf 2885804043)) (node (lf 1369155863667081232) (lf 138548935098396) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 120410684874907) (lf 81370235961356) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 9002677715489687502856) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 9297861653864642740240) (lf 7748569363040101335100) (lf 15944596496403)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 122605479493652) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 1044916484389896204) (lf 17249050849) (lf 17249050849))) (node (node (lf 87971467575444) (lf 9298239956233342550032) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035945575865442498) (lf 8265105215404137693238) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441600868452) (lf 122609506648144) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211569) (lf 9002776801278559600660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 1044926380263669798) (lf 4630683653)) (node (lf 15637749927) (lf 783712100559470620) (lf 15637749927) (lf 15637749927)) (node (lf 16443449541) (lf 9298140915524447191126) (lf 16443449541) (lf 16443449541)) (node (lf 16577880247) (lf 1044957723190165586) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 11677319203) (lf 1044938479991849020) (lf 5301739535)) (node (lf 64325524299827) (lf 783718697629237288) (lf 64325524299827) (lf 64325524299827)) (node (lf 1826911) (lf 108858027065356) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 765686710691774472) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 819734300642934800) (lf 1098981670956924988) (lf 5838921751)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 1004418176765280294) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 97863783038988) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 819750793317302296) (lf 1564833) (lf 1564833)) (node (lf 14698504331) (lf 8043744288718243676218) (lf 14698504331) (lf 14698504331)) (node (lf 8855513644349823500462) (lf 909830485197799484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522871) (lf 7674692292762348781588) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 7969885246033140170794) (lf 9597689991)) (node (lf 15772115115) (lf 963856087936040988) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 127558314950719) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554777) (lf 127550328922204) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1140973577) (lf 1008913531800387648) (lf 1044946176573243466) (lf 1140973577)) (node (lf 135801968418967) (lf 119858042454056) (lf 135801968418967) (lf 135801968418967)) (node (lf 141302345441489) (lf 12818677772) (lf 141302345441489) (lf 141302345441489)) (node (lf 974959) (lf 846751502910849032) (lf 974959) (lf 974959))) (node (node (lf 10330573015638421438472) (lf 9297978747454954586128) (lf 945870278205522000) (lf 10330573015638421438472)) (node (lf 141300197728441) (lf 12885426228) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960349040680) (lf 891817740988891178) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178773) (lf 103361341259788) (lf 3178773) (lf 3178773))) (node (node (lf 6509830173) (lf 123151745187864) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967751) (lf 136352327729216) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663492304) (lf 122608700588100) (lf 140753663492304) (lf 140753663492304)) (node (lf 3195205) (lf 8560262109091584475156) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 1044928579286925354) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 8264979100320919928860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956297302) (lf 1004413776705437704) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360888) (lf 101164196659208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812111379) (lf 963849490866044944) (lf 118759604715608) (lf 1812111379)) (node (lf 67623924949019) (lf 7084369475098456277038) (lf 67623924949019) (lf 67623924949019)) (node (lf 106994141370981130044981282) (lf 891794096455729172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 9002956938666584981512) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 131951059927056) (lf 1098997064119713880) (lf 14698373275)) (node (lf 1459221259480481796) (lf 1135026961187029044) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 118753430536204) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 1080969471201902616) (lf 417827) (lf 417827)) (node (lf 12396716473473078771728) (lf 117661569302606) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056519836713138) (lf 1044943978019749958) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342667) (lf 846777896155971622) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 936839988132839462) (lf 1597573)) (node (lf 819750800968704134) (lf 1135026961187029016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14698569875) (lf 138555109113976) (lf 14698569875) (lf 14698569875)) (node (lf 1135043461982863588) (lf 1004421478118785104) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624369291) (lf 1008913528579162128) (lf 936846586276347954) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 9150512887853136592924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999919527894007962) (lf 122606686879756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9298289549712696230074) (lf 7231871349203642138632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29138736029701) (lf 7084306408210998558736) (lf 936852083834486844) (lf 29138736029701)) (node (lf 33539064504349) (lf 136351119769646) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908965) (lf 1004396186532397094) (lf 1908965) (lf 1908965)) (node (lf 17249018049) (lf 945847186716147724) (lf 17249018049) (lf 17249018049))) (node (node (lf 103364831715476) (lf 10469212184) (lf 103364831715476) (lf 103364831715476)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 118759604609112) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 846777894948012052) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1220741) (lf 3514795) (lf 801734199408476202) (lf 1220741)) (node (lf 12416524425) (lf 95667980976156) (lf 12416524425) (lf 12416524425)) (node (lf 134154915823812) (lf 9298239994716249522262) (lf 134154915823812) (lf 134154915823812)) (node (lf 9150697582724241866934) (lf 1099000918718709842) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 1135014320159031342) (lf 107764488306756) (lf 9731956875)) (node (lf 1387172460931489842) (lf 864783491727261736) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 778319) (lf 114355585286156) (lf 778319) (lf 778319)) (node (lf 140754468946164) (lf 9002812823478508863496) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429642887) (lf 927820693310439440) (lf 1044942872669552708) (lf 14429642887)) (node (lf 1135012671898730652) (lf 12214255668) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 122606687322150) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 108863999754252) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 927837185984806936) (lf 1564827) (lf 1564827)) (node (lf 14027415749) (lf 8855419042361449857082) (lf 14027415749) (lf 14027415749)) (node (lf 62129722695761) (lf 891820491177246788) (lf 62129722695761) (lf 62129722695761)) (node (lf 3506491) (lf 846758101054357524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 9002920928561263624234) (lf 11208351879)) (node (lf 129205167022219) (lf 1134992876326256668) (lf 129205167022219) (lf 129205167022219)) (node (lf 119311441649815) (lf 666607518017028104) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 134148203995228) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 44532435656717) (lf 1117012567442522202) (lf 972891881070067792) (lf 44532435656717)) (node (lf 9076653869361651826838) (lf 138549740404776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564909216) (lf 134155384815628) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105591) (lf 8560172030501967134728) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 9150422809263519252496) (lf 9002983999846767853648) (lf 6107144219)) (node (lf 1153027620231119008) (lf 1135012667535654964) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 1004417077522071594) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293461) (lf 108858899480588) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 1008906378532012056) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125297862) (lf 8043744292016778559552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332435) (lf 107764958199876) (lf 8255332435) (lf 8255332435)) (node (lf 3342661) (lf 1098959680724238356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 882806693980307506) (lf 92918464454791)) (node (lf 7583686697) (lf 7600923335263932383260) (lf 7583686697) (lf 7583686697)) (node (lf 16711885015) (lf 972882532000006152) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 74772964802568) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5570453523) (lf 1134986279256260624) (lf 134152767570012) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 8855256906177794457646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 936830092729516052) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 1044909887320719368) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237069845) (lf 9150512881256066826256) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613957) (lf 7084387493895012302902) (lf 1613957) (lf 1613957)) (node (lf 7449960523) (lf 972882534818578482) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 7248510988) (lf 3490079) (lf 3490079))) (node (node (lf 15302197380) (lf 14362001432) (lf 15302197380) (lf 15302197380)) (node (lf 14027448465) (lf 136353267253326) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415221) (lf 122608834936902) (lf 68727329415221) (lf 68727329415221)) (node (lf 3178833) (lf 972878685722574886) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 7674692302657953431590) (lf 90117)) (node (lf 88859811084653856798556166) (lf 16912449560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1080987069898670224) (lf 136353804124246) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250681396) (lf 972888576562495562) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 92368641532038) (lf 3539325) (lf 1044936280565940274) (lf 92368641532038)) (node (lf 7583834153) (lf 9298023790048298139676) (lf 7583834153) (lf 7583834153)) (node (lf 67626206978131) (lf 1044957718224109576) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 6936642379230459625480) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 7084252365015470014480) (lf 7453376421863937851452) (lf 12013723795)) (node (lf 138001260109995) (lf 9150422825756193669166) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 972858889748545556) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 1098953083654602760) (lf 8658034785) (lf 8658034785))) (node (node (lf 85835946946058649289785356) (lf 8265123208911926280208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 9150449851752004452406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 105015978426428) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 6936723450620822208532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 873778601320824964) (lf 3539291) (lf 9002956955159259398182) (lf 873778601320824964)) (node (lf 1384489) (lf 1135039055815114776) (lf 1384489) (lf 1384489)) (node (lf 8929206034056095482002) (lf 8265123242996786741326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 114356457824336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206973497100812292) (lf 286744) (lf 9003056040948131495986) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 9298140883638609985564) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 12348809228) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 9002758780282980319240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 783705503489703952) (lf 8560262131081817030716) (lf 10537312389)) (node (lf 68723839311901) (lf 9150548926545760272430) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 860290894061338662) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 909820588183601164) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 1116978477548142616) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 113262180548666) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 14966784108) (lf 16175194319) (lf 16175194319)) (node (lf 3424565) (lf 972878684514615316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3260771) (lf 972878685991010346) (lf 1543577607)) (node (lf 1400875) (lf 9150368772665060474908) (lf 1400875) (lf 1400875)) (node (lf 134154915709076) (lf 9298240000213807661152) (lf 134154915709076) (lf 134154915709076)) (node (lf 113643749955258445950943320) (lf 1044957723592818776) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892706443) (lf 131948911951907) (lf 936857586492899398) (lf 13892706443)) (node (lf 11437512784544503578662) (lf 100066832859176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 118753631862796) (lf 1843297) (lf 1843297)) (node (lf 140754468896956) (lf 972878683709308936) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 18143619751945) (lf 1134986279256490000) (lf 972886378411655238) (lf 18143619751945)) (node (lf 1581247) (lf 12482723892) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 1098983323579875366) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 12348784652) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 1135002771930857496) (lf 1564815) (lf 1564815)) (node (lf 1704132) (lf 9150666026733141884986) (lf 1704132) (lf 1704132)) (node (lf 132507192074449) (lf 936856481008582724) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375425) (lf 7969903248337021779988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 9002956957358282653738) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 7896026204447548293148) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061472918) (lf 122607895642120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238713) (lf 1099005860212703327) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87970662170760) (lf 783705503086870544) (lf 972892980581695570) (lf 87970662170760)) (node (lf 136902151184553) (lf 819750793317351470) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 7969930263337716285448) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 8855301925681393827856) (lf 8560262143176444936274) (lf 10537361547)) (node (lf 1614019) (lf 16643981364) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 122606955757610) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 114355383959564) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 1008908577555300376) (lf 15100813469) (lf 15100813469)) (node (lf 1712209) (lf 9298140903429819285568) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1099000917779185732) (lf 16443662547) (lf 16443662547)) (node (lf 3293511) (lf 7453250308979743342630) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3293523) (lf 8560172046994641551398) (lf 286727)) (node (lf 96218610196615) (lf 1117005965339246616) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470404365078690807826) (lf 136354072559706) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 1044946177043005514) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812045835) (lf 3441023) (lf 846774592655032370) (lf 1812045835)) (node (lf 1369155863667130408) (lf 123155772080156) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 104575551798932480008470554) (lf 1098953083654496264) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 666607517815701512) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 8264843985735028801552) (lf 891816087560699964) (lf 14161436819)) (node (lf 9224227824150620029082) (lf 9150449847353957941294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1044916484390510612) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 846758097832804364) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386186389) (lf 9150593946049359642640) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 136351656640566) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639371844329750628) (lf 122608835559494) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326251) (lf 828755799856988180) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3293533) (lf 9002983976757023670310) (lf 4630585349)) (node (lf 7046766601) (lf 92369446043676) (lf 7046766601) (lf 7046766601)) (node (lf 16443400389) (lf 9298239990318203011150) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 1004421478253002834) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 95661001654307) (lf 936852088934760508) (lf 1171471)) (node (lf 133053390676114) (lf 9150666010240467468316) (lf 133053390676114) (lf 133053390676114)) (node (lf 1567305453124927516) (lf 107758515421196) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658419772) (lf 7748398197666958622728) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910023) (lf 8855220860888101011472) (lf 1098981670956793916) (lf 1677910023)) (node (lf 12953559227) (lf 8855446057362144362542) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 1098971775351734284) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 11274616856) (lf 1319067) (lf 1319067)) (node (lf 15772278987) (lf 136351925076026) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 882808887433527356) (lf 16040911055) (lf 16040911055)) (node (lf 3408183) (lf 1098979474081218580) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 7453367404769078444074) (lf 4764852231)) (node (lf 11745452171) (lf 864776894657495068) (lf 11745452171) (lf 11745452171)) (node (lf 65426781003847) (lf 122606687084582) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417176) (lf 1098997069152944216) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 7600842263877932630150) (lf 12885426211) (lf 945866984770912330) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 9298023796645367906344) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095537184) (lf 127556167467020) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 1098979473275912200) (lf 1007735) (lf 1007735))) (node (node (lf 10330573015638421454868) (lf 8264961079325340647440) (lf 8560262138778398425162) (lf 10330573015638421454868)) (node (lf 1581121) (lf 1008908577555300404) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 882810541734133802) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 972880879511109644) (lf 3260685) (lf 3260685))) (node (node (lf 2214830105) (lf 426008) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644899552838074382) (lf 119859653066816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507124957392) (lf 1004418178778546244) (lf 132507124957392) (lf 132507124957392)) (node (lf 3522881) (lf 936830093601931284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271621) (lf 3375481) (lf 1044928579018391594) (lf 13745036271621)) (node (lf 855780147877691534) (lf 9297978754052024352796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348761) (lf 891817738707189768) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956054201) (lf 666607512983797768) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 936836693155233928) (lf 864770297587499024) (lf 1098993770148298834) (lf 936836693155233928)) (node (lf 136351858475176) (lf 1008901980485484590) (lf 136351858475176) (lf 136351858475176)) (node (lf 843811) (lf 882810540257738772) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 117657408552976) (lf 118754504310872) (lf 14698111123)) (node (lf 1613893) (lf 1008923970718318644) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 105015709941810) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391773) (lf 1044950569250865164) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453062800) (lf 12885426200) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192721) (lf 9150666030031676768320) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 1004421477447696454) (lf 16846315731) (lf 16846315731)) (node (lf 3244363) (lf 828760199111524390) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 909818390368567334) (lf 1106053)) (node (lf 100617059360903) (lf 1008926169741606936) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309215443) (lf 138553498501216) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 1098989367538212938) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033385995) (lf 878307490117713936) (lf 9002893911361545863218) (lf 5033385995)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 122605478772748) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 6272640657369000624136) (lf 16846250203) (lf 16846250203))) (node (node (lf 29138736029715) (lf 6420223621556246741008) (lf 7969930291925018607676) (lf 29138736029715)) (node (lf 35738222026805) (lf 119858445107246) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 1098959680724262932) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 81371108376588) (lf 17249050817) (lf 17249050817))) (node (node (lf 846764701413228692) (lf 9298275985030361579536) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 963883583311200390) (lf 8855401025763917086774) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 122609640865874) (lf 1957999) (lf 1957999)) (node (lf 3244337) (lf 828760197903564820) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 9003056034351061729318) (lf 10000343173)) (node (lf 101716168335497) (lf 6715398554930970476572) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564237461) (lf 8855446079352376918102) (lf 14564237461) (lf 14564237461)) (node (lf 16577781975) (lf 115455969452114) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 13087653934) (lf 103366441926716) (lf 5301723147)) (node (lf 64324987412501) (lf 95668786282536) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 122608834625548) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 828760197098258440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 837748699420852240) (lf 891820485607211076) (lf 12282159251)) (node (lf 12953559197) (lf 9298239972726016966702) (lf 12953559197) (lf 12953559197)) (node (lf 15638257831) (lf 1004421475300212774) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 1098976173398310924) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 837765192095219736) (lf 1826977) (lf 1826977)) (node (lf 15772246155) (lf 8265105217603160948794) (lf 15772246155) (lf 15772246155)) (node (lf 1974385) (lf 936852082962071612) (lf 1974385) (lf 1974385)) (node (lf 3359035) (lf 7969840197942238478356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 909820589391822890) (lf 10134560903)) (node (lf 15771984011) (lf 981870486713958428) (lf 15771984011) (lf 15771984011)) (node (lf 119311441748167) (lf 105012487356424) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 127558314950748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5435957263) (lf 1116999922857476160) (lf 111063023321162) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 123156577386536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622460577) (lf 7248535564) (lf 123709622460577) (lf 123709622460577)) (node (lf 974943) (lf 8560136001704948105224) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 102264245534736) (lf 972891874896052304) (lf 1269787)) (node (lf 869299194305118368) (lf 927847081589604404) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196222757368004648) (lf 1004411579963850794) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195157) (lf 1098981670956531724) (lf 3195157) (lf 3195157))) (node (node (lf 2214797329) (lf 131948911951896) (lf 2214797329) (lf 2214797329)) (node (lf 114912858267791) (lf 138551351017536) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 1044942878508122180) (lf 1990771) (lf 1990771)) (node (lf 3227973) (lf 972858890620960788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9003056036550084984874) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 8855274910680699322396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549291054346977304) (lf 936853734980976648) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9445854497302812229816) (lf 846751500762972168) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422724115) (lf 1008885487810838544) (lf 1098997068683182168) (lf 3422724115)) (node (lf 94902964506261946789871642) (lf 100067235512366) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 8560262102494514708488) (lf 1827007) (lf 1827007))) (node (node (lf 8043618171440365453450) (lf 136349106503696) (lf 127550597431388) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 1080987063388209204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 1004411580500721714) (lf 8255283307) (lf 8255283307)) (node (lf 3359007) (lf 1044953867785797644) (lf 3359007) (lf 3359007))) (node (node (lf 1384581) (lf 1116998268757737496) (lf 1384581) (lf 1384581)) (node (lf 1513271053890756624) (lf 119860592590926) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2007157) (lf 1044957722384859206) (lf 2007157) (lf 2007157)) (node (lf 3359055) (lf 882806693175001126) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8560226090190170095654) (lf 1138823)) (node (lf 1035927981531660455) (lf 1080987063388209176) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16309182611) (lf 8265105228598277226574) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 114355585384528) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 1116999919636250640) (lf 8560262125584258891826) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 9298086840443081441308) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1126021967331868826) (lf 105014769303564) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072701) (lf 7969741112153366380552) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 92368640737296) (lf 9002947960054632546364) (lf 10182728842672787832836)) (node (lf 68723570860085) (lf 138550143057966) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 860285396503117862) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 1044926379994693644) (lf 17248952545) (lf 17248952545))) (node (node (lf 270359) (lf 963856087935844376) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 9298167919530025418806) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 122610043519064) (lf 7449927727) (lf 7449927727)) (node (lf 3309875) (lf 882806691967041556) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 9002812842170206535722) (lf 13221666949)) (node (lf 15637881001) (lf 7895990175650529263644) (lf 15637881001) (lf 15637881001)) (node (lf 118761350267028) (lf 8855446081551400173658) (lf 118761350267028) (lf 118761350267028)) (node (lf 2039929) (lf 118760074346584) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 107215269134388) (lf 1044942878038360132) (lf 9731956871)) (node (lf 11363716799950764785684) (lf 11274715176) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1843423) (lf 122609505796108) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975676) (lf 846777894142705672) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429905047) (lf 963849490866274320) (lf 107759388033092) (lf 14429905047)) (node (lf 532543) (lf 927841584031383604) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1044940128051331110) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 111063023042572) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 963865983540641816) (lf 1826971) (lf 1826971)) (node (lf 13960298692) (lf 9150566947541339553850) (lf 13960298692) (lf 13960298692)) (node (lf 7584194665) (lf 891820484734795844) (lf 7584194665) (lf 7584194665)) (node (lf 3522875) (lf 9002857866071852417044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 7969930282029413957674) (lf 13355835527)) (node (lf 1053944579064422538) (lf 6863008536317934354460) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 118211661586583) (lf 860278797419986952) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 134155384815708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5435957261) (lf 1117015865977405536) (lf 114361558073424) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 9150566937645734903848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564843680) (lf 860278798225293332) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105583) (lf 882780301003620360) (lf 2105583) (lf 2105583))) (node (node (lf 6107127819) (lf 9297996761853464100880) (lf 114356457799760) (lf 6107127819)) (node (lf 565315) (lf 13825065012) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 1004418177033715754) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326229) (lf 111056849027084) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 1080963973643681816) (lf 6509830161) (lf 6509830161)) (node (lf 8191291231262545068174) (lf 8265105220901695832128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332403) (lf 107759388057668) (lf 8255332403) (lf 8255332403)) (node (lf 3162439) (lf 1044916484659019796) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 891813893235064882) (lf 92918464454789)) (node (lf 4362461201) (lf 8043645193033766928412) (lf 4362461201) (lf 4362461201)) (node (lf 136904298930391) (lf 1004421473286946824) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 1044909887320064008) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 6420169578360718196752) (lf 127555697737832) (lf 10134659219)) (node (lf 103916399648939) (lf 9150404811357684154414) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 1004417076045676564) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 74774039199752) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 8043744265628499492880) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 122607492628530) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 127550597431308) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 14630469656) (lf 1368103) (lf 1368103)) (node (lf 123709085573265) (lf 138552290541646) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867109) (lf 1098987168514957382) (lf 68727597867109) (lf 68727597867109)) (node (lf 3211601) (lf 101166210580518) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 846767995585265702) (lf 155653)) (node (lf 88859811120682653817520134) (lf 981897974504865816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 1004421477716131914) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 92368641532036) (lf 3359103) (lf 101167016017970) (lf 92368641532036)) (node (lf 7583637521) (lf 113260167282716) (lf 7583637521) (lf 7583637521)) (node (lf 51133398278171) (lf 105012488142856) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 7231790284410349322248) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 85771570872336) (lf 7969885255928744820796) (lf 14161207443)) (node (lf 138001260109979) (lf 9297996778346138517550) (lf 138001260109979) (lf 138001260109979)) (node (lf 1089999768121016514) (lf 1004421474092253204) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034753) (lf 747678904554258444) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 9150566924451595370512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 107764958822468) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 7231871355800711905300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3178845) (lf 972868785151868966) (lf 1089541)) (node (lf 2751782921) (lf 6420223628153316507676) (lf 2751782921) (lf 2751782921)) (node (lf 14564352197) (lf 9150593980134220103758) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 122609506025552) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094371930122) (lf 136352529055768) (lf 1098976173398786098) (lf 1206980094371930122)) (node (lf 102266796662930) (lf 8855446047466539712540) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718605853) (lf 14966784012) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 828755799051681800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771907383428) (lf 6715398548333900709904) (lf 972880880853516348) (lf 85771907383428)) (node (lf 68723570810909) (lf 8265123225404600696878) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 1004406082137194534) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 936842186350477324) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1134992876326060056) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 117660227125306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 134152767570015) (lf 16175194287) (lf 16175194287)) (node (lf 3506485) (lf 101165002620948) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 101166479015978) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 9297942725255005323292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 9298276029010826690656) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 118760074477656) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745222791) (lf 131948912074804) (lf 972886383511928902) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 7084387486198430908456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555800657) (lf 122610042732556) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056891) (lf 101164197314568) (lf 1056891) (lf 1056891))) (node (node (lf 48929945329673) (lf 7084369458605781860368) (lf 9003056051943247773766) (lf 48929945329673)) (node (lf 1564859) (lf 927843783054671924) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 1098969576328912934) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178765) (lf 127555697704972) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 100059182432280) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 141303419314385) (lf 1004417079266902084) (lf 141303419314385) (lf 141303419314385)) (node (lf 3408193) (lf 909808494763917332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3277173) (lf 972870984175124522) (lf 1122313)) (node (lf 7449468967) (lf 8043600157037493141532) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 882810539452432392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 1099005867393450088) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 936836693155233928) (lf 79168327057424) (lf 115461069701202) (lf 936836693155233928)) (node (lf 105565532897448) (lf 837765192095268910) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 122607895740436) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 936823495458422792) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 9150449830861283524624) (lf 972892975481421906) (lf 12550643867)) (node (lf 1630403) (lf 16912449588) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 1044957720505810986) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244315) (lf 1044949469739221004) (lf 3244315) (lf 3244315))) (node (node (lf 12953329809) (lf 1080966172666970136) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192783) (lf 8855446067257749012544) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 909835989198389318) (lf 16443662515) (lf 16443662515)) (node (lf 3342663) (lf 7674611237864660615206) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 882796793678037030) (lf 155659)) (node (lf 127005338443943) (lf 1008923970718318616) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512451469747699730) (lf 138553095848026) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 1044946171204460618) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885787659) (lf 3506559) (lf 846774593728774194) (lf 2885787659)) (node (lf 1369155862459121680) (lf 131951865233436) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 104576584825608357357961242) (lf 1099000913752653832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 8559955857719852957704) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 8855139796094808195088) (lf 909830484996472892) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 9298023799943902789678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 1044957719029415956) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 972858889278226444) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 9298167898639304491024) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486173319) (lf 138550679928886) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868458) (lf 111063023214666) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359023) (lf 6936741465019331723284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1044926379995136038) (lf 1409392645)) (node (lf 12416524455) (lf 8264898035527627112476) (lf 12416524455) (lf 12416524455)) (node (lf 14161584277) (lf 8265123247394833252438) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 115455097012306) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973575) (lf 95662008336430) (lf 972880885953790012) (lf 1140973575)) (node (lf 1089973376620322962) (lf 9298239962830412316700) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1567320846287716380) (lf 122608700391436) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658288700) (lf 7969759126551875895304) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 9150368766067990708240) (lf 1044938474891575356) (lf 3691192343)) (node (lf 139101174472891) (lf 9150593962542034059310) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040927463) (lf 1004413778718703654) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 101167015542796) (lf 3252619) (lf 3252619))) (node (node (lf 1319063) (lf 1080956277062172696) (lf 1319063) (lf 1319063)) (node (lf 13893197963) (lf 138550948364346) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 1004410481660166204) (lf 16040911023) (lf 16040911023)) (node (lf 3424567) (lf 7231970434992514236436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 882798992701292586) (lf 4764917767)) (node (lf 15772016811) (lf 10469408796) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151174) (lf 122608834625599) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070710125199448) (lf 1098997064119607384) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1187857) (lf 12885450816) (lf 972888582535184458) (lf 1187857)) (node (lf 135802102669479) (lf 113260972589096) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095471648) (lf 127550328922124) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 7674692286165279014920) (lf 1007727) (lf 1007727))) (node (node (lf 10330573011789929414664) (lf 8855256889685120040976) (lf 972888577434910794) (lf 10330573011789929414664)) (node (lf 11806492703664705601568) (lf 1080966172666970164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 882798991828877354) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293453) (lf 103360267517964) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 113254932578328) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 123158187999296) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 1004421477313478724) (lf 140753663541456) (lf 140753663541456)) (node (lf 3547567) (lf 9002947938064399990804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 93465736871978) (lf 22541666230281)) (node (lf 1071961176664260774) (lf 7084387479601361141788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882073) (lf 1004411577682149384) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904835801273) (lf 747672307484426248) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 114359947894920) (lf 9663873040) (lf 118759604584536) (lf 114359947894920)) (node (lf 136352328261800) (lf 1080959575597154350) (lf 136352328261800) (lf 136352328261800)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 945830694713180168) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 119856431841296) (lf 1044953868054364248) (lf 12550627467)) (node (lf 178127595151426) (lf 1008926169741606964) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117024664621465768) (lf 122607895986226) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440925) (lf 115455969345548) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 963875879145439256) (lf 319523) (lf 319523)) (node (lf 1513271053890756686) (lf 9298239982621621616704) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846315699) (lf 108858027245638) (lf 16846315699) (lf 16846315699)) (node (lf 3260747) (lf 801732000385220646) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 7748569350945473429542) (lf 1138821)) (node (lf 127005875364007) (lf 1080983764853276696) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 136355548954736) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 1099000918181838922) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 891810590002561074) (lf 5033517067)) (node (lf 32439284441139) (lf 8265069172313467502620) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 105014500835340) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 828753600028393480) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 756683905725431824) (lf 936852082760745020) (lf 15944596496389)) (node (lf 35738222026781) (lf 123156980039726) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 1099000914557960212) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 1098959680723648524) (lf 17249018097) (lf 17249018097))) (node (node (lf 103364831715482) (lf 783712100156669976) (lf 103364831715482) (lf 103364831715482)) (node (lf 1035941177349128326) (lf 8265123229802647207990) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 118759604551743) (lf 7584211051) (lf 7584211051)) (node (lf 3326257) (lf 6936777493816350752788) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122437) (lf 3473761) (lf 1098969576329019430) (lf 1122437)) (node (lf 128105521160359) (lf 6862972507520915324956) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443449493) (lf 9298167937122211463254) (lf 16443449493) (lf 16443449493)) (node (lf 16577781943) (lf 122609640243282) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 1008913530592428078) (lf 1098981675520393276) (lf 5301723143)) (node (lf 64325524299797) (lf 9150368779262130241576) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 111063492804620) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 8560090965708674318344) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642899) (lf 864770297587728400) (lf 972885278900027460) (lf 14429642899)) (node (lf 16980123837) (lf 9298276001523035996206) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 105014501277734) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 103366441533452) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 864786790262095896) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 8855401027962940342330) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 972882535489667132) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391803) (lf 846758099980615700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 8560199070791429079082) (lf 11208302727)) (node (lf 102816082649227) (lf 1008892084880834588) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415315) (lf 74773166129160) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 7248535644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140957193) (lf 16107044899) (lf 1098989372101787722) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 131952670539816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564909264) (lf 14966161420) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138689183988937637950) (lf 846751503984590856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378251) (lf 8264979093723850162192) (lf 8560262142076933308496) (lf 1946378251)) (node (lf 1153027620231151800) (lf 1008911876090232884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860028456) (lf 909820589593149482) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227925) (lf 107759387836428) (lf 3227925) (lf 3227925))) (node (node (lf 4362346521) (lf 138546787024920) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 7896134310629814681664) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1044942872669577284) (lf 7852679251) (lf 7852679251)) (node (lf 3260741) (lf 9002983966861419020308) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 1098971775352274986) (lf 9740061028098481635332)) (node (lf 4362461225) (lf 9297996768450533867548) (lf 4362461225) (lf 4362461225)) (node (lf 12691900407449987498008) (lf 1004417075240370184) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9187586568371679461560) (lf 945830694041518088) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570207763) (lf 1080943082922508304) (lf 127555697705052) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 7896026214343152943150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 972852293551194120) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 138548129792016) (lf 134148204101724) (lf 1286173)) (node (lf 1459221259480481796) (lf 1135030259721961524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 909824987639660594) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 118754504278028) (lf 3408159) (lf 3408159))) (node (node (lf 1876137) (lf 1135012667535654936) (lf 1876137) (lf 1876137)) (node (lf 15101206735) (lf 123159127523406) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867123) (lf 108864469827654) (lf 68727597867123) (lf 68727597867123)) (node (lf 3457359) (lf 909828290939273254) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 936839989206581286) (lf 1204359)) (node (lf 1035923583082487942) (lf 1117015860944044056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410953375891) (lf 8855401038958056620110) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 122609505894480) (lf 8121147507) (lf 8121147507))) (node (node (lf 909820593553129611) (lf 1135014318145765392) (lf 972875383295377458) (lf 909820593553129611)) (node (lf 102816619585683) (lf 8043744272225569259548) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331803290) (lf 122606955347980) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084845) (lf 747672311108517896) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836929063844724740) (lf 8264898028930557345808) (lf 945859282015502396) (lf 10182836929063844724740)) (node (lf 68723570860061) (lf 8265069182209072152622) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007269) (lf 1004400584578973734) (lf 2007269) (lf 2007269)) (node (lf 17248952513) (lf 91266713174028) (lf 17248952513) (lf 17248952513))) (node (node (lf 778273) (lf 981870486713761816) (lf 778273) (lf 778273)) (node (lf 58829979639883) (lf 9150666024534118629430) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 12348809308) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 909828289731313684) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1613957) (lf 3162467) (lf 882806693443436586) (lf 1613957)) (node (lf 15637749897) (lf 8043564128240474112028) (lf 15637749897) (lf 15637749897)) (node (lf 134154915823764) (lf 9150593986731289870426) (lf 134154915823764) (lf 134154915823764)) (node (lf 66528440393833) (lf 118753631895640) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745239183) (lf 113254932578339) (lf 107764488437828) (lf 11745239183)) (node (lf 1387172460931489812) (lf 981877083783725096) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1827035) (lf 115455096930316) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975676) (lf 882806691161735176) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 963870385950048390) (lf 981863889644191760) (lf 1044942872938086468) (lf 963870385950048390)) (node (lf 516155) (lf 1008906378532012084) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1044957720237375526) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 114361557975052) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 1008901980485435416) (lf 1237135) (lf 1237135)) (node (lf 13960298692) (lf 8855446063959214129210) (lf 13960298692) (lf 13960298692)) (node (lf 8657969261) (lf 1004411581708681284) (lf 8657969261) (lf 8657969261)) (node (lf 3178813) (lf 882786898073387028) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 8560226092389193351210) (lf 11208417415)) (node (lf 1548459) (lf 7084369465202851627036) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 1004393985495842824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 127556167499880) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5435957257) (lf 1135043453861691459) (lf 1044949475108126800) (lf 5435957257)) (node (lf 106115288719529) (lf 8855446054063609479208) (lf 106115288719529) (lf 106115288719529)) (node (lf 9445746397715736690848) (lf 747678908379611156) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105567) (lf 7969885227341442498568) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 105562780467216) (lf 1098992666073071696) (lf 6107389979)) (node (lf 581699) (lf 14630469684) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 972882534281707562) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375385) (lf 1044946171204288524) (lf 3375385) (lf 3375385))) (node (node (lf 6510092321) (lf 864793387331960856) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297806) (lf 9150548936441364922432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 122608700719172) (lf 7718199347) (lf 7718199347)) (node (lf 3211591) (lf 9003056024455457079316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 936849889508851762) (lf 756683911430455428)) (node (lf 7583834159) (lf 8265006121918684200988) (lf 7583834159) (lf 7583834159)) (node (lf 16711950553) (lf 74773166784520) (lf 16711950553) (lf 16711950553)) (node (lf 8389615731) (lf 74774038544392) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 702640710196887568) (lf 1099005864776204392) (lf 10403094675)) (node (lf 103916399648923) (lf 9297978763947629002798) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 945837291984273428) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 1098953083654471688) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 8265105194513416765456) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 105565330604086) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 1044957721042681906) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 1099005860212703244) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 15033171992) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079633) (lf 119861129461846) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867061) (lf 1099000917913403462) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244369) (lf 1044936279760633894) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 8560136018197622521894) (lf 90119)) (node (lf 88859811120685952352403462) (lf 1008919572671741976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033618214931) (lf 123159932829786) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 111057050501194) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1138699) (lf 3383707) (lf 1098979476094484530) (lf 1138699)) (node (lf 7583834129) (lf 117658213859356) (lf 7583834129) (lf 7583834129)) (node (lf 67626206978123) (lf 74774039224328) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 7748299118475156291592) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 7600761199080276983824) (lf 891816086486958140) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 105564793733166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 81370236551188) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 765693303332175884) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 9298140877041540218896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 122608701341764) (lf 15772246187) (lf 15772246187)) (node (lf 3195179) (lf 747678909252026388) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3244381) (lf 8560262118987189125158) (lf 872488965)) (node (lf 7046766631) (lf 756690502795198492) (lf 7046766631) (lf 7046766631)) (node (lf 16443449555) (lf 9298167932724164952142) (lf 16443449555) (lf 16443449555)) (node (lf 16712130803) (lf 1098992666073096272) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206980094170578948) (lf 85765396914204) (lf 882808893406216252) (lf 1206980094170578948)) (node (lf 133053390700723) (lf 9150593952646429409308) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057693) (lf 122608163454988) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 7453250292487068925960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 95667175669776) (lf 1044938474623041596) (lf 1237015)) (node (lf 11658630518499585720348) (lf 8855419035764380090414) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7047274567) (lf 882810541465698342) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 945849385739436044) (lf 3195139) (lf 3195139))) (node (node (lf 778263) (lf 783718697226534936) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 123157785346106) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 134155385372788) (lf 16040943823) (lf 16040943823)) (node (lf 3522869) (lf 1044936278552674324) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 101166479147050) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 819740897712701468) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 9298276037806919712880) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515480) (lf 118754504335448) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 13892706439) (lf 12482723875) (lf 108864000065606) (lf 13892706439)) (node (lf 11437512784544503480342) (lf 102265856147496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 70925010313297) (lf 6376095756) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056887) (lf 1044936277747367944) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 100065222246416) (lf 1098987168515063878) (lf 10330320810210796666888)) (node (lf 1564855) (lf 963872580610506804) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 1099000915765919782) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195149) (lf 12348915724) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 102258474123288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 113262583201856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804368) (lf 945863686705791044) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3440961) (lf 9002920916466635718676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 8560262121186212380714) (lf 13745036271623)) (node (lf 91277957943849737030778894) (lf 8264961085922410414108) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 882780300131205128) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 134148204101727) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 114358941237384) (lf 819734300642705424) (lf 1044950574619754578) (lf 114358941237384)) (node (lf 1116998273120780456) (lf 864786790262145070) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 846758098034458644) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 8560226073697495678984) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 9298023783451228373008) (lf 115455969427538) (lf 14698127515)) (node (lf 1663171) (lf 1008919572671742004) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 122606955888682) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326235) (lf 114356457701388) (lf 3326235) (lf 3326235))) (node (node (lf 15100813457) (lf 1116994970222805016) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412305) (lf 9150593972437638709312) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 1004413780866187334) (lf 16577880275) (lf 16577880275)) (node (lf 3162443) (lf 8560054953404329705510) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7969885243834116915238) (lf 286739)) (node (lf 100616656707719) (lf 1080981565829988376) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512453668770955282) (lf 131956428636256) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 1044957722653294666) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033271307) (lf 3539327) (lf 9002857882564526833714) (lf 5033271307)) (node (lf 1369155863667130384) (lf 136349911810076) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 104576584825608357357895706) (lf 105013292728332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 666607518889443336) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 9150287701274697891856) (lf 8560199080687033729084) (lf 1220629)) (node (lf 9224227823600260169882) (lf 113261375242286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 81371108990996) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 81370034634764) (lf 17249050865) (lf 17249050865))) (node (node (lf 846764701413228692) (lf 9150666003643397701648) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 127008023044231) (lf 8265069186607118663734) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441399517284) (lf 122609103994954) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178801) (lf 765693307761541140) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 91266713616422) (lf 4630618117)) (node (lf 11342766217) (lf 8855193845887406506012) (lf 11342766217) (lf 11342766217)) (node (lf 16443400341) (lf 9150566962934502342742) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 122609640112210) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 107214061076526) (lf 103366441795644) (lf 3154255887)) (node (lf 33538661834773) (lf 9298275991627431346204) (lf 33538661834773) (lf 33538661834773)) (node (lf 1567320846489067548) (lf 108864469516300) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672121417788) (lf 8560054936911655288840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 9297942718657935556624) (lf 9003056046445689634876) (lf 5838675991)) (node (lf 12685107357) (lf 9298167915131978907694) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 1004417077253636134) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 1044932977064558604) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 95661001654296) (lf 1319055) (lf 1319055)) (node (lf 15772377291) (lf 8265069188806141919290) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 1004411581171810364) (lf 16040714415) (lf 16040714415)) (node (lf 3506487) (lf 7453331363877431509012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 7453376411968333201450) (lf 4765048839)) (node (lf 12550758539) (lf 927827290380206108) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 122609640030271) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 1099000919121363032) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140973581) (lf 13087801408) (lf 111063023190090) (lf 1140973581)) (node (lf 135801968418983) (lf 117659019165736) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471083827036192) (lf 127558314950668) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007711) (lf 7969840191345168711688) (lf 1007711) (lf 1007711))) (node (node (lf 10330573015638421454856) (lf 9150404794865009737744) (lf 7969939310119389642832) (lf 10330573015638421454856)) (node (lf 106115557171361) (lf 1135009369000722484) (lf 106115557171361) (lf 106115557171361)) (node (lf 108807751488355205487820840) (lf 1004410480452206634) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326221) (lf 1044938474622779404) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 117653515960344) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967755) (lf 131954281152576) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804368) (lf 107758515617860) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3178821) (lf 972858889547218964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 1098971775352143914) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 102265050841116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769369) (lf 909832137216704520) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360920) (lf 765686706262343688) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 927820693310210064) (lf 1044953873154637912) (lf 1204243)) (node (lf 1531963) (lf 1135002771930906670) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 1004410478975811604) (lf 942147) (lf 942147)) (node (lf 1958111) (lf 945830695786921992) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 123154966773776) (lf 9003056061838852423768) (lf 14698111115)) (node (lf 178125514752004) (lf 1080983764853276724) (lf 178125514752004) (lf 178125514752004)) (node (lf 1117024664621449384) (lf 882810542271004722) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490077) (lf 1098993765584617484) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 1008911876090232856) (lf 352291) (lf 352291)) (node (lf 1513262256791076880) (lf 9298276011418640646208) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16309182643) (lf 122608834805830) (lf 16309182643) (lf 16309182643)) (node (lf 3293515) (lf 9002812839971183280166) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 7969930279830390702118) (lf 1204357)) (node (lf 127005338427527) (lf 1117012562409111576) (lf 127005338427527) (lf 127005338427527)) (node (lf 16309248211) (lf 138554572243056) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 945870277333106768) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 8560226096787239862322) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 8855364982673246896156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868874) (lf 91265840758796) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846119099) (lf 6936723444023752441864) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 6715371526736136437776) (lf 8560226102284798001212) (lf 29139004497941)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 860280998456541222) (lf 15638241477) (lf 15638241477)) (node (lf 17249018081) (lf 101166210138124) (lf 17249018081) (lf 17249018081))) (node (node (lf 103364630364308) (lf 864776894657298456) (lf 103364630364308) (lf 103364630364308)) (node (lf 1035945575395639430) (lf 8855446061760190873654) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 118760075100248) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 9002812830075578630164) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 828760199379959850) (lf 13221568645)) (node (lf 128104447402121) (lf 7084333436405832597532) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443285653) (lf 9150666042126304673878) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 1098993765584724050) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 1116999921649516590) (lf 972885284000301124) (lf 5301985295)) (node (lf 1387141674136125460) (lf 819747494782468136) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 778327) (lf 111057050353676) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 801715507710803976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 9664102416) (lf 9002983993249698086980) (lf 12282159239)) (node (lf 16980091037) (lf 864791188308672564) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 91265841201190) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 107764488110092) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 11677319192) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8265123232001670463546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 103360469106748) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440955) (lf 8560136008302017871892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 909820590465564714) (lf 13355786375)) (node (lf 129205167055019) (lf 1080949679992504348) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415303) (lf 122604673400840) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 14966161500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 44531361882121) (lf 16107044931) (lf 945870283305795664) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 136350717116456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976446263456) (lf 134148203995148) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2105595) (lf 9002857859474782650376) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 8855274904083629555728) (lf 972891875969794128) (lf 3959660571)) (node (lf 1153027620231151776) (lf 1080969471201902644) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803303) (lf 936842187357421610) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 1044943972181000204) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 12214255640) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 9150512907644345892928) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1044957722250641476) (lf 7852679219) (lf 7852679219)) (node (lf 3293509) (lf 81371108966420) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098951421956) (lf 3187075) (lf 846777896961278002) (lf 9740061028098951421956)) (node (lf 3154452497) (lf 105563585773596) (lf 3154452497) (lf 3154452497)) (node (lf 15101272279) (lf 1004418174752014344) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302006923448) (lf 972852292208394248) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3422773267) (lf 1116971880478343184) (lf 12348915804) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 8264961095818015064110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 9002983960264349253640) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 7896134284241535614992) (lf 33537051025429) (lf 33537051025429)) (node (lf 1876165) (lf 1135039055815114804) (lf 1876165) (lf 1876165)) (node (lf 7315742763) (lf 1004418177570586674) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 127550328897548) (lf 3440927) (lf 3440927))) (node (node (lf 1876101) (lf 13825064984) (lf 1876101) (lf 1876101)) (node (lf 16174948559) (lf 131955220676686) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159669) (lf 108858899685446) (lf 66528306159669) (lf 66528306159669)) (node (lf 3490127) (lf 945857087958302758) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 9002947947960004640806) (lf 1204363)) (node (lf 1035927981128999046) (lf 1135030259721961496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605092909203) (lf 9150548944137946316878) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 1044949475577888848) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 3489947672) (lf 97863783383090) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 8855401011470265925660) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 97862910623756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 8560036922513145774088) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182836931262867980292) (lf 8855193839290336739344) (lf 945859283089244220) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 9150512897748741242926) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 105015709843494) (lf 1876165) (lf 1876165)) (node (lf 17248821441) (lf 1098969576328445964) (lf 17248821441) (lf 17248821441))) (node (node (lf 221207) (lf 1008892084880637976) (lf 221207) (lf 221207)) (node (lf 50033081278475) (lf 9298239977124063477814) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 127558315606120) (lf 16175194347) (lf 16175194347)) (node (lf 3375413) (lf 936849887495585812) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3195235) (lf 909828291207708714) (lf 1105927)) (node (lf 128105521160329) (lf 8264925057125391384604) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098997070428668052) (lf 9298239996915272777818) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 70926621122665) (lf 122610042765400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 113254932701236) (lf 1098986073566904388) (lf 13892722831)) (node (lf 1499191) (lf 1008898681950601256) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 122609640030220) (lf 1827031) (lf 1827031)) (node (lf 140754468946108) (lf 909828288926007304) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 13745439023113) (lf 1008885487811067920) (lf 1098986069003436100) (lf 13745439023113)) (node (lf 516151) (lf 1080963973643681844) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 105014501408806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260681) (lf 115461069619212) (lf 3260681) (lf 3260681))) (node (node (lf 1564823) (lf 1080959575597105176) (lf 1564823) (lf 1564823)) (node (lf 1704138) (lf 9150593969139103825978) (lf 1704138) (lf 1704138)) (node (lf 7584194641) (lf 909834889686761540) (lf 7584194641) (lf 7584194641)) (node (lf 3244349) (lf 9002893894868871446548) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 9002947950159027896362) (lf 13355901063)) (node (lf 1540266) (lf 100066027552796) (lf 1540266) (lf 1540266)) (node (lf 8191327264458147414166) (lf 1004396184519131144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 127550597431391) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 114908697059465) (lf 702640708586242064) (lf 114361558204496) (lf 114908697059465)) (node (lf 136902151184567) (lf 9150593959243499175976) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 1004393986301149204) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 891787499184635912) (lf 2105535) (lf 2105535))) (node (node (lf 85232590957988797898440714) (lf 7896071233846752313360) (lf 1044949470007853136) (lf 85232590957988797898440714)) (node (lf 614467) (lf 15033172020) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 1004421475568648234) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408153) (lf 1098989367538040844) (lf 3408153) (lf 3408153))) (node (node (lf 10805813393) (lf 12482723864) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125265038) (lf 8265123235300205346880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 1098986074036666436) (lf 16577896691) (lf 16577896691)) (node (lf 3227975) (lf 1098959680724369428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 972878686527881266) (lf 79174032212100)) (node (lf 7583686673) (lf 8855301932278463594524) (lf 7583686673) (lf 7583686673)) (node (lf 136354476007638) (lf 122604674056200) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615723) (lf 1098953083653816328) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 6715317483540607893520) (lf 134152767570028) (lf 12013707411)) (node (lf 138001394393267) (lf 102266258800686) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 1004418175557320724) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 1044909887589253128) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 9150548910053085855760) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504854511682) (lf 8043645207327418089526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 1098976173398679602) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 134148204101644) (lf 3211559) (lf 3211559))) (node (node (lf 30239724199943) (lf 16107044888) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101206673) (lf 123159664394326) (lf 15101206673) (lf 15101206673)) (node (lf 66528306044981) (lf 945866978798223434) (lf 66528306044981) (lf 66528306044981)) (node (lf 3260753) (lf 101166210711590) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p35486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe421c9c3650725117625f845c88bf12fc22f435586860d521a9c34306a5465e2d19196893f12f424f449b897a126a24cc4bd0931127625e849c89af12ec26b44d58976135226dc4bb09b54b0e1b292c2a5d3147492151cf897e473a8f0c34723c14b9e28a8618a5cb03cc14b924f023d4b8e0a592e190661d86438876084df086410f853704dd4b7e3b48184a5bb00c48f852db823e49948f852d98a2a159c96bc4fb0c31204e41c88128f5b21c43d652d58b4a1722969c249060d4b460bd8e7ca59f086410d801309e607e2966c60523e24b2e3eb8866a59303cc1b952c78eb2219a962c53b0a6619c2961c0610a7a0e62960c0c50182008a95fc4b30e16132a8bfc16d22fd4af60e8883b030a1dc63e68770899f12cc26752bb8a6615aa95cc5a10b3e141295bc83310df21c443752b59da639ec0bd8e8ca5634ac495a817f030239aa95ace8b02f639e2959c5330acd4ac67418e7302fa3b42957c6d90dc21ae21b9c35b006204749328372a55b058c0e352ab8e1e1aea954ca0100da25ca953c3670b0e1412185c34506154a9601a805500f94a8e2bb808d09e20914423878b8f821e2a950c055043d4a7e29d85370de90c261248308852f07c414b4b0b84fe2c2a94ec68d06154876387921ca53721443a0c82d0e814a661b2853107294a5e299821a861b0d141865295868a1a34186529382ca0652948c6f90bfa1ab2947c1df01d109c61a48270a51b0d0c0f08352923f14342a9491381aa244c48c827d123d4a2e13692898b5a16a4282424783de0234123528788da11ac60852859e82051478443598e3e0d62941c50d06e54a0611682d7044149fe1db83cf078549f658c8bd104f625ca93dc84b0e8949e606d80dd1ce149de01c8124a4eb1b8436b8676a4e708ac1128f1aa4e33a841138efea4df1bec356526d868a17842f2830e86e300bc1b8526b8bc610ea1bac5110aee0d6c0f7808d005e091c3c283748faf20b43eb52698a3e00f40fc52678a3a18623acc82d0eb149963ec875b8f821d6a931c4f909f61a628ccc53d2331498638f83ff09b5497e38986bea4bb1c7c0f48356a4b71c4c1ab52598dfe0d3292bc4b30e0e0fac266525583ca0d5a929c35b06e314441b851ff811a47fa404c50f101149462eb80f3023a0a5c927c0ed0ea14936919870d0de9492e1b284c1097e0e6226ec71f09b949260a28f9aa48f195c33486f4a48b051408e4797812a0912076c8770f2d039e07681af01cd490e01c81f889bb12ec0f484dca483042c21142c5867e0b1291fc02b06e201c491ec73b0fa148ee0158370a473008c8ce82a105ad1e36443878ca46f20c491ac87f0ed546ee23791baa4671a243438504a46315fc2d8522f86861c6416f8358a45b0d0c1ac522b83ca03b2914c159091d0f7626080c907b9489e3478417093548963e48837907220da911c3350d754886342815d05ed487e1a28695243b167c37a44d98976136290dc4bd068a1a5c37a521983f200f401c8442a42f184c35e521583d20d62909c5ef02160aa2908c0bd033307940714197832e06ac0cc51f989e247e42c7520f856603cc08f520d8a56013c1c2520b812e13f427c825b02d2008a39dc8790e7548262d285cc8e5b1cb428c90ee8cf31a3437a46758cf21b6433a52078e1e1ae2902c1750249480e40788870eb94806351858ea3ff009c06b80a2a3fb1c943e7436d86b60db28fdc4f123f3215443b883ca3ef1a8c30351f58b7221662ba858a8e5b147487990f10b76147c85b90f10a0e3d0401791f10fa61cb442c858d0b161a942bb90ad23e7097482151f186b60dd28f7c5770b1547b6352858ca3d700d403f51e986e2163c8f3c7d323cb21a442c51dd8d4a181a3c2d1dd0f09478e42a858aa3c318dc09d82d6a3bf035405147e78fce477643b87cea3b71f4c396885923b316ec2c551d78036005403f51d58a2600c41ba51d38bda1a5c15551d181ea047a8e7c637027611828e6c1d10352132c3b98887105d1d5e43087568eeb06a440e887f0ee9472e3f388770e89196e327865b0de947260be80a8a38f04bc30f814f0c9647163b1883910e5470e1fb91c18b4617328dfc1af035a09c437482d8a37b169413851bb867e04b431082c70c961ea4443886a810b1a2c24d4083810a004c04151b9897613728dbc565236b195433386f48b23017410f458d8b2213842c645d1a36204922e5c5cb0db617428d9c5750b1d46c607e80fb038d0f762d783dca35f0d2413746c3898216bc1f046c18d821b5c36151ad9092154a8d5c4c107b91f8e41687e28fdf1fbc3c247db90ee1f9a392c7250fb5212e43b878490131a942c747318e622022394c72910951e6639887988fbb1ca43ee51a98fd621a440351a78e6a1e228d2c7e70fdf21dc42a477f90f21dfa135c34904d51cd639a87eea3471dfc43c87868efb21dc3be51a18a52154a8cfc1350272008a8cec1370266008a1abc34306ad466e345816709354666030821ea32f12f41fb83a907b946563d9888710f5464e07f82a8a32301e403d8022a31f1b7c36d824b04dd46367a180d51d89462e2e085bf21f5462607f91878bca0aa28c2c1ad036a06528c1c1af036e06528c0c2c905d145fe36f86d7049e0c328bec6df0dae0594185517b8b7e1704896517980b201740e3492d84fa0a1c496436f86b60dba8bbc1dd0699) (ReplayFast.packedGroup 6 0x4eae06a8146a7531dac5d553a7841209c49d2c1bd05b14e8e15382a5020e489a9d0c411239d4e7e29e8061072d4e76195937aa737092497ec0c925f94e668f8939781464e563a787d8a727154c9c8c7290fa14e3e03281fb0a8209029c6c69504a20c329b2c34526c94e2e019928100454e2697884caa70f05c41855375849e4dd29c2d3812606172a9c1c76f0f914e0611e85caa6331c4498c537f8e3648229bec5190476490a9bdd34504920d5c0d581af26814de63719320a6ef203c41784cea6eb0a7401147998a3215aa095c16102c64642094c12b02520a5c3cc872ea677055c99d537382c2058c011533b863a4cea92dc1e524b54dc60b38194a5c3133c9708150a6df1b6437086bea6db163c9b5c74f10bd4da631786f4a6cf16741e353658d220c2c9b1c5e90de94d8638e8356a6bf4bb41e0535d8db609c29adc7c926b320dc267534382ca4d0a9abc7350eed4d5601780a6a6a7015c03f53518b0a096a9a7c69506194d3634586bea697092499081b725294d260e693470b370c742cd5347894e1bf4266534584921b5c36d830d036e4c829a1c24926834c8499fc6e306194cf60ab933b8d060be299cc71b26314cde43287c4a66b06f48de5197a32e0ea406380c30932106401153338fee2112998c4cf25c2053a997c12303214bce38392f324ad4cb63889304a65701ec0735329869a4c040a75327a33a0b6290ec0b70791220e44184648c4704c4228459b8d06055c19e84a70dfa0744259882f10621ecc91a886505f20bdc0c281870d5e1ab490e808d0aee175c079858b10aa212c076877b048a0a5c311859b10814c96348816905460c3a991c0bd264309248d74883a4260c3a3b8c77111054c7e0ae868505f14c76299821ca63704bc0a7531983c6136a98bc1670939123e340848ea62b0ea4989c1710d2e1272988c0bd235d4c3e01a81f8a61b48dc0c3530ba44a1332984c5150ad54c1e345849ca60b079c1ff84daa60700d4945475fa46a1d7a980c7630f914bfe2d291aea5fb16bc8d752fb8a2e14c42b552f9806a020297bc7310fa94bd6340848ca5e71abc978c86510614bbe1a18358a5a71f5c3bb52a380724a2e28c81f8a5071d94417528180a2014c0e3527f8e661dda930c1a91089496628992cca4a31bf4922c4a7099548fe2d2826ca4771eec41d52398f660bda914c10b0bde0aaa90ec6ad0a1e1aba90bc1ef254548561b3927ea41f4a0410e5201868e48e28e6c4b3239947a61ad91e8a3ef0d2494551c983e249428e3c35b247d46fe23691c6a2ef00a4922488f805a4722446c50f23ed222e287920091130d14969488780564a0a442c68924390c261a4830890ff12ec930487d8676496243cc35b24751e5e2be879690ef1c742e64871896a48a2434c1b1237d218e38d9214907300c4907482d8e1a485a122c1ef0489133625984cc86ff0d741bf438586ba0e12163c33f058d08160f68204840707b4101420783da081a1d2c35f07490b0e19f82c285830cfc16042f5867a0bd2133c34104cd0a6e0f8829a853307c414c4821867645da1a6c33b06991f36018836e881b0d84206438186ba0e021c1c35d07050e1e1ae838688130d84204440b86c2102a245c4b50915123e25a848e878f12e41e347738f9a1dca3e5c7cd0f951eee3e687ba8f631f343d847a78f9a1e9a0d4c83903511dbe41c876e8fef20e43fb47c1907220823b1c8390ec5057e3e0815e80231f0400847958f821e523a7c7c10e9d1d0e3e087428f3b1f043ce4733905a1cca415c82d1055200641688008e9b20b43a6480b905a202a3fac8630fe91e8e43887a2902321c4408486590fe21f240ec87f10391ed643f87b48f4321fc3d04841910e21023b2c8870ec9206e443881a901f221c40747f3910e1fca3d9c8870f651ea644387a890c32184432482990c220a240cc86110311cde4348736904f21a441347fd90d21ff23f5c8690fd51efe43487be8f2721a43c9474990d21d2240bc879102d1fee43c87fa8f2321e43c8477b90ee1dea391c8770e45201643b88048dab223c36a484791121b52422c88d0da9210e44586d49083221436a44f1908613c241fc84109e120f641f84f08ef720f42784779908e13c23bbc84509e106a63bc81a88ee71dec0d447678eee06a23b2c7730351057e3b3815e8e6f1d940af40118e6e0042399c73300211cbe39780108e571cac00847278e4e0042391c72300211dae0e884b3099a20c443f876b02ae061443e86830d5a20bc44387b305660bda976c3b7079a0f0a179c33d05e50bde19e82f685f30cf417c448d896a1232226c4b70899113e25b844e88a312dc22843cb89720f2a1e4c4b907910e8e1af83a2874f0d7c1d343a186be0e82207c361081d132e25984ca899312cc26452bf83ba4afa042c4bd01094a9611792a486b307a41ac529d868a4a7292bc1db24ad49062f79240a3ab0d6c8ea52eb83c61362910c33d244148361ae920ca44f12f491351bd869246f2136c34904d909ce1a4827287c313041f04497897a125a1dbc367076d0f6e26083da87b313041ec43df89820f7a16ac34705a90b661a382d885b70d1c16d430f868a0c3a183c345060d108e1b48422872f0d941cb4465897e1192231c4bf08c5118625f846085a70d1c16942d7868e0b5a8c7c0c1231d0e661b28398872b0d941ca439186ca)) (q (ReplayFast.packedGroup 6 0xd0c6a18338a91314248ec4d439a2e34d60d881b90321346e1a28347056a0abc6a18d1b1a4f17941534d179a7e34d46938d43068e0d149e58d1b0dce1b7c1a18d171a461aec15886a516b22964a3fc315169d345e6938d430a1e34d41a383452796346ca36834306721a6ca3f8d17192a15dc046858f10ba1d3405180d5290f316c11c8d1e9a6b34fc1a383452796346c693947f1a2e05d46a18577192a34d40469485911652069b580a6a8ff350ca3686e70de21b7c1a4834304ba34fc35d8d2305621a945ac8aef04fa347c5bb823b0b9151ce04680a69a4f34fca3f84371a4e144492987d323ca520412e8c951a2e02342bb9472a903520464a54838dce1b7c35f54819a460d1c1a293cb1a36520469a42478aee091aa40c6e7068a1b7c0d881b9068e060435481950d7e29ac53a829514b151fe69f874f0fb210dc9298d26a8fb292c524831714b151ee3208b62a8f3149c48f54778bba03e4206547595d209f45b05473868a0d0c2c780a70d3605d419c547185ce51be36f83470dda0d0c1728670a8db0d1c1a182e51a3d51ae01a94698a3a07e2a33c345068e0a9c15284f728cb005c0fc5463868e0d24a30c055043150862369420a8bf0cf43418840a8bb06bc0db818ea8b7516c5a883171685516e18d83211741516618b81310c4a0a54162887d28af1ea43e15455a8aa515c5fa83e912dd515e1f583e512d151564b88bf707ce303aa29ca4d16ca0c745a1441f89f60e5420f8464a6c71c542b185c88bdb17b49b154518c420a54161544f8d061aba9d9c02325824ecaa26c60f0c2e4a22a25d1af04e209341068504a89306bc8d55447816e4d9aa22c6d90dd217229dcc4a10d021bf40e89347064a4ee241ac1db016220d4267544383be0652a20d23d06dd50fe0b88697093550f638686130ce54f1637e93c4a87702e405d8022a8731c5c975543782ae50d634182f6a8670cc494a53a983d24ea2a18c3310d7d50be31a82daa85b1bf425084cca8571c5c26c542986660d5aa13c62502620b1aa12c1e5283b0b8ca0e5423894e061aa10c12f0c3e113aa0fc7ad0f6d4bc697886b2a83b1c6491647b18f6220eaa0dc42708c9506676481451f5130a66148c14a82f0f94546530d83a20564251930d099550560a9849ca82704b431082c6a82343ec32090fea81f27f49438bfea81b05fc0c08f0ca81704ec232533183ae4cc2a04c4a11349501e0eb814ea80b500c601846f13f1500e234846b1401500630f8646a7ff04b49fc4105821204140e353fd882211729fdc015003602029fcc70303ae11bc9984bb98d061a045dc53f7846a15aa9fac1d527e70c8443e53f1868a05940e353ef82ca0c329f6c71d23854fae0b383af09392f5e4b283e717ad4fa69978161004530a61f28bf892f325e4620898f07ce30a24bcc97907d60fa4612497993160f944bc53e78b5e03241ef53c382624f0a9f2c7b50f894e4e9c991f08adf25cc1f38bf88adb15b4279856ea7c70edc1e05283826218940d487af0589084e062821304e11db620884608ed312cc235812f2506133a067c157067a07343b48183019e03543b38761028d1da63b687690ec21d940688146a7c301141024bbb8b5e2eea9efc1bd05b54f760c293db833e051a9ecc117039606129ebc6810d5d4ede3b187ae834b4edc0c24163834a058c5e853d5806601fa099c13305a520d61e387f58fea20d29e9c32f252505860b0812103214f4614a9220a79f0a5417b53cd8f460af29bdc13126f54f2e07f82a4a79304ec23153c589964ee697886aca6f712dc19e8625052a4bce16287b10da9058e0b18bbf8666497258fc0b1015e2c7a5ccc4230881058e0b1897291b309c4105821305d5058e60a8b9911b2058a46dd2c104e1058e46d833306ae460c0ca81970db605840b1812300460a1413f8adf177e2cb246cc4a111b12ca69bd84110dc2126a56dc36906ce126246cc33306ae460c0cb81950db60484091816702c62364011828504fe2b6c5948bbf841609c25ddc0c904e12e665b18bbb06664ee49e28bbf17320a540cb908b02420a925ddd3c906663d340cb9293032a03540b38ed117764bcc2dd912704724a8a9e4c33306a54f0e31282c4a6f7104424c84610762467a0d2ca8f12e64dec60a81a517a14ed61d8816f0939284603f875f803a04921acc3a9278506969da8343182249741ac871f07ea1364233847716c6073450881a1034a02c406780d11416045c0a7875f03052846142832b17f22eac25c86832792055c19e81cd27962e2c50882f6a7970a545c553c985ba2b5a508c7b9035204b40988a10a78f480428253c5850a09fc56f93bd16594f0e36b86db278312749dfc1b723552eee341868117754ef616e922d274f1b6436d93a6a7770cac92e53b984fe4e7459653b78ede1ee29dacc1127531c7c26d537ba7524dec5408aab121e4e749d5c27f14854dee4b993a9182a4dec5b184a724ae20c491a88330ec207449d5537b96c6129c92b883103a248d4419876126f51dae253876aa7534ea454750978b76425a9d9c24b235d4ea64b993a918294ec619e87b30eca0bdc093829305ad4ea625386fd16c60fac9d453ad8e5220f29d5c9f3022e06140c4819f27554e96104826d04d61ba49d2537b84fe0a14195835326f62ad416e89c1275a2bea9d7c41109354eb608b812d0312) (ReplayFast.packedGroup 6 0x54ce7299519097612f44ce81b303760652a8cc6e50dba546435c552781aa237aa8cd5191a1a394ca8b84bb097e06cc0dd8ccf032205f44cf86132a4e268aa98c4bf097a5422a97cdf32a5312fc25e84c107220e4c27c801b076d5466a948d9f2a3254b637281c10dba1bac93b86b901fe14743098335292a54ae16d82e8aa531b9436e86bea58f4b1c3034a19943e27442fe8a1c933b2674a948a13094e2862a94c4a3094a287aa93c4692a4b11fc72155198dca1b74a8c55238ce211faa90c5f30d71547e0718402aa3b499408d4817902e1f42a8dc7490e79546619b86beaa2f12fc4fc551583ba1c2c34084a106424fcc99b86acaa270154040551184c6080aa87c22325d154360808422909f2184427550b81fe49daa60c5d701e647c43e787d90faa03b43ad94c0aa130da49205507857e0a5a70fc5511c3e01caa82c4bb097e540e31d847e996732cc9618c98aa03015c1c954ff8dfa1aca975c71125d553f634b8171061953ee2ba94f98a22354299cc3fd2671176e2ed86830531505e95b8646a813505c542499d933a50244cf54f78e2a19da33cc70f0cf153d69c88550a9e708aca4b54f18e2e4c124bec97d290d53be0278202a9db19b42b554eb8a66535a979c62125e553a642394e78f6a0bdaa72c4ed081d17662ec85dd05ed538e08f94e18eae1d2a3acc0f502fa1204a39840f100a1d1206cc5d501ea05f4445885510ba216c402875910562184206811b025e143c2ea80f502fa1a8c445811b095e18049fc86a302fa143c2ea80f510aa217442d88050eb21d344158861081a046c44784af0c02036426391bea9bf0ad40bd91d0a9bb1a2c24b54db81ae02a2a6cc0d51bc90e9604785750749323e15a8c8f02f6219c3ac91d0a9af0b2410f54d58d1a1aea9f0c52927c1534e2938552a9a31dfc39354cf85920aa2a63c63728155316101828d0f261e02a60c861053220e418e8606a96b1c14a53c34d28db21d4323524f81f2177420751dda8da211272ec14500e9387e13f82029c1715dc2c748758f9621d26fac1c303da1b9c36f8347069217cc35286bb15de47e41008b409be3218442d47bd853203b43de404983da024402480109b4312042074d8981e600c408e924f052d332e665885d0b1d35468f88d3ba3ce162a665c7d723a932861a283471a4d323e2ea91dc99030d141a393ca8517098c1454c738aee222a637c08f09020e9a635c527008e154403983e90705316e05384a52365314e039929b0aa1255e2e085508387530462d89570386332ca5a80271901070e62d94b512ae32d462d851f038600a40138c8f292a32820e1cc5b12ae32d46298d3b18d60dac63994c10de2070c36f81b101c61724a6385bb1aa221348f294890aea31bc6fa4c7392ae316ca5a8c72996b32d40158027195132d6632802f18a531ce66880271909255e6fa82231b12530462d8d3b0de2070c36f81b1296a038c2e48c731ba637c46408e5d1996011c06a89570b7e387c1dc8e0b195f023c0518c9b8e8e1cec0394c738de21b7ca608c5b0b92070c0d894b501c608b46d08caf0aee15d463985bb18dd31ce64d949b196931be62d94b512ae035406d8c6518e60ee46374957845a529c4ab8d6a9bcb023c0514caf995e52226a8c5270a12525a657cc5b296a088c69d885d10ae1d343948caf298a14242dd94c918b634ec6358d5101aa526c051808f1bc932be2848caf0b7653262938550a98b21743a68c5b011a028c11694b501aa3182a5bc85d0e9a5282a4fc6a9152137d662d8349068e4b3a6c4cc5b296a0daca608c5b296e3624640949f23e21f4439494c70aa216ec6424d8998b60d1c1a494c529920daca6094b710f21f4439494cf18b634ec1a383491bea1544290821b045a36226facc5b1a7616ec6fa54cfa9920daca6094b710f21f4439487d90e860d241a180470a4e01cc2a894cd84fe532e1438b06a993316c1b594c1296e21e43ec87431a7637c402394c900e6035466554c998b6531e1a38349298b088c96754c384fe0a1c4da54c198b60d1c1a48231252d52fe3308564a97b02340478d4b293636faa5dc02b23e248f403954b98fc61dda4abc345068e25044ab8295129952ae01394aaa96f52dc6e985111cb952de284850d1bb152d61179462a96704bca0094b1a38a052aa57c04700e952b6a3a8b50a957035403954a989fe1862a38c347068651c2a53c345068e0d24a52c2a7054a13eca51c01d0441528604680a2a93f34ec1a383490a42149c110805518d552763eb8878a9370d141a494998b0e026c12d54978b7615429d6d3ad0aa552561169242a6b34d643d7549381e60acc66d92c722ed52462378c2c99b7142c1598cdaa91f0e14206948d8e621f82a45c46b187925f6236846f12f9521e4bf88f708d6262aa36c4b9016e06a26a1c7dd0e4d336e2eb8cda9a7f19045004d3b868e0d24691c53d00c2088268dc52706fd15f62dc858a812b02542be83a69a2f023c0534cdb8c82181264ac01504b50ab608585ef0559316ea368c5b192a009ca434c5b9a2e336c69d8d231a36316a69dcd171a86316c19b948a9a3f2d5c13d8aec98b7347c64a8d3f28da1bc40e186df036208e411d8c5b01c634ec2e480d50b762502a45cc951a7e336ca3686f103861b7c0d88d1f047208ec62d80e31a76172406a85bb121a045c47a4d43868a))) (q (q (ReplayFast.packedGroup 6 0x1bac3378e21097a38ac2408c0a9c87101c06c83c11c2a10b402584331c86142c3208e2b0baa012c7308deb0a52394a730c5271ca7003c2ba8e489c8712ec25e8e4f1c72120460384bf097a11a45fe4e319b4e19046cd4e15809638547298e430c8238c2729c6dd0dd610cc3374e439c4238c62198e049c4312ec25f8c112806300a6f3c4bf098214a42938d2d2586379a3f3c7e723e1383e3ae814e801f12041af8c6f0fda1cd43988777001e103a6fec4bf098214a42938df99a524b0c6de45db86be316c07c85da942f12ec25f84bd185e30f42358a169bd712fc2608d33258637aa6f9c50d09ce14a42938d65005e12fc26091f10faa218430086a31baf35049618df89acb12fc2608d47258637f22a6c4bf097a5432203c0d9009612fc25e8e091cb6023c2858d0d1aca101c6e891f10fa21ca42a68e2f0852040471f84230c82247c27b82232431153670480d9011e012c72d8d65080e374428591f10fa21ca43ec874f1bae18ec704808f097613041de854d0b66100c06680a28a9b34342a64dd781b23824047804b1cb635942038405087235f625d84bf08fd101e0258e5b0a161b74375842d086638bc3378e3f0c8234341af84bb097e12f42608d7d088e37bc961953f1a7231fc0f680450452154c42488510e461d04203948b00e935f625f8c029acb34340008005005e009c6e88c7f085a10cca9f8e2f1c7e37bc2ea8447291d343625f84c10a52149c667cd39258637ba06ccc511a1233dc06c8d1098b7120492740d9811e012c284857518b633fc2158cef005e47c43e787d90fa61f6c3a791e501b1316e2ba804b18de1f6c42a85752911314621b83c090471794072c0ff055503661d3808f18b5012e6be80e51bae333c017836f0096394c68680e51bae333c01787d90e9e208c0538d65011e0362025cc5101ca375c667802f0096545c21784351c62394c721836f0f9e1f643ea88050e9e20a405384ab001a11ac2054d7d98a203946eb8ccf005e012c0ba8df31a1a10bc93b8e3101fe35f41b792f7249d37ce667817d1ca531466288e529b3f08e49874c5181ca375c667802f18a20dbc3ec874f011e012c2408e31085e34340be80a699071f643a780a698a3383c7298ccf2a76359404680e51bae00bc1b787d90e9e39842888577014e12948f44823999e03946eb802f02fa51ca40fd473101f4e54929472f97fe0f9460046058faa0dba072c04b085638c42188e432a2e10dc6868145190654fc6f984471ca612fc0d981bb199e06440be8a8681b354ec707407d8baa4b1c8e8404b8096375c73295170dba12ec37580e501b2390c33792871cca012c6eb8ccf01ca036472186dd292201f470786e5097612fc1dc8e531c42398435c84c50d4630d203ece53011e54fc6f9835d006e0d8c25f84bd090238c4920842d1afa34340f882b301e600b40be811f1b3e1d443aa87230e9200fc02780a11a7a0334119807c81b3333c0d981bb097a10942198e531c6234340c8817d01b2383c0bcc481151103662198d0d084a38c47298065005a54ec6b28e610aee0362072c04b1bae05e4707860502f2383c0258dd70dba1bac721866f0772320c6679517038a12ec25f81b31c42039406b897c8c0b320c7298ccf038a06cc0dd84331a1a06440be83b91c42039406b890482f3333c641804b1bae06cc0dd84bd1ca605e421284331c6234340c8848102fa2a222edc7310e5d05e6a8b8e43292205142408d0d085a38c2025c04b005e333a025ce650a2647c43ea88610bb6175402586010c0a3992025ce650bb605e402547bba56e192a0bcc4bb097e545c31d85d50a2647c43e7880501ea10342369524809739942ed85d50a2647c43ea886100961814303404b903e39942ed840502f2144c8f887d510521f3c1b5835b2a2e314437286dd097612fc25885fd1ca612042428e0f2a76359441184af039610e423387bb03de04bc30f840702961d74407876508a202440258722904718eca8b84bb097e11bca92481f9cca176c2ea851323e21f5443086010c0b54d472945db82f2399428991f10faa21843e780ed0fb2545c62884bf096212f47188369248235f42eb85db1a1a10a47218e530c0a54d430046059cca545c37286dd097612fc236846f0c0a17f43ddc6b91869181625d84bf16d5176e2eb875b0a260d6c159883901e6181c30281cb02b2176c14c8297094a123418e812d103e208c3d687bb0ee6504c024933c82f3399428991f10faa21843ec875b0f9e03b41ad951718a212fc25e95451c620da49208d7d03e2175c729949108523434159883901e618140e58179052e55242538606aa9312ec25f84b1097a13046168c2302625084059954790221d9aa48d5170dba12ec25f86eb097a390c3379491291630baa48c4bb097e12f42369490aa8b394c732851323e21f5443084050baa3984289836b097612fc35186012a0610e2aa1c057249555062ba8481074154fe25f84c12a0154f627f8422aa7712f426095398136161c1db55338bca0aaaa97c5c7281154666148c108f9b00fc1c940b58faa1f32059c0b3016a1c8aa8bce53097612f4a8c899d036606ec0c895332a2e10d421784371c8638c41e084472a5d54de99b86aaaa67394c73295332a6b1a8c7305533aa66394c25d84bd2a32267437781c50dba1724511825d066646bc4fa827d1385) (ReplayFast.packedGroup 6 0x150421d8c89821e091a62ecd732586347261cc5290a4e2112593c4bf098234c49618de8942f15041234979897e130463692c318b9247e2f985270a521b7437585410cde51ec6f548dd897e13041c84845897e13046c592c31a41204e25f84c119651a861c88d2a8c3b08cc95045c78efa1ce21cec2c9054d091e00086e50dba091c1ce86bf066e54b4652439d848e00041ce8ca500961bbc0e286dd097612f46648cd50d461aa466c8ca70a3a0974a4a91af193a172464c82630b762c9c2508b2a873b000402586ef0dba17242e3839d1991171e25e85c7187d0e761ce85c78b7633521cec6dd097612fc0d981bb188630e41ce942917da0774385819514460c44097846b0a87052c277d30106990e764098aac86eb211455642478002324a026c181014d00061ba82471a0a0134a9d8ce10002012c684857719be14242778d15084e10c467f839d19dd13be2bb81ef191a1a8c677842519fe0d842a1424786ea012c36e84bb036606ec3758467048e345433786411a12064450b424786ea1474000804d2a7633840258cdf0a120e6c25f84bd1a1213bc67f85e3084610ac00b8cef005e091c67b939289df00041ba8d0908ce013402586ef0dba12ec202843b0772171c67d85b9098a303a1bac00106ea0132226d391123d0dd6226804b2a7618741ba8d4f005e358c28484bf098247c43ea87d110c21ca427785791ad24ba4111939328f214a42becd53258634622bcc6a30c0113be6a7802f0a12139c2e993930a9a088c6ad92e90baa25e21bac61d089a012c284953b03de0dd427784e70ba615342be897925d2088c2bc8dcb19c646b22bcc4e70a1200bc9c9437586ea1874226804b0a121b9436e86eb0af21ae433788dd0d4237cc68648dd8aee07bc2848dfd1ba2378c35188dd23f115e62bb81ef0a124ba41118c890a9a15e42bb8509005e476c8f84c89844615dc0f785092a761bcc37781c503821bac25e84c109f613fc2f185e5076e006c92585791a2214a42938c889a230d6c2bb81ef0a1220f4394891e8af3372c6fe836127590dd60f7844d00961424a9d84290afa34441ba8dcb06c2338c42a857886eb012c22684290afa344428486a10ba610d471c85dd06ea360417780e49a23012c2948527086a3592644cd2b235e483a350c35b0aee07bc350457d8aee07bc284857d06b632346868e2f0baa1a8696983708afb15dc0f785091b9637f42be8dd08c3b1134a828c888afb0d8435185438baa47e2123c577011a00bc28484bb096212f426091e90a8647c4350869f0c3a1f3c3ec87d310961d3c8f28247048a51cca50857d0b160cf425284a7015e16d4611933326cd3226a9d804b191219046af8dcd1c7e32361ad8c7323ce0dc2644c04b0a1254ec4bc851d25d232246a78d4906da525411c87d11a32317c394852929e5322628e804b0c7614240f785771912153430c869b0b1e215442e87d706da372c6fe836119c532260e2953b0dde46bc37981c10dd612f426084fb0ba613fc2f283b70036483c9258c89005e150a644c5091b7a37f4694835d04c6485a2a1c57703de14241ad91f10f9e1f4c3bd91e50a86162a4bcc5091bc635a401791f10aee476a226d53b00961bbc0e286dd03661bac28f8437086619bc2268d691c9e25e47189495248646bc2e48d47047216ec1318c8d01c6035449549799cb60ee402586ef0dba12ec2e38e290b721314620444d8dd610dc36e84330cde1b9435c953b009612ec2268d631abe1a8c3208c45077213146ac444d886e10cc28f842d009625e4320844d1c5525e637584370dba10cc33786e50d72012c37785c90772071425d81b3098203a44bc8e1d0d4616ec623444d8baa0d842bb81ef0a1219047188e3f292a1a8c699852923f100060258d11000214342858ddd086e39a2000c04b19e60134a9d8d67089a000401780271bba32241dc8e2524d2088c1178d4101b617044abc26329891136025804d0dde1b7422691f11bba0ee42e383b91c4a54ec934822312ae21443a68d6709761304a5080cd28a911363e88729089a0ee471289571a77088c934495799e6255a226cd111bba54ec6b3808d089a34ec734444da5d2368c11c844d191134ee3e78d3b1c6a0d84a9d8d6703de33cc25e84c10baa1dec2b883b7003e1f643a78039240a51ca69dc03919e610b4214854d1bba10bc72484f70a1a00bc8f88e690fa21904394855319ef088c0fc4cf3897e130429485271bad338e2bb884b0ef6091c2ee85d505de35c44118de298930aec3d187b6908b30fc409c4a3188515e66ee8d4f0aee4762243c0ff02491136286840781aa4e621cec3610b7634ec1b840d98a5201141148202809b012c0d981bb01b2101c6848cf7032238842218d151a1233bc285802f23e21f3c3ed808f036606ec0c88467009a38541d3404d99be142c01791f10faa21843ec874f0f9e1c94047835f189212fc25884bd0902121c67f83692482338c0f885d71ca618f431f877b0af20e74422881319e61134227804d070533ce25d84bf0982306c2518a9299bf12fc26085290a4e337c9618cf29ca7175c30084a5014d388668a804b0dba12ec3758e211a0a19bc3208a17942e390e54784a318213886285842519fe17547218cf30a4e3882721c4bf09820e442908e21801e38562ba8d10880f036420383c11c2a390c219842d0dba)) (q (ReplayFast.packedGroup 6 0x12f42f18423002e0dcc2918d9a86e712f42f184bf0846005c0a2852318c502ce04880430a82154c286803123e21f643a1875b0f9e056c36e84bb097e1bac25e84c113f227ec4fb89fd11460df430e8373016603bc07a80f31c5635dca0185e5299e19da059c37d06ba046c059872303a205641cf844918f608aca574449896211242238c4f0eea122a1b9c4bb13fa13044fb84bd13f612fc4fc803123e21f643a1875b0be6178c2118e3f18fe03bca01807106e6046c30983e72772280a30ec10f097e12f4251843b0236178c07784228aa7024425d84bf097a373450b84eb18d205144fc89fb13fa500c3098a0309423742292c233010113ae089815a890b179430c409188621504275848502b6361c123811318d21bbc0e286dd036619941168cad0a4a024412e80e30b9246bc4894525995a043c0d981bb1b5a063c0bd8a2a89d712140ad8d3b022608ac634448589d61212048c0910de61bbc0e281c10dd6148c009825d066a46bc93384fb241d02462f282c905520a9c00e8090890b1214021850d02b615042a98ca5048e044c116803118ae47c43e787d90fa21c943a187290a49154e020850d0a82000401691f10fa21ca4a8285528a4b01042a985510e02043c23385f3097606cc0dd8047295e31ac1c28143280221cc41b8191099e28b408b8abe8a47147411681f8890b056c115811318c5056e2a082471a721494698815b0a8234a4242850d23e21f3c3ed88050fb21d3c29145558d3618ec30c45238a4632640be857d0aaa34b22bec48129ca31ba2aad53b28e634620adc5251a62056c69980410862351c69c850b0baa155464c83b91a5a35042ba800e8aab34e408781b3037615046978c99032205f42a2c6ef0dba12ec260952f151514960ad8d330a821094694850d090a109469484bf097a0da49208d1d0976109c6a382b30bae14920adc54102b6091a291c4bf097a03d40798d312a123472274c11716bd122611c8080890b00c4123415b88ce043c36e84bb097e06cc0dd86eb097a150469c8c99032205f45438a8b151211a42508e431522184c337409185921bcc0e2848880d30924a194043808614242914043808625e42a08247005212fc260848506c602446b2815b00d237ac2128b27108a312c9618d392a5201f469684e9102609743ac8d1880fb0ad403e4069812235942a08247008625e436e86eb08ce05140344091890a0244934822d1089024602189790a82091c24284311bd605140148d3901221d4c39d92691a56010c4bc8541048e051401484bf0982088c3e680748a4b540c9664485890a0d6c0218979110e1f4439480410a490246048811b02fa204a292d4f30a4712fc2608dd689d719946be4485897e13046fc409181ea03cc2428b270bde0242274c4bf09823272021d53f0085122617d826e890b12fc25e80ef01ea108c593415b897e12f42ea85d7164e490404840439a56010c279813f845e4c3a021c043012231b44224043aa8634ac02a81c10dd60a4c02182d7045e087a021d543157901062a085210a52149c02089792a86091c2948527008225e430e85211a5608bc987811309ee359415a82b3108a010c0484113845e51aa020c22b0a4214a42938cb30a52149c42280410a82091c1168145135501de00e82a880d319bc69f40438dde07146958daf05920aa4153801d05f646bc11040418a82091c293852900ee359446e8dfd0056187448f852509be139c27284b1056647c43e787d90fa620143ad874323ca0244a988b27008203d4206811b081e056402185450b1633ca020c5290a4e01dc6b2861d05660244a988b2711ba37f401584df23e21f3c40284e70226103c0a185270a5223746fe80771aca18740898041123e04fc258852509ce00ac26f91f10f9e201415980912a622c9c2068451102a1dcc40887d10e52148c27484eb02b61224391884300d218fc67985b70aa9024625f84c118b9010601584df23e21f3c293852909d213ac02087230112204a03bc5270a5237ac46e8dfd0056247c29284df09ce13a427584bf0962130421a8cdf084e47c46868b270f9e03d4402840d081e12042428de72a7601dc0a1813f08a220543b980410e4602442be40778a52149c6f58427164e34342738c39086a337c07a88dd1bfa00ac26f91f10f9e20142078485081a1f643a1875b0cca247c29284bb0962046c25180430a8e2872021c07700ea073402180412a8e114246ec5270a52211429088dd0a4e14a4625461d8a52149c61c861d1bfa148446e8c4b8d4234aa03ec17f0d4e01f2350c22d24d1187661c85270a5218746f586a11aca199429385290c3a35f46f54abd9a562ade11c80352a251a8650b80310a4e14a461c85250a46137c2738521097e1304966863f0a8e1a8401891f10faa218430392cd123e12fc25884c1258608b455e88430f5a312c6b982c305922ada625c03123e21f3c07680f3052e504c1b94abd845a12f43408abc923f12fc2608c4d2586312a30ec5270a5218746b28467123d31b6a9f8d2b04660154a6b461d9872149c29484df09ce148425f84bd19262c9c1b49241085e10ac2f18cdf1bfa108c01880ef003a47c41b9924b0f9e05146958c6d1ae603b430e4c939926146c61c85270a52148401e81f9045a32ce46e8d2a994f1cec3a9461daa0e187264ecdaf25863492649c40508ce) (q (ReplayFast.packedGroup 6 0x4b438093ff280e1704a11c76310e60292a0bc1ab0935502e294854ea8070a4c94e5203a406053a9f0c4a7064637f29eec12d26614f260968c9ca75b0a4c64e530b8e164c2c41053938e064d62228c61f08a14d660eb9358a7231bec7ed5377863e38d29acd41308de4d629b3c3f901cd37ce6f994c8a68f46c409e534388de2f42779cef30b763bd2277c1d5022e0c7c277814ca38b47140a7533d8d521a9487c469d8d3a2102999c41108fd4ca62958386a63711bc381814f238a191a981c0dd12e14c0609d82d8a5c317f489852dd8a5653ba8d1c10723454b4e0e7832310f9207640e87c4a59b079c1ff80e8a58f449476a81451f714b0e08b8146a57f19b42b6419b8bfa0dc495b864482a319344398763029b05440cd814ca54331341e05287839a129c1b8927b106620c406a8761246a4f72399c19f030905560aa8732a50711dc3a9527b894e0dc491b8188a4c317f408b8fbaa4971bf43b55241872a031413552259882485e5108c3788d630da90acb6912820f9c5b952058a56013c3f18202a31705a48c84ffd8e0a4812763d18b21be16ec86e4e959ffa3b1c1138e949ffb08ac1128ffca40b07549945201a4520b6a8fcc05308c947d655d91e99356045c51551db962a2c644db8ae923b3426c57951d1982a27fc607846f182e2f3c6078a8d094e37f28e4c171061d46ee030821ca35b27fc815cc1508de303a77bc7a10f55351e5ab8e3516e51e9e097812d17251cde5b9846f13a51cae77b916f226e351c81541638bfa505c267411982c6311a078c5fd0df202c425c81d30c8e21cc43587630fee06a4a2f88410296053c1e380f101261a0408b811900ce1cdc395445980be11641cb46d58f4e1b528d1c2fd0555466e4a6909b83ae11bc310812d0e06133c4198fc98ec21eb44378fc89fb71a0c9bd4fc9993a052c15986469ec33d842e085bf1fb53d867e585bb1f913c0637c85fd0c8d39a614982b89ccb188409692609cc3015402982da9ca71c0c0eb846f099d393e3fb88729c93468c10147e38f061f8c9064e4385b60b9271cc46d263538d60ee8df89c630f4403083949c5749eca504e1583aa38523c2ccd90f0a0d6a3c9c7930fa538a68b78fd10566426a712d2e3099d38867be8f1105663cba70fc14b1c33067c0c14e1588de37e23c0c7811c0b06f40714dfda57e48944104df98e164d6c4104df3a53601ca6f5c1e5245937a676480d51e8d379e2fe90fe9bc703549ff4ddd87f203aa6ebc0452975373611592708f771eec267478189ea13cc3788d7301c6237405e85b08153000c3a48780814b188432540038152000c0524dcb80ae4a626ded23d10f136be95b84ce9b5b40cc1128f009b4302f41354d818bfa42d26bbc2690b6135ce0d581b701c5171e2e380729ae3077c0c74d69825e4cc26b3c057072935960178d5fa9ea47c26adc3d11871351e2948d469ab300bca7d4d538a5215426a7c1df01c505e6079817880ef0b2403b94d69a8f00ac66f80450f9e1f643e8877d0e861ca470f45db83e2176a6a0c47d285534fe23694b29a7b4a24a254d33896e4a0a698c1d725c11da60eb876891b3031446c4d2f8afe4852696c503240115e62878578991f143c6474d2b804e536a694c50929e520d61f388349a4b0744a11476b86361daa690c2b32391221e0e888868963128c258409188d2024268ec50d25b919e61a286789a3300b4a6f4d15805e47c2688c5112365343628491f49a0b0cbc9a14cff8e0646ea65fc237197d33ee38e922c957b04dc55e48a38c6e228a67bc22927c133ce18e943686e307449a3435b86b60dc243fc1e510fd1e5e0f7879690c70d0c43148218e1620823bac3f50ee933be23e943899c712f48cd415b82b634f2670c1ab036e03a266fc50d10f1336604685770489335628991f0998b18dc9e44cbf8a2a198495d4cb38a5a14bc37a4cad83c250a264ec6210589326628c824099270924a7e4c7b899a1fd41e44c77882231b60b3849a98d7078c26b4c69806e01fa62ec6e90dc617c495c4c5780be0e4a627c1b5035a064220fc01d026a107a626c57f076d312e11f8082987314d41ca4b278de21ba425f813908c62afe02d81c6957b083c16c4a2d945a037406d8e76945b3b8c06a8f60942f077c05d81c693f714a41014979847a4c0a48fd2e924861464a3849138bda0aaa46ec4c1017e071a451d40b0276109c23148878946132a422c1cf03b2075446f439f88d20e7a40ac827100d204e14a82ba8f9b0cd492d45a78b4e14123bac3a909b70d6426d81ab035e127437191aa8ea707a438f84d88c7f1b6c37186b88c3b1c34337455387f2151605f852583ca03a2275c4010b9912c60ac8448891707440c2444983a2061a1cfc703280105e62eb8296816712ec25e8c071512129c60640918e06075c9bb9420800306cc0dd8541012202cc215839f198a38ac000810f032215040008e3f02fa12f422483b902f23812224c5410a8a38621cfc0b308560e7c7178043088e1504123839f02b6044c25f8c7f028a27e21cfc04301660e7c22384bf036606ec2248a87086e0642224c447097612fc25e8bfd09462ffa1cfc0b30856056c0d981bb0a8232fc000817d021e06441cf8055006e14946c9439f98ee05144cc437d81ea3682059c5410166091a1b9c5e3084502ce2758091021e056c059843b097e) (ReplayFast.packedGroup 6 0xa4c39995cb14f25784ae387052b1a1f1c3d182b9056e045c50c47339c6a1ccc4f54be39506128c5f152a188fe1ba48cf8465084a104495044598802039c0fa955d07c635cc23f84670dc6164c374837b0a6a30e422c806100b6114c2d8923100360904071849f0b025714ac281c904be0a4c18884c9133a2f7cae58a792bc2571c38281172b1a0adc3d087c497bf38d4399d5e32bf5132626495cb14f25784ae387050e66286c5a9c27d137929e65aa8be914fa27bcad68bde899338d44f584c9105e20c43f9923516a64b8c53c5405a80a503a5c2c12f025a2e12696cabd1a594f1e55e93c6aa874ef4aa156058dfe1ccab01c313063e0c8453a558f9552295454a8a3f27e6563c90e5601822e0692adcca012b72280aaffc9ef039629f2afec9fd18222d7c5458bff0e0a552e097954aabf72d8c540957d17dd5616ac282e8ab631794ad855af8dd230e41c8806108c209040fa95af05d129e651b921d14f12d4e5a9921d15cd57e623f86e92b2e07d495c55f78dc61b6c35f4bdd964609f45ee55f5ab922f325edcbdb16415726ae48c0eabe71c143848c14abe32a3413e8a38a26f11a4588472ba26e45bc286872a83130c7cac69383031157be12f830b04b5576607f95d8abdb2c6413e8c14abd709f458c55e9948609f455555e1abc22a92af3c6f10dc61bbc36d8cb32aba579627a85b0abc7577c5a855e184fa28faaefca7717a655cc5e655d9abb250eaaeec31f1521576e28894ba9b030c846c04183839e0c7cac693830305576628182a8abaf5744280ca3106462bba27ec4fd0a015746ae895d584fa574e18f83211489574618f8321155956f637886e30dde1b6cade55cf861e0ce2ae6cc411c6a2faaae5cc4117ce09f459655c984fa2c52ae3cb7304fa2baa5edcc3304fa2f6aae2c6e30c7e109c218849b1a5e0f02ae1c5e524cd5706009801501950bf608382fd0549016e02d8394889f101422755bf852a4f0aaded29f0441485e90b8469180156ee2968537048156e64cc9573139556de2379572ab6b10ec22185e30c3156cea0d847eab634e3c21f55afa71e0b6aad6c1172b0551b60d6946cab57045c2fe82bca32b4654a2755a98a821922ad3c50d2975569608b81cb0df217f4a6d541fa83e0bcaad1d22905ad56862d185930df24bcaac1c681094a0564ac155618bfa1c0cab05437920223fc3418621286d567e251815923995676096862103ae17f484d80dd263550de7e48842a723129ca1b8d24980730645d58b8b2722300a36acc170bfa2fdc5d48c17171212e419e868310261be436a52f3974e304c5c38bf5067a4bcaacdc417287d52c60e594b0ab330f944fb5597882611929d6c12d275956562f982bcab2729a484d8a56ab231b8c36d86ba9f9304b43108fc8ab1f1fdc3e4558d839e0c7c1a6558b83b60f9c2675589825a204c14a947b0f3d561e27d84ff0b611cce08b831f03961ccc1a65585845a0b6a399c7c70f921d843b78732ab0706143b8c7712521536e096862129b54ade31092b6ab030b5c16a8137043955fe307863eaafb1bf408b84a72ac952c608b94b0aaf7039c0748ce102c20644019943aa8db06f407444018802039a95bd3f50bfa51b2326c1d729224adc32655798632033a326c46f0e061932abbc41308c155d60d58356aae71be40e895628a0314042d85571862e38d2ab7c395298d55b60ef80bf07f203a29dbc117052a052c9db8c9caad7105cab4c3a9092d508e23781d7025a1c0484d81170b82508c0a5479b88de075c2598621025a0cfc3809563094e132c419882f0ec21eb4a2f884102963274a09867d022200a414c804500e61d043cd5567a56e1922ab1c3252ac555960e584cb106620c43b092350e671ccc0a55563894e17f4ab0d52f09954b8e0eb8117030a067c97141a599e60c740ab81a4aabf30e4a63555d8a5a1592aadc2dd1bd5169e2d585a6aa9311dcaa4554f8276553ca6355599f5216ec7d355579fa616ec7e8555583d25072aa9c41718d95546a26863eaa970754aa5413190de04c42f99400aa9f17bc16d554d88f25522aa5c117063e150aaa4c4132a8f118422e813907294ef61b4836508b94e3e1b485ef0a0921a616e93bd041221a2326d35927fe4e3c05241318c4a04c437186e910221eb432655458d0a05742465543a33e118a326c44f2786101414985f08c9319343638648aa6b104c22e46d58c421b52a97c833106221bc43286470d964a42224c44909912abe20085ca94d72abc535909b14b154b624f81b508c954a684d8b8caa4b2cbc59a8aef21362bf2a8bc68102b21ab4a86c7710309541e0968af6aa0b1a0c17a550390de2194a1554ff8736127aa15c5fd285553f63d682c4a9df53bc23f54f58dfa4cc2a79c42508c953be20894c6a9cb157ca4554df8c2e18faa6dd4b10c8d5316310945ea967045c48254af95ee0a54580527b822e49eaa48c46f291f1c0c267548b87fa172aa3dc7a928f54bce25c8683052a04b4979547b8f660b0413182f4a5c74b8c264547982760b6a0a4c117064a0dc4253883310621d8491a8149033e122a93dc32524f54e269c494fea5e31c0c2fe84a706e20c94978547183ae133c4189235022e3894698819f01aa060a95ed2bd0999512e16f8670a86f48dc2654ae18e062b82224d237089150ce04794d0a8571aac3658646a853))))) (q (q (q (ReplayFast.packedGroup 6 0x572c5b18c371852075c38387a7099e4cc441d8127025a1f2c5a98bdf17052d4e13e93f51669266eab683fa8f4f0cdcafb43fba04a266c1fd95e509fa561c00786e3182a38a43d38b5313e24b8c60187c70f464cb411c89f10c32288c2fe82b91b020a4c19c825d23160c3a3d3d0251c521e9c5e74e29862257dc71447a7801e266c03c83fb187240947fe8c1500ca1ba48ed8bdf0f4e11dc23151dba5c6300c3e38b610ec24b0ca3a51d18682072c0ab86f923b5462e0b6918aa04b003c4cd83ff20c93ff60de92cc87f7079c05f83fb01d12f7685985bb216129f6384834c9337003c032922513363ff48e891ad13fe2f3c59386e30db629f470a83e317ba537c35c860f0b4e50242778b6094fb29f481251d193363ff437186db06221afa7fece2923a12f7e11c822f05b1266ea07800f244a45bc5ef95f70622266c8324a7d89de5782119c2d704660b6a4cdc07b00ca1ba41f180df01c2266c98d8979047208bc16c95591ffa29f25efc00f17be41964bc82391d8d2f7e007922522de01ec03286e907c6037c070899b12f208e411786d52ab211fc9808a7d17be3ff67fe8e1504fa541a53ecb5120ca045c84d8a7ca637049c918d3f92be9489600780652b96565cad98b63244a2fac815870b09dd48965b1800f2b2e572c0328c370e0e13bc5e851dd83960d040ab91db8d06188425c91dca2df57d4237940e986f565cae595eb268530ce0eb931a98071c141a64bdd86ca300a5edc12d0581283e9128bdb141e286a5edc46f08da30ca4ddc9bb17ba2f6c3998a0f88d2283a5eec9bb2b9630dcacb49bb97ba2f6c399846913da09f44dd4bdb88de11b45ed4bddab96565c2358bdca2c744648a5c5bb222d419659b811714b94096ae38b549c6338c42e085bb1dd138c677385bf1dfd38a6b0995d12c21300e1b384fd017e0f6a5efc27d2bad2c9e381870517c929e605d8062932f055c9c84781805653ea395d50b065e039236ad0f10b7643ba2ffc02700523c32264c047008a403a22cc41508c1003e00780e6828707740e881d7132d003e1ff8e051ae610043958ef307c6050c22c86f10dc61b6c2c986e90992495465681e52ab60cac18880e30f02237405d80b92b0e30e4ade960b054e18641dc8463093a50148ed95b9204a17dc53c86d50bfe300c2dd842d001d29e65b28b5f09422d722ffce290b761b522fbd02904c641a2007d14b22de45047b9902722c615d42fb85ff0a56003a264c3f91c0a35cc200872b1de60d8c0a184590de21b8c37783b9093a13240ef8d4f142e02e49f444c9ab0e579430c86e30dd2132423190652b7616c42c0825f06722f7c18744c987c61ba429a83951c620e44ad784c92bd22c9c2c082930392097ca56947506224744a078117056e1e9441b8a792b960dc460c4a7988de572453c5065ab0a2f7ea85950908791326ac395e50c320f8c2c9837b0a6a0e541c895af002600745938581024a072412f8311099226745ef95cb14f2563cae381172aae3f542fe8c428e57100439583f92bcd409683282632049266e37886ef0ba11cae20086f10dde1b6c3748d731c0a1cac0ef8cad0322065450b88dd065e561c07295852b891cae1fc8e051ae61b6c22c960d07c6050c20082230dc61ba4ac384fd2bca18641e092310a6a14dc0f98463280a1cacafd899b03ca038c05c943b189a106424d499ba80a266ca5694752c0a129c71a8bd2ac27295c5ab832316ed58465f6832514fd56e6adc89fc933752b4a3a960513351b5636a8c14ac17160412d5605a8ea57441928bd2abf7304460985fd16bd2d2608b815902ae2d224cdd405133657ecadc81170eb1050e0a180e6abfb578453e414387f2050aae6ccc52809483e28a955c9de7145caae499ba80a57f45e647598e0e55920a1c3e30f9a116420086e30db61ba435f86b906220cc419b85f32c1a582c702842b086e0ee423094052c1e1d64a0295e70de21b8c37786db0dd2050c94f822d241e43b47d18f4121de43c4149817d0b76266c53f4143a80a579c37495e90526266cae696051de6555c0a1940eac0b2f940eb89f0ab9b5014ae6955728ea5814a56499ba80a38d44cd95caab9b50146a395cd0572266c3d28be513e220dca48475989fa1bc437186ef0db6007405d80632a66083c94f82e90b6243b47d18f41219a3b0c871907f0b0200a42ee87592085583e29a8390ac1b079c26c560b8dd20f0491895bb1c0a5614a859609a45210ea702c1ad1c09565eacb8a20abcb13ccaf256079c6a5722107c01b0026083c8ce806288b311640735605822e503aafdcc17179e58144ff55e9aa56090222cc3ff08b1578e1579086977342d47cc82b320ed1b5636a8c17022e1be45dc8a9f14d24dec53955c58de21ba4add920f048156ceaf48a80ab2f27cc13e89c096a72d4c4e45475abe229daa07c9eb04fa26da4cdc705133607541a687c70f460ae4a3a499b96a61c1415c87a30f421f1c436958d2802266a971c1cf03aa268413e899496a7274c13e89ae8d771b8c36d860f0d751cce50d8b5313dd116623f840103e607d439984fd25c6038c6a781e508b14b8e05d80b918724a82399c0e70dd202fc1e880e3035a1194acb83690b4d1166073840103e60f8c23f84670dc61ba427e8459254202e407181c9035a56cc232863f276a10941e09231013656ec12f95850622) (ReplayFast.packedGroup 6 0x4ffc9e480af0c8e389406a82930eca17cc18581772446112245bc79b0c96003c45b8d1f213656741f595f716651e6ea96864b801e25bca43800f0446192c492879b2b0a192c371846f15e256bc9564af18c961b8c2c983e52b5e2c82492c00f290e192c11189251257003c4764925924a1b6c1ab81c9292220cc43786e31256426c47f95af15f124ae23787030b2624c457888fc8c971c0c4718143116e5664495846f0c4204b484d8fc90f8e565c2e0864a829f09fc58a40d387ce0fac06980dd0e0611bc0a79415155a56745344b2192560d04a1b4a83aa5a25ca492d19b12811e6e3cd88e4916f22dc49249c386320c6c54148d1938609ec4fa48b584f62cbc59095072805226644c88b504f62342afdc75b10a52d565aa827b15d550862369421280210142f98c5c87f71c141fd55e9816202bc58e55e797d6262aaf0c3252b0555fe1928bc0aad306b41ab4189822e0622a6fd4df2afe4ae2a01c5fd0df207649f98875280148e691c8aa5172e045c09695e102961b243ae95790f522ef4a0193c8a4731c0413f8a3f2bc22bda4d9c1d50396240a4d8c995138626cc91c89b097072e0ca62c3f527512cce586827b16652e560e5811717294d6e86e864121c14d262338752915b291ca628a48915728c445688ab26922b9253dc4a114f537e60ed827b1bf24d6c9f9831316094d6e572831715dd14060ed827b0a0237e2986c1dd099d30fe0ee935b03ba37e461f8943062e24ca61fcdf927e60c4c4ad492f925e259a5b4c46f0e064c34ab18b692ad230faacfc3eb13fd50562378703022e05343b08833110e56bc0ed870308de558c08b84b316d22e7c61f812d262a55e45e2414f898612cc5768b3f242a295c1a0812d029e567c3ae8b6f0eca0ea4a0a4155ab5e2e7a068d09b08de076c38184c31466558cad7952480cf076ca48883310de1eb4417846f0e0612cc13f88ad115628c4571833f025a50a49ac93c9014a3894068806700d60364079876502aa1e0aaf0d591022e17cca6d543783ae11bc38184b315f2241c47f89110c423f24a1b88430d024c544844af983ae11bc3819563284625423cdc46f0db632b4371859311fa24c44a094290f3656bc4a14af18c424ffc323879b0be6488c4a148b795e20a1c57c489b916e226a540ca8104f6290a5f7cb3504f62fbaaebd2e32685574e575827f16e51dc63818997134227945118157094e1a0c3b88d24932f09fc1f5899513661dac4e144498e06572c237844916ee2d344cb8a56889309fc1f58a3115ca112457755cb935e09fc4e94afb84fe2bea595c467239e2caa3ddc7030c3e11a43dd55c784fa23ea578caf11701571602d8464ab7b2cc458555bb94fe2fb613f8a36961b2fb413f8b0c8893129c2245329809e4ca2492c945124a2532578c27f15e156e61f38bfaab671bf463d55af866a497a280d5d30a0156b6ad68321064623f2ad6c911063e250a469c27b03b2300c4ca8323138522de469827b116d22ce459827b119d2be613d8af8924b09f44925599ab32248a91cc6211e02055c3418295247221aa51aca33146a29147ed8a3a9a3f347c143827f15cd56664a0827d1269387e0e581171c3d2d4e5a9827f16be28fc57b95a5165d563eab98c16aab32cb413f8c40aa5b3054a66c27f1631488e37186db244524be497827d1321532e4db94b184f627aaa43c00f12e52e0e5c1812d167d3ff62fe8ffca56f521ca58827f256d52c6a4394cb162d521e0078b0a8c9709f43808903126a52c43254b0b92ba2c2c4b84b2b92fa521cac4846911e124ae49588fb124a508c4914b09a99a2cac1438b08a99b55644c454c393de09ec4de52e384f62c625f5cb2d04f62f9a5f2c9f304f62702598d4cd25c52cae5f2827b16552c2e13e8926925b530c4968beb04f62cc2496c92d1615530ea96898e93b7276c13f89b0944328844e0827f11ed238eac794c311d609f4471559792c62504ac6890c961309fc584558f93e223d413d89beab1326f450d827f11e5561647689ff04fe26daaadd55b04f6574c575555b927e0c7c4855559925209f44b0552d925a2592591c46b1645541e237846d164151ee76180d51e8151d604d83c0a81f0c6c537538184be1b8cb0593812bdd4fe617486e92c16467414f9584a72348b40d682d8a7030a8c011531b962a09ec4b74cff8b8233fa956d2ad131d4b8e58b92b784f62f3a956c90d13222534ad28940a543310462384a7155548c60c08910a44b262c4c984a7121d47764c18c3b04fe2c928edc6e30dd254b28e8d0e11f3e0ad48554267816e099a8b7ce3513d541962af85ca8893055c2244b95852a069227eca67167a2e6c27e8b9487f71be45f4400f801e0fec55785c327014096acc89fc98570c645d04b69985655cc5b44ffd822e1a0cac44e298d0651ec4354c37852a129cb0043fb801e1b6c1fd82391bd52e0e5768a5716d22cfc5bb91d116992d4e5528b73188656945cb499b94aa2bac5ba8b67167a47745a544fd839656b21fdc4fd13fe1b6c982800f09fa0fec374899b17be30543d38bcf164e40aca568c17256e2e224cdc00f09fa0194093946d07c648c460a44fd8db64c14a07899b09fa003c03c8c392bce0fec0ef807b0de21bbc5a9916f170608e483286d501be4ab49504b83801e2d4c032812728da0f8c9184b5393360fec00780650dd2)) (q (ReplayFast.packedGroup 6 0x48b4188832b035606b4ab082d7094248a424e94c7153903de2c981d7292220bc3f983c906f611bc381883310de17f4a008a6301ee0c44ab084a10a02299207bc6e30db61ba41ab81ab035a1194909830b14b60c6cab084a1093a2992052c5fd28021b6c5308a9305ba47841aa829306220ae2049c1d7292220bc3f9846f0e0612cc2c98a31149e0d04057883507920dec04986db0b261ba416e8355245a0cac0d68a4905ae517c914861f298e2942049c8a9114e075ca48883310de1eb4417846f0e0612cc52388ad0c4204b49ac93c9014a0bbc42086470eca14a42eb80f70d0219fc2fd809302be1de20a9c46f0e06075cab181d7292220bc3f987b308de1c0c36d80670b661b8c2c986e9108a02c441a83c907360dec0a982dd06aa48b4188832b035606b494388ab05ae0d04149922919e6531c24f8b4716921da20a9c0b10e06075c2598b3910661eb441786e30b260cfc310812d2792517c3b28b430526054c195830a908b20cc3d686db0b4616cc37188bd117e166c5a2832b06aa0d5c16e81ab16764eb4185479b8e6e11bc381844903ae1b6c0c480670b461b8c2c986e92b7252443cd882f15361ecc41a839b14d60b741aa922d06220cac0d581ad14ea0b5c14992292442127c551479b8e6e11bc38184490db606245b2947106220d5416e95288e6f112403385a3001e30642b78b63151e045c19292868a0310442804449801e521c4ba8905001e11bc38181d72ac624da1fdd229298d062603385a3001e1cdc0c494c3001e019c2d1873703122fac1fd8b5508922f340e995e904f6556c45a93f5147e2c743e387c9022e1d843fb9583164a104428080db01ba4f6c0c145018b260f241e3837b0736476a0c4c00f00ce168c39b81890a0223443cd89ea9087013c102479b84f6234c4ca89b90f920f9c41b83708a03003c03385a30e6e062423785010f36577c525479b801e019c2d187370312050c23785010f361c0cab18b5090270ba43268b368f3711bcaef8b588a0309ec280877187ce2c3a0c4c14316c62f945408bef022e0c940c48bd7250d062625386fd064a045c0c480db250d1cde39b8961131623cc4c6893f12162114ad68c030bfa045c9e687c68e6f050c47687371206259c4b295b712691cdead6870b069a1f1c3e4886f106e1cdc2378e1507c625d40d388fd0bfa56a42e54737921e264c2b7837088932fa413d8b2e83d304bc8e2940080cf1b6c0338cad256d019e00786e30db61ba403392b705ba0d5491692ef06220cac19a81c9035606b416b8293245207a42248a212b9656243818771132e036c4d089e50ed6288a224c4490e6e1e6c13f8a57155a29cc55285fd0d0611bc9e284a109362a823cdca31147e291423795610942126c51e4737a7562aaa224c4490e6e1e6c08b88131886560c24d91dc90271c0c237947101b60f9c5b4479b96ee2dcc5a688c3118a166c0d3473784fe1cdc08b879b165e2c042fe8c4919e51e6e380846f07d651c239bcaef2ba61e6c572444996c6556408b873717861124623473784fe1c1c1f58b030ed62cd20f4cb2b03d2288446f88e511d223e4ac485fd0d06129c9e241e9916e1cdc4218813132207a44c448b7921e23f4488890b2ac2128424d890890871cdc3808813022e210c24d88b7131a560c4c148b7aafa128c4c34843aaca26340d28954902724cc4a1893f0f3733cc91d81a68e6f2d8c4ac8993244a58020d3c6f908de49120d1c46d2a95055623b93a08233571c4814067801e164c0338311256e0cac19a81550232068cae589db067e188439b89a113ca288c14a86830df2069a39bc70104fe265c4d893492b11068e0e981a30e6e2cfc5348b9f022e1be42fe81e91a7e2e5c9418b928e6f074c380827f14662b8c57e81170bfa34fc57a81e925062bda0f4c46f2af9068e2c9833f0c4207a439b879b155a29cc37c82950d064f243d587ad0f6a210c0d182f68f37074c08b8177178a1be4ace85fd177a34fc9418bb482ef045c09681768e6f04b419f8a5715da2d345bb80af02ae2e0c37c8b730e6e129c8e641e98b261c0413f81e914622914ace8a35250628fa0f4c27f03d2192ca1181172b4a17f42338753160252bc4098ef72791192e13f8ae883d304b45778b05022e05de14a81572af24f2436794e70f550466510811915f62e7208cc1d316c60d2c0bb827f155604645e18c47022e07a414a8449a54206920bbc12d1606290c59a8295022e33ccabc87b70da653f20aac59302aa05dc47a88e711be239447488f90e020cfc31082950d06069e67987b70f6a1eb442381a7193905de2c9815502ee253447f893112a21c040e58af9022e17f44a58d3f250625220bbc59302aa05dc233846f0ea626344aa890b12523ff449f4177825a0554310817711f623f448889011e020a54714417782ee569449b4177839604b44a193b712b505565108b63131e253c48789591326072c08b82950d061bec0d2937b244a4a0c4bf40d1a32a4cea033c06724ba2cc406840d3835a1362068c00f24ba2c2a033c79b0c96003c0338b092b12053c81595d30db60d5c0d581d324722d4a033c00f2b0a192c0ed879b001e1b8c45b80672b5e034a033c46f0dc6019c84d80d104fe564cab9815480cf076ca48883310de1eb441786db06ae06ac237870309661b8c0338b3f14ae2bb419f8621025a) (q (ReplayFast.packedGroup 6 0x4fd45e84019801e23b400786db001632b44ae800f12e625bc007806708de00641f185cb0a8224dc4ba81538bfa066c9fa401983aa003c36d800b195a1b8ca4881531c2a20cc0b2832f06161eb414993c900310f1e0e9949110761f2c2378df882a71c142378c3e82970f1c005832f03ea0594371830b090a1b6c656800f04f6054c6c083210296385444c415380160cbc36d8cad2a4a22e40a943c780160cbc36d8cad078d006600c8321113a054c4a8401980160cbc36d8cad001e22440a9893080171b8c00595af00310f1e5aa83c70296054c409864d04f62b8a00cc0670016006445994de878f22bc13d88ba870b0f9c5e342bb84f628c20afcb5104f62ba2098c13b2bf2331200cc00f11da003c0058067126e006448289b32bee0c44098889329bd04c608b86e30db6300c3e387a32b2a1ae200cc0670016003c44d94de8017019c005801907fa019c098886280330064a65815e833721d4324418990ea3c020afc0191255054e03385a10b3e1ba412f814b03e607d412793c68297019c2d0859f04be07cc0fa824f27f2141200cc0670016006443183fd026308ec2e540198032003c4828a7704f628e200cc067001600641fe85cb270a029611d8021a4f23cf406a8ec0803302940e5800b00ce168c2d0859f001e1ba40a986f902be006444989350a0a17f408b8d3f2a92257a00cc6f90296062419c813106d200641b180210a0622440928619034610fc23b88968263072c43e87c70df2168c2d0859f0dd204c428281170346560caa4959b12f506260c480190042140c44881250c3249820c4c6e90b3e16842d186f9031212e40e5887d0f861f1c3d18505033656ac37c85a30b42164c37489332a92517c30f893a833716842cf8505039621f43e387a30df2168c37186e9026217f408b81a30576560caa48293270e25ea098c5a10b3e141443788110b461ba4aa4893b08da04c4a10829f1261062649c889503461414aa4897682bf002ca72806682a7003c052800b00ce168c2d0859f0dd2259c44e89430e0a068c4c081f52a9214120a5d5ad01ef259c1928934814b2f44971948681272fbc4c9400b80ce168c00786e30db606240058093143a2744479899f140e287c50c89bd2bd2073419284b9068203dc195835703560c2c05283e301b641942428f5281ef274450f899f064a1b8c36d85930dd2278c0ab868301ee276416e922d276206ac0d6887b05ae4a44914849b133903de34186f90c420a5442387b519e502961a084b913a20c9437c86e30db6164c1aa835705ba06ac0d689d90c42029450680f724260c2c4f181570d060a54a7440f78b261ba4230846508ce0dec3238e4f243902964ec89d10dc6164c052830b1fb6278a052c9d90dc6164c1499213278634cc3d781590fee284ca7f83c68127002c545806701ee0f8c832809301ba036c0c4800b014a168c60886f903a6164c5af81170bfa0c9469f814b06562ffc97982dd1e9212148f0414ba70a39ca07bc00b01ee2a2a078c46d0c3e04bc07840f780ce06240058093014a168caf48c110df2074c36d85930dd203dc0a581170bfa0c9469f815305ba0d54916832b035a0b5c149922905761e943cf87f70f660f24679837b298e2eca0a9c0670312002c04980a50b4657a460881d301ee052c0a9832b2b41054e03381890016024c05285a32bd2304437c81d301ee052c08b85fd1a7e0c9436d86e30dd20d5c0d581ad02a60c2c0af84fd275e2e420afc1d3022e0c94ac186f90bfa34fcad2817708ce2ecc3b68bb682a7164c374829324260aec3d2879f0fee1ea41e493c906f611945c8414b89721be436d85930dd22bac1a0814b05ba0d549168311065606b45a582d702ae1a0c149922905ee1ee43fb81a9079204bc1bd94c716d5052e575834109721b8c36d8593167a04b44cd832b06ae06ac185829324264f243d787f703520f1c0ac839b093e2db207bc6f903a61b6c3718b67022e17f41928d3f2b06306c61180f7171e0b741aa922d23c20cac0d59229093503de0e98117064a560c61186f90bfa34fc60d86db0dd256940bb8467175e1db41959568814b168c6228aa9184e12e40528b75022e074c37186db0dd22e6c096957917820cac1ab81ab035a0c2c1499213193a1ebc3b1814b08ce11b42308c34814b309c25c8aa90db62dd408b86e905ba2af41aa922d065606b45e082d72af248a4097955f1869024e005800f12dd002e0c480670b46024c4958a03014a002c1f389f68017168c2d989990dfa076c1118593094e0dc441987a301ee17f4192876b2772054c0588c7b06ba129c192837110622194948867f0cfa1b2c97885fd106621bc37e839f0336149c28494c910921c943bd800b0709054e37189e1140a0cac0b88e69061503de1b888330f5a129c37e81db0db61b8c2c986e9139a227c450859b016231ec4e3837b06560d541ab82dd035606b44e2830b0526484c9e18465139d029637e81db0db6019c2d1859f001e164c5b188a5163e15bc4d18a0b0ed6129c4f38c7b06560dec1aa8357045a097c0d581ad035e093c0f981f504724ae403193808127062403385a303ae112439b870308de1e6c04983e716b6558c542409388de1c0c0eb86db00ce168c37185930dd25244419882f0f4621bc3f98153012617f4ace9401014a02c441a83c907360dec07b82dd06aa) (ReplayFast.packedGroup 6 0x12e425b84b3183e306c3f3c71709a91f4601787e71595141e006809e891300d4244447587422bf42a843ed8a3e11d46ed837f097212cc28c8dd50b720fb43fd88570a0e47b46d545079baa12e42598ddb0b720fb43fd88570a0e47bc12e8d4c88eb0dfc283847515b60db43e787d1100a1ffa3e8c3e30f9e1f4439287fb16162bec7198df71c8e114c57c83bb07522b8a57dc4b909662bea57cc4b5096e2ff2571c4b9096e2fc256dc4b7096619041b6881708e12b2e25c84b51611205665e8c910852330a23ac507102a12e4259836d0fa21fec23a48158a32397a401d1f125ee1ffe25a84b70baa10223fcc4b5096e17542a888150811154625a84b30aa1148625a84b70baa148492945518d4612a2290d2f708110dfe1bf8da488eb16fc1f6437f95c6344c2908c8b06fe200c3a78cd701ae223c72c43a1897212d42ba83a087df0514239437f86fe2be4731437f95c6344c2908c8b005212e4259837f044608d46a280dd008a0fbc039874310050dfe2908c8b097212cc1bf87df0ffa03741f7437f9596378428b852119162b8c68984b9096e12cc1bf85b307da1ffc40c8475145e15ac6a28531241a37ea23ac4b7096618ec3368e4d028a11d21bfc37f0ad214c46fd45219596378401b85210ff21c9456d85511cc608fc04045518a421fe43928adb100221443fd88571596378401b8e670b721424586855104460202586ce670a1213942c54b0b897212dc68d4521897212cc1f780cd15f2312c731437f897212dc1bf8381241a14840238d450ad208dc6454b09811e0e8a582c17d09552c0e25a84b701ea102a57ec7db10492bee2dc83ec95f312e425985c107d92bd625c8af189662fd2571ce670b7e2b2c6f0842d15c650fc21984b509660f8c6038c0915df1c6c26a4ae3959637842168e371cce12e42598cd715c616fc06d83f095c71fe44028ae295cb011c1c04ae3896a12dc2058409249e03bc2e982ab1afd2b6e25c84b7007e015c1c08dfa9597335c06d802f097212cc1f787fb0fa2494c7334ac58bba0a5a55ec71306a90e9e2ba83a69557009c03944cd8e0e1332551c3eb07d22d9a54dc1dd26152a061a3862d0de929d630d86e9058e07ec1384a7383a601b48df4a6180c22982535d44909ad29962ae85570a09298e8bc822094c314f41ca4a5b8c66118a527c5fd1575292627c84f50ad5291e2f682a6948b28ac0368998947f17ac2f386f4947b0ff42e6405ba53214c402d8061237928d6299821e8b9f0ff42e74a338bc2177c37a4a2f846a4aea514c68f2ad50bd69f282f4944b1c549044a239b36365c0e34a218c52189c2824a199bca472c1d24a0babf6047a228c12f08da1142502c7191bd5279638389e493cf1c3435c49e583b60fac26749e18b1a4dac00149db8c56118a4e7c5390de927366598564938b08e493449b1a8b626c24dcc01b072516662cb8599161d26d668f959893674e7c13885af2c1d0d9e01192c100aa09c21b1c36706c60f021b9c44306e610ea4d8cbd306262eb24d6c5310ac926a627d805a93470cdc36040678f8e1f0c3d687b300ce0b124d0c6e30dae17224cdc6e30dae17324cbc55d0aae48ca4cac5590abe48ca000c0010095263e38b91b893131c542e749818a6215a24bfc0470b7614241158df292f72894517827d145125de29694be917b0d9445e4967958e28ac18a8ac892cb28a4565831d1589257e61d8c43094a2a924adcc13179a0c8c545494f805247c24a6c02d191d22762c0889c9293074c4d949438c5e55da49dc701164d24ce31b954e9263167490e441f8c5e107a495c02b19a924a63479552924b18dc98049018a7a46ea47dc69327d5234e2878df491a32b6c5944129825a04a2467cadb232d231602b91f89187303c60484a3151922fe232847e917b14d428248bb8e06132a45cd1e706d922de00b801d010122d629685170ad122ce29685b0912322444598b1704ea2f3a459c27905062c1a457c1b5093522b625488ab904e1f4a454c7011a7d229e05e80e2914b14dc10d48a1a1de08ac761489f935a26a413e89a6913b14dc6bb489b8a5a14642b448998aea15dc81f4897a04a27fa44ac04f24fd1e061128fff1fe61e047fa489384f226d2448cab3159209f456a487b95ae2b4c2348ace90c72b5c569846f1355211e0238045202121160189258902715dc046936d014515be6a1920c828715bc0a147f58fea511a3d2d4f308fd050e0a195fe8f3707540e789988ed72f343b58bce8ee3118ca0242c38c420b0a3b5c3e5178d1cde2378bcc8d5f05147cc45fb951611bc4cc456f828607540e7899e8a07105423f450184920594197830c89fb1a0c0ab8449aa1a1aba1e3c37124764cea0cdc27b1636500c58841639d9603547a4414b8e06058a098c70308d236bc1cf41198032574419295ba81273274033c19f05ed006659982871619003e08c890c8017019c005933900161e9c00586db195a0064a65800b0db632b40498bcd0126006403386db001632b42d18385001e024c00c81d300ce1b6c0058cad0b46164ca488833105e21bc3f9814b21362f4c2fe839f178e02c41e4837b119e2df40988bc88297024c00586db195a2d42049c01904f62c5400c827b00ce168c3b8800f0032052c1e3400f8032074c033800b0db632b42d1800f2bce15bc0498b632bae1bf4267883b0f96)))) (q (q (ReplayFast.packedGroup 6 0x361206cc1fd062237646548a5d1ade063c1a48345293236fca5e857506be036405188d3196903660fe87450efa03646c2418f862232a40d881b9069233ac0c782af164907fe112822718ca25e46e941fd83861bc436f8347068607fc13b827504f207f45c084eb128907fe1a48345293236fc6ec8ca9297a15d41af81ff04fe09ec06a8c6504ba36a452e8d6f0e4621743a68b2911a633aa594c02d02f6029a391cdd906920d14a4c8dbf0aea09746d481b103720d0c40494890b1a377c6e9869b0e4608f40c7896483ff0d241a294991b7e3764654857504ba36a452e8d6f03fe32d45948de51bbe1d3c42f880894bb0d141a382ad194232046e38ddf129a33aa0ffcb4b04ba36a41a48345293236fc6ec857506be07fc469c7231bbe0ac42eb88d28e474ba411c8d8483ff36a41a48345293236fc6ec8ca9297a15d41af81c303da06c40dc8347068633ac0c7802d01e605ec6f287450e9e1c8c42f81ff0b1609f452e4b4b9bb2143c2848ddf1ba632846b7897916530d241a294991b7e32a4a5e835f038607b46328cb5008a37943a2872301f203cc6e3842f19d52c960bd8a3081b3070c11c823b18ca03646e94b1d803e0054092483d8386098c6a547798a6208f428c85690ad61c542e6456f8cc24c22203c1d503b223ca08ec3e30785004600883e30dde071436e84bb0366130407485cd28a9004670e80111ba20474025850d048e00c48f887cf0fb21d3c3e991e50782212c0088dd1023a091c018804b0a1a54ec6b18cc91cae3364a50827f23dd07be0f7808d0e45047608e8011078104760088dd112f231fc015953b1ac6332472b808d0a22101a021c11d194e01d2008c3b91992382472b835f011e15d4008804b0086009c3bc4043968a37bc41e8e5b085610c421b8e2f1c7e342458e80430ade34e241ecb451bde143c592856f1a7207b429585dd107a2c743ee8d09086610b471f8e2f112b111c906477992f231fa2b7c23124d1004672b83b91c1215d4664808f06be15040208509048e2c74016801118fe54fc6f7856f1cb62c942ee8d39045e49a2393d4e1023917760f688948adf54fc6f78541048e2c742158431000238bc71f804383da013c223856e802333242a08247005a2c7472b850900820ee47048575011e0d7c25f84bd09822ca45a58def008607b41c883930e4e004427d801d0efe1de42118cf71c5e0afc2ee82a91af52d2e6648541048e00b472b8b4981aa25fa5a2c4bf09820d6259ad39710f12ca625f84c1008a011c6674b1d81ea03cc58e4b258bae175458ecd7b2a6238ba57cc6ef0dba172243ec6ff10fa1f1ca8187c495b71bf49c4461d8c261872207c5d5081d1e7e0b5810c8e3f39241224093852a1a0c2fe80930f3e0ae2367c71d0b91024e3d487b301251b2648080c914c1136e25381d127890dfe315845c86cb18543068504833b067426d837e86b314c41c8419d86b212e425a8bf307c60dfc1b286c903562be4208819c8d930f8c26b837e86cb0f8c1ac84b906fe31ac542419d87c60dfc1f684dd06b20d942f986cf0972067436484b717aa308419184d515b61c6c38f8c1c95f3126c36b84d4953b05bc59a4a6b86664d821ecc8ab09550dfe57a835987c60dfc1ac83d88e3f16fca9b8c028da707941a943d9896a12cc60384b5096e2ff423b836507c60f6428d83c287b30f8c1bf86d9277a0f6436d8a6b09ae0eac0d78b250a0913a60f384d687b30dfc27487110e2e0d9457c85f30bca0f6438f846708ee1b4c25a819d0d9212dc6188bd9185e2a74a534af987b22c7457c4a9d896a12dc1888323062e2a748be8bb0963b0dfc27483650bc61b641f18b2889d32c7c1ecc3650bc60dfc36d86d707c60ea41ec449f951613a44fe43d987b2127c8d5437f968a2c7c58e83e3075210441bf4b4787524f0258ecb4516390ed65998505076a12725a2c3e3168a11dc26a4b458eea2be259fc3a907752cee2f085e318d92cde0b8869706152c962d5838907bd2b8e8d48aca86d328cc2f185df037e11821b2c3e306ca2b8c26a83e306ca0da45718b370db22c943b64b37897212dc5f88ae30eea0da259ac16b00452b8e25c84b315c62fd2595c3af092d2b8e1b48ae308222c7625b84b317fd2b8e1b483a907c60dfc1b4449f836e0f5c24f436989662c7425b84b517fa2b8c1b283e306d22ca62308b25835a135a571c36507c61b6426a43ed8e2213521b4cb1f06ca0fb41f18b2509aa135c36c86db035a0da425c84b5096e2ff45f9841308c646ac1c48ae2964b0d941f181af09ad2b8e1d5850486ff125c24c86e3277d0d9626d8b29097212dc259837f164a0d9460d8c27082253721b2cae308f20f8c1f68b29164a0d9459284db26662ca43718496964b136c58f437f89b60dfc25a84b315c62cac23c8b2518792cae26d8ae306fe12e42598b3508f22cac6124b3587c60fb45948ae3166e0d961ec836516692cde5948ae30dc6104424b4ae3896e12cc5ff84db88ee2be459483e309b611dc5714b3587b246ac2298389036e127c599c68f0d261412598c5a323552ca625b84b916520ea45f88477097212cc59483a917e92cae2fe8b6696532be423b8b1e964f144c68a4b258bfa2db2590c0bf07bd200e2898802963f12d42598c06963b12d46034b0d817e4a3a584c52f0c5e141257ec03726a52bee351858c95b7) (ReplayFast.packedGroup 6 0x6e60dc8da89fb713dc7ed46b386461aca4e1c34b1385465e198934aa32b00bc1b74369897e0da28bcc68b0d7125de28a897683471c140d14f538c4e3d4a734c4131cd1390638b8e4088b311e422c51638e164c32689c7191a252d3e2d28b4e99f31c74904440783ba101a391c4bb0e4506760ce8cf89b8706746e14e1b833a386a6abc19d1aad32e60ce8cb89c4706747114e17833a385a713c19d1c4d41de1b192c09ccb0cfc73250258df250aa808c6f92a5d13f618e84fc9ffb074495e4177863205da7edc4fb2b613f262529516829307440a441f188de50a2094c1f1025134b63188d2c9ea713ecaa64ef7864a55f2734c4fb2add396e0e5927a9cb31c449a64e57835a0b6a727d36f05b536ce25293d896d70c4c5b542c7833a36ca132c265058d39360b394429c970b8c6c24e4983c24dc2722c26b0db606bc9164e4188fa13526dac11700da0532592c8d317ad1ace2528db4858b2c9416246b18d661b14358465d88de5582328c6510cba1bd271fcc13151612946034e2f806238ba71dc6e90db619ba71bc6290a7d38bea8e91f09c570d8c348869514c938a61b1860d0c2a34f2712c7071bbd387605e8d049c130b8c52e4e018e2a4b52444d321036e22226fcc229089937d61ff80e68bbb14ac07a85dc9be718b416c4def8dfa132a6bbc02b1aed377e0eb8e249bb311fc21c48878e06221a6e9c7131bd5374621a81969b97077c4534dc7864220826dfc4a303a21bf4a8b4dbda9fa1eda5bbc71316ed36e619193d927064fd20c2c1cf02b206126dac6810dfe1ab26d5d26506dd36a60dd86f49b4b08e49214ceb8e3249524e1c9c319d5366e8e984969b2f1d3c3ec836e9b0b1c641aa4d7f8462087a6bdc51110f135e6288858b23ce21e26bbcdbd00e935be37086d70ce5210e29588429ac70784a0e4d5d8dd209b26a5c33524b9350e30986c081a30c740684d39835e4bfa2cdc3712496166a699c713065a55d494e4d1f847a4ba2361c0c90d85346ea999229020e0212689c2df06a9342616f862d05ae06b49174b9f89e613ec2ab81fe8f6311dc5cf41a783ae069c3d893c89a0346645dd4cf3a68627aa4e1c323138533ae4e1960328fd333e9f292d285eb1a0c17a4cc98b7e0f1a660cbbb187209c265acb5f08de272a654c1e5245d328613c8926993b2b2413d8ab2991f09fc5594c819456492c5634c7f83a2128c95e4c7b8e1a184c3384c7980ae4be255ccc791571263e0f3898e98f32b0413e8ab098cb11bc096940698972ae448a827b1561269e4d3827f11c12fae5f58356986b312c5ab8c351281312e6258935050a2ae2625c283050e2452624c6d70be13116386867681a31bf425380d09883128c6fe4c3f89ea52a261ec90d04f62902311c625025e480c31147efa3de1fbc3cb44598c56116261dc60b0c2214125dec333251927d61f5924a93bb27d418d89dc972f2dcc6208b971886024c5de4c3585022b02618d17b22c52ad655a827f124130be19c825e984f1b8c1364c258e2653524fdc2630aee27ec0038244984708e4a354c1f86b600bc9cb4c1d917216325fece2b17052fbe3158460975f13fc5d74beb835e09c25f4cff904c6410a5f2c02f17b314342948d5e97af16940054bd5805e023405187450e9e212c3ec824509c247c25e2c03125b528261f38a08978711b4097920308a12f0605e8270976f076ca474bb58c6e51e2226c44d19bd2ece1288bb18d2a0c3a5d7c24d23ed2e7e38884d8973b1e1c3c8828c9693009c5a44b9b879a29825c9c55d14412e4627d84f70ac92e3e10f929700b246ba5c0c03300aa08dc0404b598012046a5a7c20904e10fee1fd91e094db49ac30c41b1836236d46608e4504ba35740e1826319b2212c42a87890e9a29b45a794732912009c720897918f12d3e3738343068a06c46da817506721b7c35c8e3b17020364660817d086e3402536c345069215dc2ba8d5d293238020d8c1b10622520a0d8cb4f1a020c441a281b103720d0c71d819302fe270ea3e9603138629b25a7c345068e4f2c6bc8b8f1c960ac418886e70dbe06c40dc83431c761af43538b4f16b20c540ca8a58971f2e0421b80d8809b023c0264b819c8a33040178b811aba14445c8817504be070c1a2834306721a6c7058b8f10a92e460e194730e8a2e3e4258b8384c633625c0c349068a52641b583c096ef0cd41ab4b6b852a41da5b4c4bf26d12d9e27d84f70ad52d56208943e947b1c6c51e4b53a4962d8a5a6c15705e529ae0f08a6a969705ac20c84988ee70cfc0968772964b1b2c17b4ac58e3a0d5255ec68d24bd297619a8abc928b298466240938636024a48fc4f909fe0aacac040f981f22b12469c5630b9520f62ad85610a091dfe9a381c68ef3331448089248e470d2438d85a50de9080e31682d683ff4ae42e441fd88fa19d20c7d4d10405036665481c303fe03646a58dd9107a33643c3877f03864b746dc818f1b7e03646a58dd9107a336442588550aee1bc4a448dd303fa1de4275c3cd1b9507f606c8d4b1bb220f466c87890e9a52f46328cb523bd063e06c8d4b1bb220f466c884b10aa1e2439a874d0aee0e94a4483c51ba6372c6328cb529b103666ec8345069252646df835f0aea32a40fe80d901aa319412e8da914ba35bc469818e81b3036412e8da881b307f46548dd914ba35bc0c780d9123e)) (q (ReplayFast.packedGroup 6 0x4523477f80021dfa659c0012369244e0008912939b00044e64a3f800228fa519c0011465298e0008a62950300045404a178002285a653c001196519e600086788bdb00042f64ca580024fc2082c0010209322600091f698ff00049b24c7580024a02442c001110931c6000929e98c700049234c5f8002476a32dc0010cb52dd6000921e96db00048db45d180021742511c00123611bd600086f4838f00040e348f183be48ca3afca210ce51bbe0008abf07291bae006800501451b965b386188dbb0c8c54d457989f613dc2b4456782b231fa25fc4f70acd12f65e4846b13d512ee28984bc84af08ec9344247846a53aa0e2ccf706c203d4a1941c18a9a004c0fc41bb848249a20d9d23d139d012e47988f108d223da008c0130ebd00060088257048e095c02580010366361c68e87d90e9e00c465283c102fa54eca398d488367095c00086dd097612fc375857904ae00040e281c10dba12ec25f81b303761bac33b8a228af310c4a9144bd85664b2212bc0011b461b9400082570dde10c46d385d516da12ec25f847f0c7612f42bc88670e9a2dd437285d504ae12ec25f897908fe18ec638953b1be2317a5bac0011b1e54ec1dc8d49194a47fc6c84b6d84ae1bbc21880011b461a8c6d346e584ae1bbc00084251b2512f612b86ef08621b7437286b9097a12046064b458fb620142be46ef8dde2d12529cb6d094e128452948958a3208c492146ef80021bbc4bc8c628ddf095c44a84350002369c28986ef008e00ac43c87d90e861464921822300e603546524895968a000444a844119ca54c40008da71ada144c6534b458002361a44ac2570cc235f2377cb450002362a2a6c5331afd0dce2238895291a51da12bc00104ae1b74375854d16ea19cc2b184bf097a4ba493481f9002e0dca12bc257038a1bbc13886dd0366000491689792b7a07140d980e296eb07140e084bb097e06cc0dd8a23a80a288a12bc2310a66153400086dd0dd64aec339836503f2000437781c5038212fc37584bd0026005c1bc821f043a0dcc16b91af04ae208a2a6c5150a992dc601981248de72dd45b884a314b1153627b85170a9902ce29985688083304c6e28a02800301040fd86f30dca1b7400080410d4202cc221937d1911000695080010a2a198c9fb44c1aa7a0eda059c4c1008231d412386e50dba06cc0dd810f03221ae40594ca786da1f5443087d90eb60acc2eb88390c0e05d434d80b298eb07ec37986e50dba4a8400082350add01d603a8ca702352be60188dab023d02ce25d84bd1c7e02cc25184a11521103e1d3800d081d130625d84bf0cda11fa075c60709da2022020c041047608e46448247038a12ec0d984c115f232eca8f81c5097606cc26080eb28aa31d265dc1c5097606cc0dd84c10322038c2019455197605f406a8904a687244448484a11215390e20183c29bf30e4c71b415b872614fa020c6e503821b7425f86eb097a01040ad8c891bf2147493481f9002e0dcc172866505b6570ca1895329bf3010437581c102b6322472184bf097a542493484409b8b11ac60240418082056e9be8519097e12f4260926903f2005400b83730cda29249f140418dca070425f86eb097a322402082df05b649a4a8495af2b861102020c15b191212fc25e92690082110c1b9851d28c9010664492692686110425f84bd00824c3c45b84f70845010657c804b0082071425d84c10332100ca2a82eb1b8a31d431d8df8a68749a437284bd0982147433281f92b5e005461f93e2a673198c2b6454383aa150a0eec1dd08d2187c0c45327825e377a986c1d702611536221854d08714c2e3749362a613184c9575301a0ca479c2e652f98e1e173297bd1f911b5233e0b388cf06f22cfa97ac1d7022e129c9ed93d88c5f18bc09a845ea5e71454331848496db29542528b6ca5e31dbc69252db8e8a51ca969c62b0ce5150e09785429b6705646d94c37839630da960cbb507314af670591a501294ae6208845e964b0ff45928a3c957f017c55f52b7a3ee0642956d24d03214a860fd929f0a660002947c7b70f5a2f6a063c0c7004520760ac92f5103a4b4a317c45d198a18bc1544b9d973a33621c1d4b907054a26299853100c6008a405c80b10b94a1e0968dde84cf1674133527f87f62984492527b8d021284420882f1bdd49ae37486db0ce1498623b84d9035a1db292cc337032d1f8e3f188429cbb14cc8e24c3b8bca1474a9982a7002e08240fc49cf8052397229ac535139d06260c493f286c70d8c61d4b9f86c62e7a46dc36311b52e4e1b18b92975f0d8c5d7483d86c620f21b2c36306c90ed61b183b496670d8c5994b0986c62c220ffc36303fd2a761b18a9c86cf0d8c1b3524d86c64dca4cac3631329265e1b1899694430d8c510524586c64c9a532c36314c948ee1b19374a3170d8c8c5412b86c604aa107c363041d169e1b185a6a4730d8caa8523386c655ea62ec36318b948be1b1944ca44b0d8c9d9520986c650ea69ec3631a79480e1b193e8a3f30d8c94451f786c64e2a8f3c363257147761b191f6a3b70d8c92651d386c648ca8cec3632339467e1b1919ea3230d8c8c8402386c6008a282c3630a09472e18d93d0858b1f1c3e187ad0f660b128e2c3630cb616141b251bb911e1a8c3a5874f10c2217c303919b89da222a6f8cc731be215e26d4c0850671) (q (ReplayFast.packedGroup 6 0x552e5378a910126297aaa4ca8f1832492c5d54b5398322a3c5a98baa812f025c12d534d949a2d441918b6492cb270c4b24885932a1bd2378c70f0de251145cf934d110a0d8a024c4a3009154fe07080df038d2da65b486f4aa7b265c631553b8e2a2e7a955c541132a4aac324487d864221f230eca210c3954de38786be9b17362c10e52ab8be64aaaa98c68b0de952dea5b91eea95f1b84a57552f8bca479aa94c1fb043631c60e18c709c7f315c71f5477976a2404a6353378a6a51da71fc901285e0e42355c6ff0d564cdc9fa41299c7e04a454884a31819549656c8ad3094e28aa54eca9d0931548e0da809d2339547e1a3919d0046071c08382da81d351b4074551d945626ac56c8abb1dee2b4a550ca171541545e1b2866ea59331d4964550da60a11faa6cc13529b110862108084aa070d140e354ff8ce210c433b4c538452314aa7ec145133953ce23c8390a9735014a5c856a897744c48808fb9097642324a2c945176953aea02942114c22ed2a74c50b00f9539e84d8a5e93b3024c4ec4be7a412353a39bc9ef0e6e2f9aa72c63105ad5236931933308c94f1e9e3896ea7bf4f7c8de4b73a91a2dcaa71c63105b54efe51993bea9bf078467d54dd8b121412a6cc41508bd26f64de950716594ede95d942e98871c0c37c8c42939b145435a89cc8d230c3c34893b6a9ab14545198618887f28cc51f843e954302e4901437586ea129c2508aa0a9a31ba436d8672a9970ffc27454c38d221a5441e54bd8c7e317aa5cc53114b5501e1a286f516eb2dd4a0341bf8dda06fc23154af8b122c228dbd1b7295343b40a28ec4a94f1a44187548f8dc2523aa4ec50302195246510866e94f7129c53d498f87fe263a962d2c50ce218b4110548f8b1218c2a46ca1b022e2a928e4c6972391122603c848888ab115423f54878e1e1722a42c1172bc1520e1d691aa8cbb075c32e547f97a651f65a885fd17a14fae5d38b8727d62d7aa26d44d0bd951e651992669afb1c646be547780020e5aa38cd8b043151960ef8190a89b0b3c165824085ff1b8417f82daa89700e4aec5449828a3b22a1dc6310de950de1a4826d235e0164a0a543380b2087a9a3c01b268d50c6984861ca8572b2471a8ad2a85316941a4871514421bd2632c0dd18c9508623395cca82b31c410f462fa42618baa03c6910a094d1e0099346a7ff304c9ff8c1896d32da43198504a7ff2d94a948a02a78f4f1c49b53f9803a47aa9fbc62102954fc64ae8e3512dd115622a8440a7d7024c60853e994064f364ef809313ad4f1e482897511da56dc4b953c196fa2f44a0989ea91d7075c47545cf8e36173a9dfca3f08814ef698886db1bd54ee6992830f276f1a542825285a50a39c24bec535072918c631a86310a09012e4be804aa7672ccc9d8ca9d09394ebe2d685a9275b0d9471d53ab8b061bd29cbc37900454e2e5b492a6a7131c043818c0ea70f194c32f86f4a70b38d45be5383821a41da25ec4bd179933fe67f9392a703196433586f4a6eb08ac6af5373932a1afa378c6df0de2172245fc503117d4dc61a9835526db06bc9ae5369808a4d9606e95daa6b342d4858864121594d4e6b98d70a2070d741af9102a69b49ac9b1534b89e6087a357cebb0d5e42b28a5c5bf22954d2696e949d0f054d1e00e8366a6831b8436b8670929f05144a78e2f0fb200243a189cea59304f40e342a3854614128d4c71317d5316e8d48c5a9abf14346af4d658a1a3592961c0170bd9314e022852918a54ade56283550e321592950c0ff00454a7e2bb88b98a2222e42c55281a3a61ae2932cb330925096614e8259004532d665a8b62a48f2a7424d523d84a2162224bcb33092d48ce029946d00fd487e36c86e90b991e7e0b5879f244e06f469e4843857e210a8fdc173038d37ce6f982d90a5e15928fbc6a90d4e45828efc27705022b9a3fac1ed0fe9476e872817d1e7d4736016808f0aea52128e2c23d24d146de7d2842d21c946d624084e109c631bc8d48408874f1f6c40283a7001a102a8d8c96b04f62f228d0ce4128a939768cf845e9c5720642384dc58c56551a3afc3650ebd36ae87090db0d46437a6d3cacf15a611ac4d54da3a94207bc3a24927924e257413a891a9b2703d40bd8d91805a538c00145ed8bda0aa224ac4950927160c1db41b9892606e245dd0db21561aa486f487192360f9c5664385870a257241fcb3309391fd62ba835f0a1e17548fd88588f3b0d1471586f48bbb0d742ee475181ea05f40168b450ea2047a278d22926265422207c50f0aea0d7c24085d5107e13c43f58731081d1c9e01687271bc917762ea850f011e00b42ba85dc8d0b0d0c38e8ca68bb31bd435c834506710ec61d8849889632d845ad83e516bd03a60748ce105ef04349044129894e12845444115804e477a088c7f506e103e617093a480931a140e8846f117620bc40d887106be05642468831246a1ecc41987ad067a1c0c258848b05f20bdc2ec93d9011e0454088812928ee473440680490f3a504c07c4b2b88222caa12ac25502da4d026c7c2fb2451362e02e8059038d23ce1f288f29b0f142c8d04179856605e241cc83924ca33526bfc0330ba135f6316944a9adb073c9614d4984d2582a55fc1c7249a1742000c001157d34760008e5c8a6b000429a4ce580024ada65dc001238919460008650948f) (ReplayFast.packedGroup 6 0x4ff628c92690ad614c49fe8ec321e23fe485b8f410992089406a95daa7fb14642b585310a5e4a2c012801516ce479c9348a490b66218ca0294b927c63f249fe81bd29f64f941db83f707bd50661298588a82b048491253fb849a2e3a9f2cff5044a3afa9f1cec9044a3ffa7e4cebd044a3fca45ccfc9117250629dcd0d10c8243529a7c4010ad9315e5308c5690e321c456953478dea329c2d852d78902025262bc9250722315c29c82d884e716bc1394be59d863fe48778f41216e08a45f24273819209ca924d34f0a092e3e2998b8e85ab18c416a52458a3202ca8d3c02b00e138ae01580311d0118263ea86411c55180e30484e30c053f269248ebc923f4c7400e891e930712944c14591a39e466422e845f0a761642590c3f916411de63bc82191202086c09c8a5a9303145c4c04e6180aa0aaa39bccf30e6d31e663c8bd3064a29da6ecd43f1f9132a656c8ac919130c5c5634c79864257724dfc9bf072d2dc65e98bcd09422f2a573c897022e2a5a560c76b063e2a5a55cd45b13622d92504d3e5263d26fe9318534926723bc1f58a08922705a49dc48b79666126a36fc6ed0dbe19ba44fc6e9291d224e27992d686cf491436c835483730aacac389128103227c0dc89bf04ea27c202ac1032aa5014e9348053068601540198c7915ce020c9fd88b72a26037c0708ac119122dc40c5816524ba0d5c36c871905d6398441180e5245224cc6ec405392f22b9c04183ff06ce2b9c04180e101be015401993fb116e02045b88053194a224c55c843528de49aca9f934703164c3c12f84f504b52ae602a80332a26020c8d384291121224e1b38ab9010510a69d78bc086cf015401991a701020d9c214847f118a1ba4ab5436780aa00cc040805305da31e48d395752ad61ba43b84055a4d201520dcc28311250156a35897900aa06e48d38083140a224402a81b9116e49ac9fd803506cd06e602a80832af219949fd93e3195206e29f1c08300aa2ae617288b727f62b9c01a930f2a262ae21e3cb6516860f1c5264ab9a33a13dca984ab18cc6110a0b9cab1157101560418ae707fe55e49f18ae70106038402a803528290156abc847f27c6469c04180352a26249444893fb15ce00d445b80e1069201541b3825d04921ba40cb8172aaf351ac22155758e5a4c3a9f1cae7010631e4175957527f64c3c27a93e2aaef0ccc0cb55759846110a964c3f9078254e412f405580aa36820dccae7006a02040299513261e0fe445b847901c2037c8d386590cd60b941a1835706664b2412e91fb1b4257940dc553181c2037c1a3862d1cc254fc8d182ab0602097aa81d1870bca50ee08381032a060a9aa0ac34325de1b4c6f58bbd06561b640b953e387fe0fe4a7793e2a51b0f047e783b6a3f70d0c1a7832b23f53f266368338929325247e44ae7a4d20f0a558cab1050609e45734ac186862dc40f08ac125194eb62998bc0a7571c4ca985215ab0e28ca7e7c57f275533962bf85ab27592bb61998e489583062c67242a185420b6a0a6c11702992a8e2bf8583270124e690a8aa312720f9449f4ab196ae09d457649419502505247ac719195923ce4798ac1122a09fc55848f391e609dc1428aec91e7250413c892291df23d447988ee9f93045c7e44f71835e0f820dfc1bf16d134061a3943a948334049f34a379ee205ec7e7497b948228dc141897aa64f0934993556f86ea436a4f0c6a9030227822b4c4f909ea15a2ab5d3fb116e0d9c4484d5b80ae356aab4c6e10dae19baa30d461293129065208a7ea8c718840968c328a4b48242925461966e54e2a04c587078112fe27d84be882f105c24b4a97a8122a2a1f3ca97121a0f9c552537fa3f209c2520c97b04ea290251bc97b04f228da137d26318e10156a31805528c202f41375327842a1412928c6312489469e2008082812b1e5c8d3809486eb130c1ba479d8e2a1e727edc46b264d233e1fb88ce907300c441c4baf89ea2eba40fc02f103d310e27f8fda96571c04621469383a249421d8c693165505be0b783b084ab030412a445987fa4dfa09ac13508b131c60fd8c70831f07b40c74b3580562cd26bcc5771af140462fe90108fdf14443f7551f80460a8e0b482a2924f249c13b8281160d52160e594849cc33984a8f556582ae4f62ab1d31d00264a2a4e1c9c328b62f4a9dbd3b70ad5557e4f5811714ed39a6734847e8a0711fc28194c6aab70cc4b044b9d9806287e096829502ae0b124f1cbe9173a410a4ecc25d2b9d27464e88a1d13c6276450f430f849e0c3a3b8c4670ee11bc62b186f085470a8c18655599ff208947615553820e071a630c1c3044a3182aa8cebb044a3fc2557d52515a62a6c5644401955e100264ac5851929553e6f2936b10b12abe4bc8aaea5874b0c0fc554b94562b641918ac8999f1c543384b2fa16208ac75d4957808a14a44ab4173a7f622dc040847f18ea23149998172954f2cbc5264a6794ce2a9a597d54b151d2cb6171833894cf2aa4533809314e12c061318b9c94270a9420f82a6933f304c5458bcd199e2a2c99d8ba6903b287c4cf8a13133a207257bcb2f15ee2cb457580931601191637c85fd0c894fae9f58c12aa9b2654a9b4a998c2e479a521ca4312622a621b1c56306c50a8e12882a3061506e60dc8440a9bb467c2304b9fa3ce53721b1c70f173e17242cf83631c75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52926acc6e32621348e5a18b51062a293268ed39f239e348a64ecb6516a22d7c9f08a4c99330a141408bce93534bf453091dd135209aa64ac3a924c5318631880fbaa1649dc07d82da98bf30fca7182e8988f09ac0db81bd27050a866ae82a0980b4ebc1364be98242048c5f342a1a3ba09ac0de82a120ed2f9656c8975050a305a4f4d45313d2503c54849e9864a0c645d649dd888e3012452c9dd06260c844f44219811e2cd202cc9010432229402c83e094374624909843a940f246c56a83eb15a523be4778a0707d2286a5cec4a112112cae2538992818f2cac37e8707188d030e06180c696d30c4c537405f80be250a4eac6db0a7d241e1f28906939324dc1f58b5e813b02748cf426f84de08724e3c6d916d10c5e4e389d5062e27225ccc16709312da637086e916d12e3e1539587148d29c6554831b14e12a561f3890b07d22a52376c6e10dd21bb45b44b09a8760aa2557d54b155d287e75d80d51e6925963818daf0f031c0c321436998fe0da43c0492181b60374739491d802e0aaa3c0cc7f249106c60d886c987fa0f0a145c995240d06c6145953b03621c54a2286710b9216462cf836481970074065805484074cf487f86a721ed06c614585630802247414585630362100410185a50fdd080e1458563036216441888715040616cc2e683e30d9250aa0d8c28b0e2a48b40f08591124215742ab8563040616cc0d886550f02170c62f951d0d934f8c12e8b9d0d911e061458715245a07842ae8563040616cc2e692232a3a3f249f1924304ba144401086c91c5652dc58445918516158c562855d0aae1c541018401036219545c783e30b861e7462f86f50f02287c8de81b7035e16440ca8964943f4a2c64a825e8f0315742ab87150ac606c432a86f516661e742d993e32516097c00a858504b62eeca9c8781143d2e3e5628563080228943f749218ac619840d8491d86920d0c3f745919e6a3aecaa880d50b21246623c93bf1731245e73682631cdd238675082631d611b2673882251e2d164648c8e3512390a2e14582410b963a540d8847f124a10041f185b30b221b244d58ad315ae378c56145919242238448b891c85171644188828b04060f0c1f1825d080216cc9f88de9171e035475e929f1d492e767e4887516133a941128fe08b230f0c1018b9d08fe170c2e2851904be0fdc1e0809b2936161c1db859116124ccc5aa853104b64cd42324b9d8b66278a07bd5ad01ee240a5c9cc792699287e75e8e711ab23afa4f1cec321e23d0485680d513c243b23c9cbbb2a710a2e1018ac50e3a48b40f0828b04823a5419a951c8517080c56289e306860f0c2e1871d066a53541a585b3143e088c12e8b93217a3ffc7a390ff208e144c68a879305152e4e5c78b931d7a3fcc493903c97270d6c45087d30aee47948228afb20912e3e7388f371af23c8250fc47f06560cd491681ad0686292428c856b16d22c24298948c93c716cc76190f12ab23d0406a825d13c5245e48b909b1229249e06a8b008feb14a43fa46c98d923d1245cc2b320f1228601794f890eb00bc3bcc57729f10e161c28bcc8e4706f4a9146c99ce23cdc0158f170a523d146af8f368d5f0ac415a8f928cb7526c9c545918b0e026c9328b688407119c0d882410a82158ca0289250b221cdc65a82030622097491f865b066e0cc420084070d5e1b245c38c1115162e745d346c988de20845c58a8f143e2eaa357c40111da09ec4db465b8802101c32d86c927ea1f1c43786af170e304431086448d5f100423792e312e5080e23381b10482553423381b10482158c2c88737196a50144928bd70802101c2a082230cb61b2419093f504061abc6c190b30f8e0f8c2e2810f0f46535415e8d810d462a6c60846c9983211bc609465b93ae2804501862127e621d432245918e3a119c0d88c990482158ca028cfb035a250c8f385cd07c61564282857129be2b1449283350656119c0d88563280a16cc8e1859124ee004494c94d88b23164445c89d08b2322e465a899927fe492c4ef41b1836251144d084010b224bbc39187ee8b2316440d885cb07c6196c96a871d0e1e2284a158311268a32a232dc4011142196c3f745918362172c1fe81b1288a53dc493940510c61de42c892d50b4a1c7438786c908c606f497f932104ba2ae459746c98b4a1b248cc845b2642568a493c1b1291606c4a2294f70b663a544318be4923f183c30b85048fdf249c64e41b18362160e38d83fd09a90da61288504840742ac7f88ebb214e4da485941b1a7fa54ec0d885830b86080c1b445838aba54ec38a8a25243e173494b95812a5e19ca1b4c7151ade19cc5408b9327f6086a101c5c303f6070c38a864f1a3a28cc3ce8b8f14ca247c97f81bd1876080a0d8d3fd06d23b0c9348ff9008a0894878953b0e2a42dc2c185c3036219cc5c98baf17d2196e52e8bbd2a3906c60d887150b6628cc3f78a648b0742dc878936521b10da69fe87150b06369c3158673124a2aec2ae953b0cb6170c1b4879d14ca0a9c5d78ac315662b1c14a8d6b1fd632ec13190368b074ff42ae953b27c6490c9459269004a3f242c1865baa761c54a3585cc8b07170c2218c610aba1c542d9865b0ebe160ca7d93e4a8d7167c3af4be988023fe41128c9c8fdf06c43278cbb1f9e410c5f487ef2199327664e891aa7fb4ff4a2dc5192575) (ReplayFast.packedGroup 6 0x115618586e12ad254aa17fc17b1ea9063e6b994651c0a35cc116822308aa00f412e8da105fe0794a0e82dd06a21f340cc832b190248242128415083213640c7435d856646ea0c7c0bb019a063ca0289bf1cee3dcc7ba8ead0bfe25fa0c7c03d241203bc05d80cd280a26fc0c78bb1005a3a220c7cead1d360d7426485d91c6e02340c744c9a0d23bd42648da285ff08b422a825d1b4235cc07382ff05c21d6421e95692426279c4ec475986220f8c233842508fa36a43ac4ead9dba450c807914112ae414238fc263009e1c7a74dc5270a56409a71bcead12fe419a2ecd02712fe3a6a0c7c35d04c6013c0c742ff845a09746d08e051ae6039c20082e907fe4fc416d8e37087a48a419882ff0e42002c2ec4e3781ce11541ff842508ce08b41dc8e369e0b120495e4e379ae6126412e8da10622039c1f187589763009c0148f111e0a3c4c4ab8f068eb31004a5695f52c0e557c4f58bcb14ee2f3c251875888ab110c5d881e506a25074073844107fe038c05c8d731c0a23749998455251932060f288dd080207cc1959209171e04325d8c4431c0a35cc1168bb103ce11f407182e9088202e405d93f103e6008c08582da976338146b980e719021104116825d1b4207d419c902d08f20b8490989d91762472434894a70dc6108c9af8e36a05b0ce420082e9205a002c22a82ff0bb1320611681f519021964335917913ce18fc9f2868912324d7e00f935e99030cc47028d73045a0ba49f88c80892745e424986b8a7e31b8416592af13b14f9631f8e37297946668cc8cc09a47144459a4c2b8e22583229ac535072d0e665da942f07312da66918c2b063e2da29f1c045238d152e5158a8f0a962a329dfc4f92bdd4ee60308022a75f19842b653ab8dda1192083c5e5020d4e56001938ba9c2046a9c1cf03056a3a3a9b6d36d1f7930ae6158a76a6eb3bfc1129030a6db0ad489f4ccb8a1e332a9b4c02b2882469a9b2c28314954c969928ad2a6134c24a1e535ba4120662260cc15151a563c6074491aae65522084c951157502660848099092213029a6d0f51f4e05f47a2469d8d3a2b4a6d4d43f1b5123ae28588eaa67b1a8c4095335868635cc9089470a64b30442a58c0ea377143c8dd4b2b82fa12ba475c6410c011a7656884a3145516d62da869c880f101c4754961880e4c940e98960922b2cac4c54275922a09d2992c40711d627ba5f1c6fd099d29ee53d8be2a5eb3bd41129028a5b341340468f549cd700bc73549c1938208ac1138e9ca527007c20a94dc8c5f3314317526d84122eea1b6c50d06d93f860e48191028523ae0ed88ea8bdb3f842f651df831604922f5d2ff286609b20dfc6ed0bd606fa60dc4b3096e12e460d511da4da0ce2845c66325b13da604e89da9da73bac06a8f68844331c41104ea5a162170485549d58db2275268aced3044a401a625cecf0456448a49ac6f50a7e2cca1b9d1212116447488383732009248ea1782e8922b477c6254275922a24d413a892299074a4c75249fb990634524abc22512ad108611389fa82d705ac21040c78986031a971c343275530961968c24892b026424a52c38db25132960c32525e949ee25a927a87070d741c1529f8dd252ba8d0d4672585255e2dd8956939b1adc4e64a9587c646820f4c46d03d11aae19086aa920f00ac9ba409d836a06f404e43e787ce2a541f58906a49b4a540c0817f1e11241e1f389071529294e92681948de7294c37952978246048401152959f3242bc0be8f34a527037406d8e78820f0aa41538107252949968fc91ae8ddb1b643764c83805e320a924d35b21b1034e36c80d2a4834ee48665223a1f243b432090f4a357084416c511380aa0a924e4c9c916c12fb61438bec9b8b2a2c543846b13311b0e88991170c82446a02cd1990d860162061c0c30b4e46aa1c5c37f1b8a0e2c742520785d2473ca024d1d841648921eeca6107ba3472054c0a919ed48060808e5ca31313549b684d6847f08fc0295137a99e13eca6b464b926e192c5b04c75831a062c63a502d89a21c822f5c5eb08b93fce06183de9fc30d141524fc9849625527c9c99d15353a1601180c3290538fe11c8052809726f4025827f141d121e9e5848713a707849e949af94ae28c413e8a4a91cb274c472827f135d2c8e11a80b2925f2ed471f4019803224ba4d4d2fd135126ce4d980c501920e4a4c8d1dd264a25524b1c9910642258a4e0cef9044a40b24d4c9a914c213cc92048ff844a3a12473c8e711fe262a4dec9bd164644dc4e04b23937a541c5914c81a402110220dc41b188d2566a4c809b2a3d039600880e52581254656c8c8115a523fe487899324962562473c8e711d2426c47f95b712a123de47b8b5e9ec7262c474893e9dcb043c0cb4ea3a9ce2a3a538c17d03023eda20dd1dd0836255683b826a929729c418c957e91f3089c1158ea291ef272c5b19393167123a64c6894b01262552473c8e711ee23a404988f89d4b3d8c06a8ee48c8f1c0c3234ea197a6305c13e8b1a9d2b3a2c06a8f0e9bc711f46f14e73a72a337a738c27d162538ae2218439020249da08cc9b5023203da6f1c717292135ae0f18097832a4a4c04b4c999ad632644b8828312b935c62e0897097d335cc5f48d709b5f001c59a4d83824650526bcc287171135ae48d8ac9050e2b526afcb6116a20a1c49b4d5d8592)) (q (ReplayFast.packedGroup 6 0x29fc5f689028407080c85a90af0d4642ca712c08f290137e607d82ec85ff0bfc7de4a53a1be3cf485590e11f3e253486b45ed8db20b2c2f641e1866607840918a52938f4de41844907938e11723acc7591d4e241c11c903e9b9b1c8c44f82d8920f1d640298ea68eb31d6482a8907047640fa483c9071fc6011406692692096415c6d6c2252bb51d664838fe3019a3c8c01390570a121d62483cdad209600ac6e68231120e41526e6c4011b9a491482a4dcd9b5a412c0158907920e415a6d6cdad209e147c2008dcd20aa374611880b29b9b3c8c5a490569b5b019429e806126ce0e526ccd299046a4bf498e4d958a6235a628a94be9a2b03544474d118ada4aec0d84c89826a3a1211bc23700a532062dd8bd890a321448434c618462558a614d51b1555214671f8eb9214a30a49be90a318c2424c93486a104463fbc29480451a5221443a094ab1e6531868528c2926fa428c71f8eb9188b00ac4834c299c7e3ae48528c29211e3ccc62290a304760974934903b2126312604680d51a45311685285091e6638fc75c8f970052035448385bb2126314c3508fee988308ec9454c2986223e5c8478f3302f6429485081970d82527a60ec519047614c4a7649078b76142448384e51aa12ee611c80fa91f323e46d6459595b23224a1544afa452531c50944ada3e221e47354495806200bc78a44838906268c19b8dd08907268c5f48121066e1a6c0ba84951b3243c46ca90b721de14447a0802f177243348768197085e338c871835b103e30743e787d90faa1f4c82190d9100a1d3c41491e52a72029c00184ad095e163c2c683cd001a2794241870709da1654862882f081a112c4204c1d8a2216e460e44959346048419b849526de46140cb8c45085e1184a024bb9811e34449b593548d5f2ee435795e31f552fa692c84371345048609089a296ff25e46a74b5d9ca611bcab341218a2a2dfc19b81210e1a156c8e986be824314545ae856516fe0cdc92c9183230a04840918437047a4a24a3a825e97631a2412d4b7f866e268c974819696f32de4aa28b7e96bb1c3c19b89a3032e4dcc9744ae19db608948064a0f8476283a56fc4012576020c0d84add85d2083c17646878d722b74344868710792a8e1fa9538892b2a8c98c92eb09a61c4419b81950d7e0fd424a48ab915647c2551c33715464baa56ed3410d712b3662b94c695471b0421883c0941751cc9b58e0a8f771c7496a407789ee13cc03b4451a42650fc9d1439f9776016a048c66d257501ae0978aa30dfa11bc0eb84cf10662044228886f0122187c6b487bb1fb60e7c0a5806b0a16532407a8a0a954711bc03694f4927710043b588972a322a5c258893b09dd040601c81e500a6038c90880b901764a84566810115c22a8a566c05326b52a8e02981e501c602fc56f84c3021e1004566805303ca038c05f8adf0986043c16f8da715452b3656e840113562b545668acf07ca3f6a570c13528ee0baa56fc87f15a52b7656e870715c12b7656e870115bd2b9e029922a954710044d58ad515862b34569812d07ca38923bfca2323be1dfa550cfcf268d1c7e295871e946f0cd48d446698cd217142b64a178822498426c86e1282d283e118823d036128263be9510937b0e242314935a3622c42497c9b7296223b243dc33f06762df22fdc5fb151d19666e6937488ab345411582271d2d0dce200887b137a09e4507418f920224ba07dc0fb142e2fa207dc18f26fa039c1fc80fb031e004493b8135072604046b9950b045a285c58e942506e60ee4715866b0cb22a8c1db849b0dc607d449a43739c0a35cc3608a090732126422a89c302520dca2edc0450bb5285e248818f26fa03ec0c780e707f22c7450b870d09260e64a184a1781f650940c780e707f235cc0088339045a07d493b950b04ba276409a86910dc637e24f4c0732536534a4dfc6d9189103ee07d937d031d1cbe3978bf0892338146b981df1542353a07dc0fb01ce0ffc1f181e501c602fc7028d7324220b740c7810f0f9a26fc01c944b24ee285c92a825f0db21b5ca30830b07324a4ca0289e9154e4fac24893fe942f063c07d8d731c0a26fc0f280e305ba1f3407383ff07c602fc0878311065627a455393eb27fe0dc4aa484a7279a11bc8084a0987fe0f0c21994ca873310cc1e040fb831e0ba411680e707f20ffc7028d73137e07d4a85801101f631845da94eb07322ecc23f93f10d82270c7a58ecf224644945a4910493d310045b18cb5167212c45af89cb0e064a1a4dfca171a9e02e494b497f92fe503451b497f9f663d2c0be9120831f08ec0c74923941229f22eccb5f149a2d446208b5c89931004573449d880230a42378896834f0b24584418f899200f40c78be901ce0f8c7028d73045a12740f2941d05ba497492d835701c61b5c05d920907724ec449181a70bb210f2491c0cd12fd1276264818f17d21b045c980e707720ffc360851f17d238146b9822d019a26fc21e897f107e104424e84f12ad2248a4dfc0e707720ffc3608be91ae608b40668425093225fe0948fb5224e44ac76890052252142c01487598b76314a2ecd213061627a20d3d49d05264ffc0d38a4d13323a8c54541a7864a2d8c5af89cb034e2ce2264c0e707f20ffc0c7844308820f046b9825f045a54e42649227178207d48fc44c9aa72518499982e12425) (q (ReplayFast.packedGroup 6 0x557c0a692ab1bbe03541888e1884f756f43f78bd707c64be41338bd284cb2f3431086fd09660d041f183850b96266c2a08b470c8a2f2c43586810f520994420426782961a6c0ee947f24fa25740b28bcd03b6057c49787372b6e29dc0358b7d0c424fdc09680dd186507763f795bd0e2a4c2c2b1866f0c2a066e30681fe82cb1fbc59295bc82971fbcade878d02be1fbcade816517ae49f40cd826712ea0c842fe81dd2a2a24d44b6814b0cba24ba0a5c41124fa130c0af84a7287e24144a98c7701261b5c0a5894684cf066cade92f90f4e0f8c1338904833756f413d819b16364be43d383e31472099e18f8e15125d066e13d85fd1b8e0774a8a87c9126a2c4c41b95bd033611bc497419baae62edc51c83e3133631da0b2c15f0fde56f438a930b0336057c3f795bd02ca25d41b187a711a6119c48283e326ed0596ade87ef0ac64c2c38a815f064254ec9b188d30b3e0f8c1338e3482bf057c49b406b8d3651f40b2831102962d440358ab882cb05943418ba1065e052c0358b5082cb49f45e68cf312ba076c58386f90d3656f49e28b71119e2f1c0a5859d106a1b5c1cd931680d745f414f806a82971a6c93e95bd0fde2f5c1a38b5112ba2f34a3f81db02960c444d8816518fe4c041f18131126a18dc2e4855f0ab2501a0a5c95d179a076c34d927d02962dc46799560829725745e681db24fa1be43f795bd02ce24a498083e3026224d49d084110e6e53bc24c814b07360f343688835178d0d1e1a3927d2b7a1fbc5eb931b0d7224dc2fe832103ba545449a896d0c6e1bd434785a08d731fbcade827b02be17f41909515162624a42d0d301125e0f8c70a419b8fde56f49b181d904f656f43f7819b16364fcc3e488370dfe158c2d0859f0b462c3c35c878d964a4c6a35cd58b04cf119ca8b419b8ac61bc41b189a10cca1ae2035d5bd0e3601ac98d8bcc80d756f438a927d125e1c6c38786d70fde11bc0cd8bd31dee29dc0b2832f27de4e34121826707c60fdc035419b925e49f40cd8975278e17f40ee9515126a31dc4b6419b88de066c13d8b1b1dee17f451c951518ee2c4a133c5cb20ca1564282420f83ea2f7c282838d041d01ae20087ef044616cc497909b1ca620bc3c687f3187225745e38bd3160e01ac13387e3126130e641d87cb1b8e25d413d8b1a8f4f048438787a70b912dde4d0870f0d72183c0ff4ac192ea09dc58d4a9d95762ba413b8936927703ec172472fa49a4a547a1817b1f4913263768a2108fd12c6a1f94991539127605e937e823b1cbc1f1806500a638fc11788f1023a1b64374862b1bd62f0424e411d80a60f8c71f811d11e208bc5bb807b00f251b4670872f00ca12c467b8395187213ec5e0849d0a4a1b4c195841525260a9c219810c893b100424e893a896310041f1805312f238fc08e88f1096213245bb8ce10e5e5094a7f81351ea62b0436b870d24ee0aa44ec8f989a5702f469e4cf78f4a118a657c46108be14e41ca449d893a57d25bbc05307c651b439788978c6e2f7a397ce3f0e5d208653e88208e5f10043978bd9152d1cbe200889716ee1dac397812f12f2019465787c70ec235b42584caf82ea10043b583e309623b1c56088219042303a5bbc40116ee12c25ecc3e311e12dde1f188f10802014ca1295190e5e225c9c4940503ca019454b81cb237e17045bb84c0962f27f4acf88ec93c305f46e2470593c21c0c3828bcc93c330443858bd08ffb2f341f58bce8b6f47ac120449592e22c5c13b8ad486472eec29e93e6851f3f7c1918fbf051e125474885b70ffa3e222dbc4951d2208941918fbf1fbe125474880450a2252ec06a8f14889b0114015851119be08a429487cf17b252ec6bb844d0efa16dc0e994db19ed1ff66228fdd0ff714646e844ad879a359a191c03d06464a2c11d8faa86470c8c24a8e9086473c547ee83231fbd0fce0738d70864716ec28480d5004e0194147954f1f8e0ee414cc0e712e10a3e2d984951d223f7c78a802701aa0a3c7ee85cb0a1231147df83b92a9e3f1a147cfdf1e2a125474880d507e63efc288828f1b5e52ea147c3f3141e16cc7ef8f15092a3a4401380d51f7e13147c882251f123eac299825d1f763c547ef8511092a3a4406a80270b6612b46a88b350f9e1f643e984ed001a03b43a7879523ca000c2c68325063a0c8c14c828f10a20984164821a898b1444a5b43f39fb234ac7e684951d223c5406a8fdf0b6627847dd83f323fe32ba1f9c7fd1a563f341f984c51faa30747d543f39a563f3424a8e911e2a03542d987470ff60fca695c7fd007a12547488f1501aa3f7c2d983f71fb229844f08f891f763ab45808caf84ba3e423fec4951d223f04023803d1e2a035401387fd1f9a0ee47568caf1f8d1ff624a8e911f82011c01e8f1501aa009c7ef85b31fb23ab4039873d0ffa1d248f283f31a56129c2c64ead84464a2a24ac4951f7e3ab411c8faa9d5b147c9874495892a25e47ee8fdf0b7614348f88d510fa615dc8f28f910b1a09747dd86a91fb1276e1118052914b08bc029447b88f6276a18bc8a5062d3a9e79e817d1f3d3a8e0de82d728652e765ce89109d37467c9d549838dc631b4626495fa63a06c21bac37512bd0b4e2538982826f04dc169484fa5261b8437485890dd9180642786009d2f31148584e77a162429c8598c451d7539ae38a86729c6f) (ReplayFast.packedGroup 6 0x1ac0a389eb08022f3c44895f502222f4c0e18a7702961a2c09181f316a220b45e8942316fa4ed412f936f233a52645ef8d73260d05760f981f504a248ec14f8631041d052e0a3806b080222440888bd3038629dc5e581592bea128c4f5812316a22da40af4123828e01ac200889102222f4c0e18a7713d657d40eb8bcf0e0e02dc5a8955f1a861b0412f8bd10be6185c30781f304a2508c69f850516fa2f241088bb524760e3c451411180d6051c0888ba10246077c9e94123828e2d440888ba10d3601ac4f584012bea075c05b8bcf14ee31e4aaf84a70296048c5e5414b894e1c1c0ac86810ace16fc2244123966e542c7da411180d6051c4f584012bea075c5e7870716a204441f185bf0ed62c3453b955f094e13f2088c14716a201ac05b84011122492c53b81df03ba065205bc06b028e2c1c20088910222077419b832f17a62d445d0956d178e02dc0a595f528ca077c4f58bd316a22e84ab6840103ba052c3b5816103ae2f1c25c8bcf0df6043c0cf81232412353c0328d3108ce12f44688f5317960aac0ae942d128a20ec3b98b7c833f043c4f58bd308022f3c37d81df0e6e34c40b0812300ca2f9a0a5d2cd1bea4c140de80bb017201eca3294f10db24a845e8823301262df2088c311028e27ac53b811117a60cc45a88ba102ae052c0afd3d9246a20c4035814713d6072c2008bcf265a57d426683e30b7e1704073897922e5052e0a38a7700d610040888bd316a2557c4f58bcf1122052cafa870709462f2c345816500162f440af942316fa4e845e48fdb07c62d1c3b541658c26279a0afc06b0802051c53b811117a6052cafa84a317962d444f58bcf11222f44999847f284636a45be81b5112e35ca088c14714ee01ac20088910222129c25295f517964b346fa9305017602e403d86d723221064923411182be059423e814700d610041888a7702be2d4423389eb03962c1cafa8def106248d408893d882cb057c0358401028e2f3c37d869b13d629dc0e58bd102ca57d46fa806508ee2f245e889eb28fe07a20afc06b0802051c4f5815f17a20594a6595f482cb0c4432e8b5082bf051c0358401179e1bec34d89eb14ee0c445838891131e57d40af8b510672557c6df8bcb02ca067c1328371106620c440888650d5a1b2c0b88b551b522f2425e844e84cb4c543b541658df64f647fe876f0b7e2204358415f931e29dc188840102222d442f9898f08022f3c37d89eb14ee072caaf93d91ffa48d41f1876b10624cac07384cb12f201e425e8e3b191104460ab815917422f2c989931507361dac0888bc6828f01ac20081472959054e62b8cc4828f01ac20081651d42057c0a395ed0642054cafa846f2b6e38d45ec95f082a701ac200815f02ca3a849fa87c710de051caf685fd2be60754132846708ee21f40a994010b763002132d4cb00d5059603584011122070caf8815f028e57cc13282670f9220dca5684ef00ca039c1f1916302c9099e03584011122070caf881472be65634a564265828e01ac200815f08ce30acafa902b08de57aa0a5d32d00d5051e0358401028e052c0b2d32d2b91052e0a3870d00d6100444884c3038657c40a58165094645e473888c28387077c0ee833703290596035840102be52b426181d508020c7c08b882115361f1c3e483e30ec21dbc073848b00ca4f6a0a5c613028f01ac200815f1d42052cafa8165028e17cc0e195f1094e52b49fa87c510ca1f243b787c70ec2100454d86b107c616fc0738a8d00ca4b020e1c06b080222440ee94ad0802057c9fa87c70f46077c2f98191021e0af20a3c14b02ca01ac20095f51d42057c0ea88910386077ca5693f50f8e1d840ee8191021e23c4997816107c6482471a8d4f16fe119c03280790dbe051c0938abe83bb04ac6b941c38296059403584012bea3a8437f815f03aa070c13e8a39094e20846fe8a9b0f8a119c23583e30b7e2194588946d27ae18ac3b68b12838701ac200814b02ca57d4750815f11222a3425384011bfa2a6c233846b07c6300499580e7026a04744bc80791c763a120b2c06b08023a8419094ac82bf26dc13e89fe829753c403540af88fa19da035c14b03ba119c0b2927d2b7a1fbc5eb8b0712ba088c51e8bcd03b601ac5e9870f25f217248e183e30a8226545e38bb7105e1fcc49880af2a422592057c61b0c3e188437a87e3038501aeade87ef02ca2f5c93e81dd08ce257451e8bcd03b62c1c382815f015e1a6c1338a7700d62df431093f71e020f8c1328385077e233c439819f07362f2c5b887c1091d099e2fe88cd1196129c349832509b62b6c41986cb0d9a19fc33e886f0c861504a4485090b9621541f183f70ef62f1c29395b282cb0774233826717a656f43f7856312ba4d8c4d085930b462f1c13d8165179a1bf441a839b262e56f43f793630b462f1c58388d307c6119c4ae8165179a076c1338bd317c620bc3f989310b261bf441a839b103609ec2cf85632a764c2c38a834117962dc493d847906ca0e6449a8671032e112c31282e1065e2de213dd5bd0fde09ec13395bd0fde257453b815f11a60f8c2338bd3125e052406a8e5a84cf56f43f786f126c60d8c332863e83bb07743f795bd04ce09ee5928bcc84cf49f4381895d03b6130c13d95bd0fde2f5c0af892f0e6e099c7298bd3106620c438787a70ec221bc91a85c914ee)))) (q (q (ReplayFast.packedGroup 6 0x5c9be8663040a099c75b80f3055e047c3aa87bf06520bfc53582ec85ff0bfc51343298cc608ec12f8c41002a49a49be85192566171a17fcc85080223f406d82811dd20ca434d868e84cf54cc979819704cd081676a8427032e3bbc1028eb72a664bcc133c24906060994a9b897a840b03d41578af882f7310400b823b040a19b417f826702f654cc979867f2bee19e42b6417b84763104009820508d60bfc00b913704ba05ea235c205183a3104009801704760bfc89b884724d212ec8988f5108d6402406a8225297512ee11d8c410026005c17f9137040a19b460e859d0086009425d851323aa0ad43e78bc50efa00344fd8f1d1eb20bac11288428977211c7bf903501aa089464d800285ff0814336823b0a324aec17f82050cda010c11d84bb01aa0b9c6688f1d0ada1a3c1128121145512ee336823b0ada15bc200864311250bfe1028c1d0b3a010c11d8c41004a004c934851912f2141c26f825d05fe024442380d50975137e11d80430b3a0814283866d0a324aec26f45079e6220e47bf44df840a3074423823b0b3a010c06a84bb10a240d489882af044a2aea25dc513107252ec1128fec840b16740218c41004a12ec10284df0a0e175c06a80088baf427441c91708a0f08ec33185070cc608ec9be851924d2310400a825f0b8f29b4afb82ed24be28dc6998bb089bf08149be823b0b3a010c6208025002e137c13380d5001245c4a9992f30cfe4964afb919704ca19e44bd44df9882081425d89790b3a010c012851301aa002481492f51bad081625d859d0086310401280171eea3c741128045028a273c4a787390e7e137c289877d0eae3dfc102811b057e03cc8c38f30897716740218c41002608ec2a68247057e12ec7ba8f31028a20e40798e2f1efe138c3318d89055e3d44283c69300e30cd41764009828a141c038800700124e2c04f45078e7e1cf43ab87490a0e046a25dcc41004a010c25d459d808608ec620802524d24df44bc8e8f1f7a3c4c25dc0d51b2e000a196c0d517a9010e9be8043065a122e7898fb903023f5a196c23b26fa010c78992691f7a25e47478c41002609747c780d517aa0984131931d1f0d0bfe7818f7f227e451c83a80d5008e1ac481a82250b8e17b2021c0430cda08ec28c92bb05fe09740bf42ff82f6010a173c0d501ba3d9a0bdc23b04be19b460e92690ada2d9c524923f02f60bb4195833505d61a6436494ee82f708ec336856d080e1a14035404398820094009823b24d24df44bc86450b3a0a4c02185f305ce05ec12e81b31db60acc2eb91d5108a1f3c31d80ed065a0baa0d9c2b301e605148bb8d210eae0afc3ea8a35125606cc82692d901aa19720bdc4bb02f50b9e159861505fd010e17386770476310433180250c8a16744bc817b24d2146495d804282f74b4476a4043828a010c0bd80d5201244040229368808705140798f511e3a0abc022822500850b9e2ce82930476146424582e71efd122e12e859d0526191411d897918820094009926909163c0c89f907501aa19f4358d31d04c22f52245c51904760b9e3318693066a122c17346938cc6146411d86e48d1f17142e194d48b3b16743478f3102fa427a347c645047625e46208025002e004c934913702fe097433f8f7f0cfa3c0a33fd53306624bca33ec145227e40d483a804501aa08949f1807109be282439c4677a26205ec7bf459d8c8a08ec6208017002649a49be89790cee0c440bd82ff0b3a39f449591370fb23c743a18045044a273a33bc645047631040128017002649a44bc868f04ba19fc33e817d0cee39f2347c59d1daa44047a8846b226e051480480d527c519fe322823b18820094009926912f2097433e86771df519f675b90911e6240e40a2851301aa02348e3865d008e366484a46779882004c00b823b226e0974012926912f205140d980d50cfa023433741b39eaa3c744958045044a06ca337c1450cfa197433786771e3919f68268fe90cef144c9f1465d828a1974337d00d15c20114131806f0e72212c3be824509ca544232ec513166919167ba817d22d5190e09089048c37307489946158a265302114c2291b0d12ee0a284ba8bdb011c29582252a21168e2ba808f10124dac59445a181ba3b4a0bfc5a102fe05ec7bc45a19ea205f4894459da11a05ec79845938b760354aa744e7813a118c52d86e1173d136e2eb92e4899b0f0c1e083f72a71122e5b392bb276e01ac0de937e88d7143c2899100889f4dfc0d784d8864f1ef419340eb8d4a143c0754417882e13b4665444b948a2412224c04713d110667898fb9051e3f5c36081970d4e48c220bc50f0c0e4b2c1ad440784761e621f2c3e51ca50bf620082a505fa2e3c08188dc870b0a5415b43638a6647721a3c50f2a9d0d0632088eb09ce153a196c2bf02f10c3e2888858853f005c94940b789f602da0a3c34b028d09ee388917884cf1ba42f64265865a2af2119c6331379084623b8a1682db05b4187420f92c2130c20341c3890a317a0cfc91908850656192894882c310643cf415f88ce481a0a5c33323f5048e37492c2816f13dc20b406b80d610040a38bcf13d602dc088812317962d4499692cd1bea0ffc5e9918312f21bec3408a772abe2e4c0e58159094a452c2244123822202dc0358401028e2f3c448932d1c9a37d41ff8b9312f208e47524111816e) (ReplayFast.packedGroup 6 0x178c00c92690446147c6cf86a1086e03644e183391daa402488f91251f7205fc03a40d9886e147c3508c4f0385003e00485e30bca49a4350803d06860b8c21b800f04ba0d44623800b28f102a65eb86ce801f49a417184372aee05fc16e8019154d002600480d90a3e010c21880a90c32197c0ff926905c610dc00780191b3e04646778d35270e169c201411993860ce476a92c71ea205fca9340098a3e010c21880a90c32197c0ff801924d20b8469382e3086e10ac0078d9f0d42033424e960d1ae63814a32849b13b2270c004817a81b3147c6cf80e70a3e10c405486190fce010c32f81ff003249a41708d27086e10ac00782231b3e1a8406c8175023251542d38d35270d04667e58ee922a2455c03a901c815302a4007851f0d4200f4021842b0c2604640cd91dd175e4bdc8fc8bbb04ba141400e936f02b5066e28f8b772b5e56f208cd5af239e0ba2054c00f2b5e147c6cf86a10086039c1ff8437077210ac218861305d2057c15f916d1dea40a48b28fd31eea17fc8a681ed008a0712007c0190a3e367c35080430dc21b8c00786b523a61a2429f80a91782039c12f8e0507f210ac218825b08c226e2054c0430d42147c6cf800f0d6a10c421b842b0d12187437186e123a614fc34589a10dae0064054811904be0efc3c994988233100c1dc825f17760e2412d8087003e0aaca02916b1dea40a48b2914d213a17fc2ed40a988621d4c227806a801f010c4d086d7003249a428f8d9f085610c430c843705c602a408c943909b2270c59681af1daa3d4469e817f001d046621584310a3e186421b80a9003249a41708d2705c6010c4d086a101b2065c12e91dd0221036693482e30032147c6cf86a1007a270c5969129258e238c4ce816125ed02a693482e30086268437386e30032147c6cf86a1019a2f046b980e70922263c1dc89c3165a126476a80099ea200247dc404b8dda537200cc0d90492093c12e9269007a010c054819b036610b4a1f80191c96274c92e950b24ee10cc07e830b0dc22684a6e8129009645aa00cc0d904ba066c0d980a90492094402182052916097428f84371bc635ac08c89b500324b84496420581b2092408841b3886e1b020cdc0a901b20924127825d068a49a4111851f1b3e1a8401e819b0d1a09949b795f70d7e1b04a9b93870e2210ac10281b329ba26ec77a420584ba10c436041b382fe065ca6e81b3040a003e06a800e836726ec7e9419b81b209740bf80a90d4249a4021819b036617cc2158431287e099a0bfc17f0915099e0cb82671f723c4c7eb80d5173a09d407b4267832e088c10280d511fa2444484868111be0514355916b04ce240a13ad25d1215081678e8f6d1eea01d602280f50052051403a41b3840a05fc0d942059e26035420c41b3832e0d14111802903663d44804912d2262035428588fd122201c415985fd224a423448784490cd611e4181830105c611f488581eb266d06ce0d98f7f22ea081406a840501ee50fc133d25d268506ce15a81b311fa091606a8f78840b3dfc06a80f711fa0b741578851242645a20d9c2b50409066e06c825d032e02a428f8d9f1daa3a3c77d92b103363bbc2158f03270608120cdc51f1b3e39f401680d904ba3b540218eff01ea066ca748f028337147c6cf80d904ba3b5412482ef24d2010c0d982e30cbe066c08c41b3ab86186475b85d3055e0c9c15d88fc81530364124824f04a209741a292690a3e367c5dc8d731c0a510c21b8431085602a477a81b302f6570c30c85e12bdd05ee32f8bef2c1a05ea0d9c40104ca30ac9b7861308c226ea054c0430d42147c6cf926901b209741a28bb9086e10c42158e050802033412481b304ca30ac9b7861308c20ba44dd82bf22da3dd4814897f015106ce1a292691772147c6cf842b086e38146b980d904ba00f40d98e4b0332570c17b41b38d42147c6cf926901b209741a28bb9086e10c4215943f1ae6510c7028401019a09240e1865f2c1a06cc0048fb91fae256c0c08245135d0026013817f135e57f4004912522d609161ba95d514f506ce7898f7929fa3dd20bdce8f1cfa3bd44f08efa82f305f477d40d984be0cac350803d0a3e2644035409fa8d2005ca994071808a1904555929b0451010e4bc823b188249a40098017004a010c2ce817b1db63d54122825d209a4b6406a809f0e8a1df4038913f01b2424489b900d0cde17b430d913481b308ec934817b00e244fc7aa89791db6091406a8c41004a010c12e92d9013e1d14076859d002605e40d982bf226a19b41754071847649a40bd824501b2198c038908b0d1e0f0a038c66300e1091611d926902f63d544bc8edb0b3a010c620801726fa14648808197048a198c12f80d504ce42441578a2711fa2b8420092b2848b44ec880913f0d824db4102c6a714b105ee4bc823b02f639f40218c41004a004c102825d1d620234a3989fb0e8a1384425824504c24c74470420592f205ec11d8e7d00864df476a82051e064e0c17f8275144e0ca423588fd01b609dc14082851dd228c45258a570b8617145f5446b880202f452b827914610ca619488fd080206649b28a56865309dc1428a31237a295a13ad35328ba09d461a88f326ba32b213aca6b237a09d217fc59d00863104012801312f2153412382bf09b63ada102c23b04be05ec4bc8ed51cfa16740218c41004a)) (q (ReplayFast.packedGroup 6 0x16ec3e78e631af625e4645430f874246941874381870237ea33bc82509550e061c08c8b0cee1c943e7867d238a37841ad8cd68cfb0e0464586770e4a212433e8d450a56398c33fc509000e525a33ec381114a322a33bc4b7241a2c2c6a282371cc50e0666b84b9096e011c1c087250f9e1f7c3f58e27004e0e9470992530ced19e625c84b715c919de1dc8de08cdf023404787588ccf4b3c90882e48b9b2f5c2e6465d80024a6232cc0571fe51076011841d248d19460ee8b688c8b09741354643880225e407d856c8c7b0c64ab2461b844615b400344d98c36184c31e861b0a3e4cb46a587110c8613640d7864508aa49a469e95bc8c8b186c917800b24d1190e218861a8c7b186c38883fd0862135230ecff71e2e3e047fa87511ff5186e6a587110d82097430d806a82f33a3c0bc8e7c8c3718fc934826d03ea08349404615822e0222007c00f12751836007868e85fb003c17e45ff801e37e22f6c00f18e9176e0078bb88baf003c3bf45d1801e241a07dc00f01f514d600785348923003c24845c7801e444a2dcc00f1b15067e007819e8b6b003c730459d801e32ea02ac00f00a916560078fce8ae7003c90a454b801e2502283c00f2a791396007953e89c3003c4e6443f801e10fa26fc00f28f1048e007812289b7003c4be44d1801e4e0225dc00f1afd125600786ee8003003c000448f801e1942246c00f148d122e0078cb288d7003c51f4455801e28ca227c00f14c5106600788dc882f003c6534105801e04121f9c00f18c50dfe00785d08693003c5114345801e1bd20e3c00f038d0d0e1a1897704f50d0e00784d10d1609ec653851516d90ca63b68411115d06e694592690026257a063cad5065206e448d80c706862b1a063c0c7264a06e448d81db140e0ca456c834510c62f8a1a2cad7264a20c4432868315aa0ccc527834524de0c6c55d43458942392456840c78372281c48d832915ae2b5456c9325018e12cc2a5952506e220bc418886506862b1c19e8683063a513c356863d0b690d0e9ce8c8e83732b5c56c9325135606e42a595b7157506e6194833303710ca656c93251592326443193e10a960ca470e806a86532b245ec859483731b4c029810126a5032e00781b9003e032a193cabb14562b5c48d8ad5159e26ac8f481cd11510bfe0de95c485f3003c3338aa085ef47e498842ef8dc22dd215fc015003e08aa123c015048d0ac619781b2853708b40fa81f3030d0a5e308860b1a5505360a680d50632387a0eec0bd03b9091e00f8fc88457347446d4227894e1b72103c25d165d07be18f84ef1c6a01941f180e6835307bc96d411fa88a003c38788850b9103ae0078ca718e20902006c223092a0a1465040078446014c12381a9005e08ac0038227001a19642dd877904ba3a4a006c007048e06a422a86590b760d6c3e991e50b1a1aa44e04007845606a4123829b24e2115474f802f04460d6c3e787d90efa1d6c3a780eb11f24ba4a348e8d256a005c5948003000e003413b8285023e228415784e51d6a081c15f918681d70d6c3e991e50faa21843ec874f0f9e1df4017822301d60a5c8f6880905623a34142827909ca3ad492180a309ee001c8c982bf040d0a6e1158e9f0352091c32c835b0f9e212c5c1824f84ba3aba115c247035208ac11280d5049d0a5e15a86a5082d093e017903106b61f643a794a100063f9c12e845503022702123c223048e08ac11292692015091e1118247044e49a474c4247844649a476c41a9a4e639ec93982271cd903b6127802281174e7c09a93b8811302247d6808b1f6e00f4193408b811603b47d8414188560a3a076c08905de3eb2045c0891f5a147c045930f05ee022e0458f831f7216ec2848e8301ba314c0138f0a811715041f185cb1f7216ec17f80ed26063a0a044c0891d06022c076c2ff25490246425877d0841022e7c1808b1f6e14a47dc85bb044e3594785408b811225e474140899f7202246228fb6811314640158fb90a22339c67488790f9e1f643e980ed0e861d3c8f28f0b01aa045437580031bca52841868007011602247d78f8d1f06469c2c382310a66072c2828f990ba63104009854d048e0afc7ca829b052e02447d981410eca4b7c3b381a90f461ee415e82f90ae6222a193cc411f310c360228dac860f0f8c180c36b07850bfe17f8fad1f720c1c7db8301188a3a0a180c00f0602014c5dc8f98860f25e474185191f720bfc7d68511080203347858b35000e576c1128f9916463e0a180c30d060e3edc180934e861b0c347db8307860e3a0c6118f98861b198c7cc43079f720bfc6228fac85ff0bfc7db8307007a4a2a183c2ff1f6e0c0611d8f9885ff0bfc74189db05ee3ee41778fb10b72100456a42ff85de019407342ef87723ebc78582ef1d06014c17bc2391f310bbe7dc82bb8a1209d6013859284cf25e4073426587c60fca122d31100d508161a58b9283bb09248d786e302d1061e1248990830b12943408159039e1f243e2876f0f8221940c28187091e123494880f50e4d071623c837e8367092418381b7138d05a61248255061a05a40f9817f0045066e4e1831102f6097a0bfc20b12a905ee12482511165056e331920e8233003c5dc824081b305f4505400f86920d0c03540098012183c007407583ba5192007c0090c1a003a00cc2451df5003e00784310012) (q (ReplayFast.packedGroup 6 0x8dc0394001800a00ac25a84b303c6059c04c817d0956209441488050faa2c0c1ad80b5032237dc0008e32813301cc0c88467016a034c01580990be633c41e68b9b042233746878c59089a342c23b835882cf001401580d3013206740b38d0b1a1e0d6c0f087ce82cf0014015802f096a12cc0b34211832201cc05a83cd08ee54020f1c0d31a0e00ac0028099084e38b458187310faa0d6c72a41e18e4a19e41c08c59197e33720cec02b0a1a001401785cf23e102d600280b515961f6c3e79195005502d6069802b000a12d42598e0719ea05f42558829016901ce25a84b3180e01cc25c819107ee2bc2039c073032212e425983f917e901ce015836b0322100c1d483c0806300c403940d3813231440c88099096a12cc2178435033a034c0f083cd08ba117c37081b50936301a0f0c191013210bc21a819d15ea034e25c84b501a60f345f9803184221b6401840d388ba034c22f419d833a01ce0c884b9096e01ca0cec4b5096e12cc60d83a918590646180802a82cf05f425588290c0900c636b8328805700c425c84b7096600ac5ff807387ea2fc2015c02b00e633b4002816703c2373a0b3c073006212e4259816703222fd41e683c0832300c401582c682cf00c401584b9096a08cc0f1819102ce0672119c02b189e026425c84b50966301c5fa8b3b02ce14741da84f90466109c9d54073806200ac04c84b9096a12dc259851b00e60ee41878c0717ea2ffc59d8167076a169c0c883891ee10c3e03982c783c606440b38237897212d40cec3f517e501ce00283b90132146c25a84b7096601cc6838cf5086210ac5658d0319fa1fb439888191052102423884a90ba61552039c3b9013210ac039817d1c5a381c5718b02806300ac0028dc3033a00c470d81e182fa01ce25c84b509662a145458775151100c670d8175033a01cc412803080e702644028b030856385a015c09900e6001404c802b086e4ba40028ddb097212cc1e083cd17ea2c941ff8bf712d216ec06a8dd509d6319a015c099005610dc6dd4073886e370a018c4b5096612aa015c031013200ac0398d1f18cd01ce04c8027008e19e43f2874301aa543c0394031805600c46ed8dd516161c9442485271baa0264089867e806300ac6ea8b0b0e4a21242938c671a52376a015c4370131001604c80311922001421b8caa800b001411b8cbd0062324404c84b50a3a542c64f924f0e621f541638ccd19be328c6d28c54800b00146588031192232e40ba830f06de00ac62a80571ab6360c0f0806a861f331c25a84b307b1001618787250f9e1f8439880311922026425a84b7085e32f4204840b09c600148f8430f806232441c086791616325c62a8b8119990b1e0188c9126fa328a11bc031192210bc04c403199a608dc6558031013212dc25992530f9e1f544028819160632f42138cc308e6026411b8cab0062494c3e78805160632f42138cc3028a31546118ca2846f02642158cbd1606201c3f58237196e0e846694237877232e204cc099198e026466982c7046e0c3c23a83b9196d0b1e1c98391058e0e8c04c8cd3061e1fe440a8099061e31544bc836d19990e8e04c8cc687230264655802b07210e4e163803107230c3c289809919a6331c4558550858f026465542379972026604c830f1c4608dc70b8e1b0d461a146e1867d0d4612cc595882910b631cc6ab8391056a097416343918d4612cc595882910b620ac433919b111908de3fc8e1a81330c3c04c850f072200bc29091f10faa20a42a88e2d07220c3c04c8393005e143c8f887d5105215443e787250fa2381c68382371c7a0db4728937d1b390e4e1878099072200bc28791f10faa20a42a888190f9e1c943e88e07046e12dc2598e3d06da39444bc83ef18f908de0008ded0c1219e41c08e5118fa08dc69b439181320c3c1c8839307460ee470386a30aa220a4415885b10ce31cc6aa858b007a109470185a31c1a31046c645a38c82336c3018d75056a363c6d8458b87220e4c1dc83a3085a33d21d1c39101320c3c1d18dff0ffe201c41385511c0d0e8e1dc8393861e02641c983911b82026418784b9096e373c35185511052216c6398d4d07462a8c13d83a9082230821d1cb1f0752104460d43939b921fe46e74391861e026425c83a50fda20a42a88dcf09720e943f688290aa21cc43ff850f1c5a10b4683802d0b4636dc25c83a50fb621543f8878b0aea097450c858b1ac209fc3cb4381897212dc99440998132376c1dc8e11011e02646ed830f097212d41d187ed0e6220a43ff8e33085a343c3448e5481330c3c289802f0132391c1c087d11cbe38441c98df70722200c7194393861e0e0472f869319a90e4625c84b50a620f341c8841117e5026618785130d1e37dc34c8e3300021f44708400188a60f341c98c1b0132134c0004699861e1ffc39887d5164d1a3e3478e5f061e2c9c349c7cf0e4a19e44bc8c868d1f00bc304830e86db12dc259864108e2205c1b64381896e12cc1c04689896a12cc5824685896a12cc4568b268cfb10b40ce460999aa173e8fe8b0a8703182466a430f9cce0e04713830f1c260f3425c84b30cfa322c6ad89791cc62fd42dd85cf17ed19f67138381061e384c1dc8de119ae03541868b9b1a890c3e2ba830f1bc2335c1d0808f0fe21f6c3a78855022a522464591c51cc50c3e1d0830f0fb6) (ReplayFast.packedGroup 6 0x9741aa4179aa8e53741d6954708c206f4598400b80161212052c1b5035a06f40f08494806313fc0df4019941e00641fb81ea8033029411e85630b6600640bc83b900621094219823b046210c410882331e1e3a547e2828f004e0d1a119d0f9219e143c0148f43231a553a108ce8b1cf23b8477e8eed1d3a177476f4179847a029464183bf1336487c2af8559044616cc11d8425046200f42188211254e54e404d85f11a5a114200cc0a5086608f41198fd7003210940bc4233814a10c48ba4179814a08f42b181e3046211fc2228f791df6459c817802706c2175407a8045081a368c406906d0eb6346412e9128814b05e4119823d014908ce11983fd0ab2157c21283b9092e0fdc1f185f3051610cc2b1823b0252119c0cb831108fe537c566832f16e238d49f5423382f208f4218823b02c506a65a287451a2d05e6218823d086606a411b8179080215642b1855f084a0a2c11e84330352078c11b829d04663bbc7478f0301ea17f46c88e7c846708fc4cd8237047a10940d4828b0ac61a8c3548ed70b9a08cc38e8dd882f305e43518e7f02fa0a3a119c23f243e10042ac85630abe1094145843303c608dc14e82332686065c627825909420cbc49f823b04620b644744259880225b211fc237080215642b1855f084a078c1dc849712da12844b74237880208da0d4c23f08620a2c118823b084a10cc2af85630ab20964351828f164a0b2c90f81a90e3a4fb4562887726024e4423f832b18ba107c15242cb880210c414584250866157c2b18559077200c424b82332686065c627825d0f4a4a7c23f41a9933600a4200820321d6400412e8dd906c203d40228f49209208cc0d4425988020b2c12c8b25127d096625384a111fa096449e42cb88022c946f3829d922a262c48784a1130a09665998c6c847f10042188237851625d207bc311032e03da119c2d3130e128c4c641eb884a10c40f592fd23821c7403542119ff63d0c87b8b01208907ae8e0870f0e3a10cc11e8401047609740cb8a53172649e494a8203122100ce01993d50bda04920f3c46507a60bfa0f1c71b07fa17320f0c3f7166106ee11e8431047e14543308ade82cb2fb4ae3415d96c629542348a50810b147404240ed89ca037c070918b0b69021600585e5010a1a34155839d003e12749a8825e810b02146cf80e6810b002c0b281bb0d7e1794005925b0e1a460424e82e9053a0bb436d86d90dee02140d581ad09ca0f8c0f381af0392018c11d81e301da07840ae82510a0a0e3c23f41e38016496c38681f305d90576176823b2a160ba414e91810bca17cc07681e106f609440ae8505071e50144bf8a8b099e20cc417886f0fe6290c0988647152628ec368921c8377002c92d85e5073a069e24e806a82cb002c12f40858bca021424e80bd034d0216005925b00d5002e35a816504b2002c06c82cf05a20b2c0f180850bca468c35b86b5042207ac200960d09c2501419882ab003a14d459081bb09ca047486c4211810a0cc4411955a8017179428e91f90016021497492692ab5078e04291cf066248a2042c43104b20f04042862d0cc2199463d40858d6e021412c85e52a1a18dc451861701b2165445e40cb941e07fa042c51d03d60f0c1e086b70d6a179412c8233010a2a048fc91e70806134c19880ca810b17940f583c12346109c042821103c6007c1989532842317940f583c10d6a1adc12c8233046e0f0c06c8d0105960cc4187840309a60842187c2ab18ae1b2428142598662349a108cbaf019507ae2f28331054e096406c81eb0a360974108889e83d7179419882a704b20364167851b0d6e1ad4680830f00c62ebc065833503d5096618785e506620aac00f8d1b04b107ae26c81ea861f1794198851b0d6e1ad48f380d9054e18d48f38a810b920c062b59301077209745cf42c79d4e436a12cc51b0b4e31341df84d9080508de35b86b518e20b3c2ca891e8467169c1d58d0084230eac31841e38bca34bc626851b0b4d078656e853f04b21412000c0010ee506760008e6483230004a2f40cf8002033a0b3c0010ec90486000884081b31adc35a834480c7496424189a31846147406c812117d20cdc01c9495085e097c671809b0b0e0edc69792ed26de46148c18bbb0a7e018c8e9895881b3268c628925881a7015c12040b58e1a1a1a04cc3b10dd9016e7b285bb1ecd00c6018805b12f2307450785191a21016e29885c30b8a16cc28b8433238a4bec11191c325320d64530805b007e006c222845308ae10c41a2940725024d4404c80d301b202d40478575022a1d143a7884b10be059c6398cd904c6408a0b3c88b20c503662d980d91ede3c6479386a304c62c6a06cc481074e215457d8f1f1e56098c04a40d381a639bc48b92d71ce9034e05a8ef11d0e3aac28786a3005a036205ac575090246d41d391e28133114c60e8f431d8a026483089272041026601380d50132553c07a850f051d0266013835f01aa553c6d1850f20dd01ce28a84550a0900c62e185c523860d6422b834508a64a6400d803f00b629842988d6707fa00c42d983e30782145c219843125f6501c8e9822326a201cc60e8c5727fd01ce03986a3051e45247af9059005a0d8407a817d035101ce7708f5b2026249c82940318a620ee42758b9b080e06c2015c5151359001611892ba800301cc00080310322))))) (q (q (q (ReplayFast.packedGroup 6 0x2a346a98b0110a63e2c3ca825d05220c7c7cc409f9f4e3e7c2e0806501ba172c14c40599ad200642b7404382ce383a012c043044600946be8d091a260cac04f4025804a088c021800700b204f40a583350e3231c41958c94829700940218007044604f42d5871918e213cc02c83a923424b3c4448d4324c504f61118043000e009402c8719195a014c10f821b0026007400885af25fa290409e83b90752148c0cf413d86aa0c441034043804a1c648e180430ff62eea021c043001902fe74082251f0101ce327859500e5010e012822300a602fc0f28ddc806348b41aa81af0c89009638c8223037e54ec01280070b924b5410d859f06ca35f2012c1bf0446014c01281b9004a06fc38c922d035e06d497f4025837e157411182df038206fc38c80250b4a07aa012c719195a195c33682df037e1574200953b0b66088c029823324d231040218013002a005c01295c125320f0c2e183f30f3a2ccc9a8825f029604f40188a650ae253e40ff88ff1f0907fe1118a9d03fe09dca5988ec84671574111924283ff26dc51c811715d107869d49454837f078416f8719195a088c0ff8007037e5254008934a837f088c0f081ff000e1c640298211037e0cd41a782df259e4e7465682191a82100c11989ff151a2ea46078b89046f30dc60b42338446014c71882851ec2112c08b88ec837f49a438c81bf078508665b08285126d084616f866683ff07841119269257e198c9be844283d709b412e8bea83c3088c38c8deb245a0d540d7825d03c215e428c87fb23ba00320f0c007001a46bc93585370b520d920dfd25d06ae0794201419b9bd64bbc201417b989e1dc20bcd15b0d4a4572099c0190b9504464cb848a81ef2b3c036896a81a7143c2a7884d23ca2bea065c5c10b7e3dea052c401014a1464aae40a58222034c33680cb014a25e40668133217e3b2c7a4851101ee086486a413381a619b405281331e6e0f0407bc3f901a61b8c374840105f203dc3fd82468267044428783f90db6034c3368deb0196029437186e912f2100406681331d7a009c1e082f90c7e42e46e5819b0d46429c409833902f640f2099c111019a00bc0998de50e9e1f641ad4133805e044428780cd27320fe4069866d0a5a25e4200808701ee19bc75f8581113a16c47fa8261044a4d24a7990c081ef04441fc86db01a619b46f5897901961b8c374840109260be46e5819b01ee372c20080cd113a092419c8ebb061a3fc2088c3f90db6034c3368deb0196029437186e912f2100406690bd21fe3d1c2898111010e023c04690d3208e124c17c82491b960ce44e190b282233b247a38b35217903de3fd8da081a710044bc80cb29a203ec44d40cb8802056c1ff86db019616a46f5811081971004907852d06c9029629684011de6032c1b285a908020ffc45a80a51de5032e1dc84011de622d4a1280cb07fe0442065c5170dd21b6c2008ef312f222d407d86730c7e14b46b9883f019606bc219946508ce50941ff83e30b5e1fec135819b04ba022406990af133a045c07b8203155103de71a8a7a81a71bcc85740cb88023bcc4bc88b507fe229c052d4250221025e29c838f053e008a028c05107c1017e0fa940508ce006405289a10b960fdc04b871d09b6017c0ff4097814a00642e583f714c2032c04b815e8197006420080d30b6d025e04b94050826032c38780a508b6104400c85cb07ee298423389a103860ba4a7592292b6a38ac39584cd27dd0296a0284670032508405282e90e3a5114a9a81fe814b07cc00c8467280a5364a22845d2a86118c209801b035a479c9128cfb0221025e01e851f280a119c00c8401288a26842e5829f07ee0ee45bb8097014a104c8f386cf01ee14145cf813315fa298412082e904a20aaca754133a80a119c129954281ef006428f940508ce51142e583f716ee025c052841303fe10ac1dc803d01ee139c4ea822d280a119c65a862f04ba1aba07bc4010032147ca028467288a172c1fb8b77012e029420991e70d9e083c39b81ff0dee10144d0832907c60a7c01e838f14c216dc0118cb505d253ac149922922fe0c44197834d0bf61f1c3d182b7022e3e4c40e40a5887a224caa340978032172c1dc83f7288a00f4216846108ba551c0d681bd0272027453084f91982097404b837e8033158c00c855901ee04cc507803d085a160ca0280a5077205e2052c01901ee08c42b1855f0266283c11d81bf073e15642168583280a0efc05285c508c24a7c12e835500d506fe2c19405085a00f422e8e5d0ba21b8437483b3283105e690f81788267006411885b30446283c8e2823b026609744f14137975e4942099c5b328f63d047fc90f11602410a07bc1370032283c8e28133145a08c411d85630b9a1c7438784010b66088c07b8f411ff243c48568b0123e504de50783790ac604cc2e6871d243e078c5eb8019280a0a7c11581108267283c2af85590ac62f5c2e28019037e10f423583b906f20fdc0f0823b18ae33142788231026e04cc9d9842283c307840df91c5047600648768019087a484ca3d8f4121e641fc7d1835d21e107862af85590802158c5eb85c5003206fc21e846b0a0a4a048e2837907c6078ca0283b1082a08ac11d8231124a32d40f0811106aa0cac4738129231907860cb8333022106fe2e2856317ae11542af85590c1a265418086be836b) (ReplayFast.packedGroup 6 0x24409f8ff881af43c47a080471d8600d439681f912f204cc11790ef1ff207b429480d701a642da06bc0471d860ee404f90cd086e10b487690f3081e438a069c0d701a643b206bc0471d8625e436a40d3805e494ca7c87d30aee4794821858d04ba1aa485640b3a1b23d040238ec301a6532c08e854521e243640238ec30166532c08e88f121de170406b885d1a1a1634866869b07520dd487640d7878a036c3a687351002000c1d283f1219a0ea487684c709462f845b781ef1429034e86c80b321de17040a58f408167011c761872d047a4c3a023d0f11e820194a3d8047216e02cc821825d215a034c001818121d9034e013880e8167009c06990ef098a52842d9874510961fec5c18ff8808f034c8778047218a14c4032947b1e82009c93482311ff202cc12e8bfd208502ce39681392612006485692b7037e43641338e410b7e258c4e4404780ca035c821825d13c6035c821825d215a011c032947b1e82009c06990ef0e5a16cc2df90d9037e42dcaed8223016655620dfcf41077243b486681810aea345c3a2874f0fb6217c637880921c610ac87940d780ca51ec7a080d321de15dc04680d724d2088c118871f1ff1035e7a08d23216d034e06990d90a8201947a080d70b960992069c1bf216e3d041dc81c1004e43b486690f3086e10ac03980d321c507062858027077243342c990f0837f311487841b997220a9a0dac93311dd06360c5818d038d06a627c84f50271067e9d681388283105c09c413d83be4ab209cc56b0032159208dc401097e4acc24e410ba986122a079c66d0183169438a8e010032155c2ae80c10ebe03cc3168a810f3a39ac2c292ff247e30ec75140c19c02155c00c85a507e6030416f85eb0b0a4df408d40c19c0216941f986570f3a141c00c8715018230bc2c28a6524d24a8c21f40c19c0216941f9810b0426360c08d858525fe06dc0d780c12405046e70085a50cc61c54532846b0879042e700801905c903ce700855d0aae00642d285eb0b3a35bc126942881df118422e81392531025e04f803700e647140cb85cb077e1cbc12f809b0b0e03bc86f90dd117616ec55684d926de57dc3608d43123e2a9421881130a7e025c90b90d881df47142e580f301de30c454640f38d82080c54840efa38a172c079825f077e03bc76380db155a24343698a7f0642295a077c0370136147c21585870862012c8e285cb00ca13649b78a5d2bee350c307891f152e044c29f838d0646482c928837b07ae008ca4c80ef253a2c240e4802d1d8e036c4dd8a9f14d2188c9ca40f39e8e3d142dd8a8c813f01cc04f804d086210ac1dc91c5021600b407991c50236433c86885090b7604f4a44858d11321aa412e90a8827b471486888570e5249a408982231aa63fd208dc073005a47142158575023643d428485bb2912553c42a885d019a212c3be874d254a345c7fd872f08420974822411b8aea00b40be8e25023603d40d4411ba912439a085cf431e763d1c79f8f411e8a15d4240948910aa1f6c1d39541088a111c1e295011e7103ce7a390d321d243dc069c0f501e5027e2f983b9009a01cc0698f4721a600b404f90f702fa345c3a58861238a109487d90f119b6421408585ef24d213c4154822f1249034e0268073013e143c0698f43219e00b42ba91c5084a43d491185bb2912553c42b80cd0e524a94003940b1ff5034e08d8f3b01a61d3c42f8afb0b76471486840d3911e03348e28425254a434492080071fea16ec29480d282371a8c28791b310ba216c42b874d10c21ca408d817d005a345a08dc6a30a1e47142128f451e8216ec69d8340813f01cc04f8f3f21d243948ed91cd2195027e03980f5013e43dc7a390d3005a03ce0be81a8813f01cc8e2850f013e43d47a190cf0b7600b4aa780cd254a1fd47fd409f8a1e1754351809f1e7646cc405837c813f1a8c28780f5005a05f4505894d013e2d14854825d207d027e3a288551a2e2bec2dd90d0809b0134765807321f243fc8e283b91e9243f486a802d02fa15d468b874f10be5222026d0f900e63d2468a83b921aa013403990f91e9205f487f857500521d143a587db0eae31bc875842521e6051408d80f3013e2142026c07321f23d240be90ff0aea00a485a86c10406065c02687450fb631bc875842521e605144d240bf81ea15f204fd229065e2662039cf091f4a027c7cf80731f520ee47ce808f0aea02fc8e28e81022a1d143a787db10be31bc44581411f4102fe04f8f9f07723e747d48fa7033e142413a8e8080e73e6c7d4813d044601cc7d38c4500a63a02039cf9b1f523c24039885d0fae0d6a039c5191f5204f411183c11f4a027c7cf930f0a32088c05f8d110ff614cc38a85b30b8601cc57d828e827b3e6c7d485111e1204f474080d51b5e576a09ec1b91f523c2404f8f9f0a82311474081b500a5027e78483e3027a027c7408307238a3e6a04fc09f1f4e0f8c13380d71f5216fc1838f9b07c649a40998970813f0f8c2a0809e837325e47d341b58446067c7cd802f1f523e9c1178c811f01067e7d38fa90a120ee47ce8fa50aea014c111822f1f0216eca44852910aa215c3ed872918de153c7d0842b084a0a3c3208fa2827b027c74089db1f4e3e7c2e0813d0b963c240a5c0db12e104f604f8e811f4e3ea42848053080203347cf85c11e1208bc4788f8116c2)) (q (ReplayFast.packedGroup 6 0xa46203852f0352310400a801918c214642e2825f0282096c18182ed06ae395c17540f38032169407982ab0b8a14645178290855733e4079801905d90a465f582ec851b1ad40a040f581ea12045a2867680674fe4019407f95fa1e9201ac065006a22940298239177a4bbc52e828d02020d4c725937106aa01fc8eb81ab035a1b6436b805700220d9c3b880b308fe2314909830b0d5e2d8c14e88e528c6080c5a0428d851a0d2c4bc88a500a608e412e82ab000e00d48248577052201fc02b90011e924324046871e852316ec1a580cd05221e3c04890008557001c8198f7d20e6098c5c1808d0aee1e1c38f8791228a0a2402b80cd23d50a767b18af704fe2e5a09bd3a5049604da146c053047243fa0b9cbc100d50206200808112f6045c0b941bf880227c453f811716ad06360c68010819714e49578617037e032c1fc8d67072a2984009824103f1032e36c960d016601f6763805f880246b2014c05f0a3e3d146cf8e7b0d423c6c9348223086210942198f7d1eee3dac78880291ef6143c351807d1e9e097479482631e0a382c7ae885f07721e547b280dd01960a3202fc05f0a3e00f47b98f451b3e39ec350926904463dec155806b05ba0b8c3a980d7196a0abc7b59585028a40ac78880cb090e3d947bb8f2f0772100c7ae83c505390abe215842d24263882155cf731e3601141308baf048e0aa44d98f57240a4b7422387831ed61d0421689cf1e210aa6376804b053e104c97b429d98b6550202fcf731e8a49a42c1805f05c63804035429983ae132c91b863c81b348bc06c428f8aee522404888548517198402c88930a5e14b406c401f803e480213cc13324d109d665285c684df5044059420b8046082c46d426589c202da08ec3190239096634a923c849f0c946d942338dae0bba0bfc01302fd06560ea8c02802f005c427417582ea06520a8c1e52669030e1f194550752030c1bb83ba81870ea45a58a2901860de41de40f7ab22183c54c402fa4ba4bbc56b80f701ae09940a8802f066a2b6406385fd08ee0c9a0a8c351195903de19a83330ea608ca017c05301ae15b407b8275049e014c2338ef924d2096473d8eff1db2098440f802f191a1de44d38ab502fa16f40a840f78ada09e412e926904de03dc89c8f77189241aa137d13d1ef60cb483840f781ae03dc19a833304ca119c18892a908962f94351864910da1e8415e811711da09bc07bc9ab15ae0a2c14781d301ed0a3e06b891a8517035c503826515a62d742fe833515b109e606b8279123609e413f8ad481ef035c56a8ad70e02099419a833315b247a423b85fd1a7e03da13cc0d704c2003213ac56d00a6097493482591cf63bfc7578ed904f221d2137c28513fd099606b809684b309749348e7b1dfe3abc3c28ed884a7035c6f540479d6605140234001800220ea128c5810b0a0fca11fc0f31c0107ae60b897504fe2c6a0aecaa727d623dc0ae81ea8467218ca8e422f87f254e2112c47925a5087e124806a8437086c00e865884373a1409e93f8840f0cac19a8aa683bb035c103821b03b9081e06b8a7708022a341418a2a83bb29dc0ee825d045a36820eec401151a1e6c53e87c70f4602f40ee8a6f0bb607d411682070be64dfc5268baf1c0a0ae42f2829529c6297a10dc3110ca108661a292750b3a19ca108d40508fe02ca0ffc8b9217d07be06b8a0483270d248c880e2831f224c0df41018da6035e0f2855303fe0ffc10381991ae6484405d80b90432035c1ab8ceb0dae19a41758101000e087416493be8203154c0ff82071ae648440cc80b904320ffc06b8ceb03ca1f3408088630326547206bc2071ae648440cc80b9043202ec0ff83e30f9a0794200832b06a20ccc0c780d703de357416f861b0211063e27c8569043a087a06bc33306a20cac10381990176484470281ff07c61f3420080d70422063c95f821e831f0f8c103821106660cac93487cd0212001c9518ab081af49a406b82eb031e086c933821f043a09bc27994ef2486110a10fc0070211086e27d84f7043a538a10cc7cd08020b8c2ed95c3187e499c2f0857306a257ba103c48900a507fe573823901cd07be17e80bd0b8d07b62008c0e83d7277c5d695b717550576261924b27fd04760ab93ce81af10045c8864325ce138492d40b797224b9a04bc219157501461f185cb28a900de4e281ef238a014433a8437006d014601b8437238a4d643608203183100de04f90ab114a00dc8e285cb023a4ea4a6591892b79013e1ed8ce507bd00de0278097006e0ee41fc805100fd013e04b83c50dd21b6c1e883cf22060ddc2d383f50ba602dc35d91c5114a2714a7f804f01ae04a48948f4d220e443480285090a4e15d41d281ed26ad035e8c2819708661dc4059404f8ba6440c8968f4f221e449c88490070aea0e940f6852b009e1fa439a87dd0eee0e1c2878445225e10c421b80d72246065c538815c812f27140f58437012d07ae4e281eb03df10cc04b41eba38a172c4e291c526b219d46188c148383532c634411d823a51520ddc1bb275d06fe28a813880a3015c028414b9696366a09fc5310271035e03990b1055e570c84140d392e630541438bd08167034c06b80b281a7011c76189791e821b5487790f1027e410c12e90f101ae011c76180d3216e027c21b86c10406305a09fc509008e3b0c39691ef10aa) (q (ReplayFast.packedGroup 6 0xd5491986d900fd013e28f8d9f0166014c025806527f247ac0bf8057009e56f2032c053238a147c6cf800b0cea01e40e0807c80af47142e5404fa38a172c02793a9238a147c6cf800b0cea00f4919940514ba2ef43b8845f2572536436c86e9085a04a46f58ff302de436a027d3a9238a147c6cf800b0cea00f402b8afd246650142a98caf082a1492025d1c50a3e367c00580650cea097401e9233009631ac478819715fa10b422f8210809700f48e2851f1b3e002c0328675009e0efc2168a11163a161ca65804b0421013e12e800b0d82471428f8d9f0b96013a032c25d238a172c005851f1b3e10cc0cb86c1009f080c3978ec71559002e0058065085610c4027851f1b3e00f4919821108be11840658afc809f002c032842b0862147c6cf803d0c32177c91984610421002e0058113086e10c430991c5009e3014035404f84ba065c5c980368017147c6cf8437085600f40278afd140a002a027d1c50a3e367c21b842b00ca4c3c2e58bbd086201eca1281c5283a06bc02781e121b20b1c6e2407b8a3e367c215806514ba10c461f85d1280a02ca032c43127521f9c26a84d718d60fb436b81ab2b860a2c4ec830a80933cf48e2851f011a4104163930f04ba04cc0cb91d11d8e295a01ad0df0e9e217c3a58861238a4374870850b21b61a8c6399041291213b4303825d23a1008e06f8023114a09ac035804908ce021c4bc80530046176c33a83ff280a0fe40328cb504be0cac50980348093014c04385db010e01244bc80df00a6008c93591af05a100d606f80e100a601ec5de837f013e01cc011808712f210040ff88a5006a475415987cf2106421481b80911fd5019662b805300f233148f0813b1cd203b2024c3ff00921c14032812b024e2f344fe8a8b09de2d7a093c3ff009204ac0a1827104221c1402983f907c60194267883b0f9604f499893dd024e13948c58b6924fe4e1209ec9eb139656344cc412b87fe09c402482110e0a014c1fc807900f603841f1806302564f4c95684e5157249fc087812727d6377c8b7404984e20fe41ff802307c601946e993bd177a04f40248bf5150a27dc5fd814916b504f657489b7162a2c6c0a48a38809309c41ff8dd3177a0f8c070835306560414024840109822d82082cb5318210126070827106a60cac6e983f907fe01249f5927f04210126070827106a60cac5de8dd307c6012450189df1396492c4cc404984a61b64070827106a60cac5de80531ba6008c03d83e300ca01241f281f1105e1fcca23839b020a2a9c5bd924b167104163918bde8047008c02980e101be04148c8824b00d6038406b813c8047021c06f80e1047209c40118bbd097610f2011c2710046014c06f80e100d6092c0c9809e84e3014c04385da8473014c04385db00460ee41cc809e827b09741a940559a5601aa011c02304ba0404035402380a6021c0fa83f907fe01e403d80df01c209341258d2b0046064c02a8105083e26fc09e85f10dd2132421f413d810e037c4bc86e10dc609c455b86710421021e45282d305960a34029807900f6499c2f185e1248e4b241ff80df00a601ec12e807905960b4c93385e30bc2491c28e85df0472570c61f82d511260a3407082ef05f210d409e82fd1d36021c094805304720a3487b80cd1e86307c85c42fd895a0f0217cc45d08c212b404e42ef88fe175c53642d380a6037c71482d1a84a01aa165c0530c1e185c06f8d3d0f9a01aa157c4010e650a3628d8d9f086e027a145c339055d09965468905050e29da0edc2492391030e061812883a3391413640b78e321c4c05b41cd80b2063c05941bb8c32270c2f0830a831f063c331829104764ce20c7c66304ca198c28a801905da0d44146818e836b274408b8a6682df24e41f381cd036901660dd801902de016433081a908620f0c1e083f5076e0d0c05b416f80b2109c218816f07860f04551828b04bd067e5e783e912b901662a084670cc2067c0dd80191b2a10c402c8533086a0b2c16881d1181e2fd44b7827f057a2c520e8c5f303b625a45dd806b2aee24140e882d30f02259443983e3106e2cfc443896c85a7188430f8947114625aa0edc5f303b60b4c5fb82bd00d655dc54682ef0c42187c5c488a318010bbe3c0896510e60f8c41b8b3f110e3022169c5f32ace2792168cbf9182a25cc15e94cc859706ec00c819f08620f1472141e9837a4eac23f41bb8376198428a84310ada3444330828b0521067e0cf8401275d067e2008d9512f2198428a80e700b25574145819f07f23814299825f0862109c1e081f314f212c4a9c41cd822e01ca056c295251e472a021c157067a01b437c81cd0c3e04bc2368e3914e62f0c0f480430eba151c2a485f5015a02c43d98191070615ec99d411d82ae073c18f812d052a0b141a686c50d8e36f408e42bd841a2eea157c9c3006d0aae1928614827f145c09f40e986620c22005c10103ca002c074421f8b5253442d6836480b738c406a805a809321fc31d821f08fe111460980d70202094c18886d7177a0cac5488bad16ca012408b8c0d00e6004458e80390839094614d8ab8843f035c05940f381e638da0b2c5970e0e20d2079c165187900566208015003203cc28c926926fa0a4433687150aae097c128825b14ca08cc10f83570356310caf7429180320bb407982910a3200645b391e710ed) (ReplayFast.packedGroup 6 0x5c1dc83f907fe008c2008c0f17ea2e1c384859700764c240248c1317fe189402287c314fa12444ad4045832204845d386812626301a01dc01707fe1004607837706f2011c05983b9280a0274141894300aa2b4a00bc047016600141dc83ff00460f8c0668037009611bc1bc8377008a50140278b8b002e027460c92091286089c2fd81df27a609d40e38cb50c3200ec5d58b6b031610f2022c3ff006e008c1f18049008a372c035404b806e011c0259309009f02cc1dc83ff07c6501402f837906ee005c2418cb5024a17ec18f80731536128c0be8f3b1e4209f404a404b806e011c05983b907fe008c1f1837906ee012c02480172412280c1138d4f0bf5012e05980370e1600141fc83ff00460f8c020804503be4f4c6e5831715361a7c20089ff13ae27e44e589df0b324dea024c04707720fe420083791ea602747b48bef085619d46b794d11302162441e4037808e02cc1dc83ff00461cdc25e89eb0c560de4984809d17de1db42168b71006d011e05983ff004600d40238737097a27ac1bc93091ae6381424888d117de29ec20291b6808f00d403583ff017a008c6a78e0507f20f8c1bc8377049a092c02286ed055229842314045816608446e29309044e010201dc0b3085a10ac156804d00e64a140a2804706ba3b1201ac03500d500dea548072806b0ffc0f68bcd004602f407181c91ae60ffc6a7824307722a2c124899f174e4c1c18a8923180d009e011849080131fec0b940059a7600d431d83ff0802002406b8dd3000a15b406390fa800b00241a580d7019a3d1c0118ec9004e0ee4869808f01461d1c3c8828907f210040cd86d91c0a040401a863b07fe00ec0248005027e1dc43d2825d0bed002601a863b07720fe41ff8023008a0024027813f0a5e012c07d8ec921a63d1c0138037086610b405980ef280900de87b8f47019a01cc01b817d016605ec2fd404b831e00ea004c0450772008c0048049806a0ee401180cd01f609bc76490d31e8e0e640138036808b00d431d83ff00460f8c2008863008a031ca158d7300c6259c034806a808b100401a863b0ada0bb487d4035a4d20ee401180350013002401dc4370446033476490d31e8e43dc039808f004e05f4050874b0e8e1d5c39d8431016651245ac806e806b0ee401180cd01f63b248698f47004e00d40598433006f023c87b807302fa02843a287db100a109405f90e8806b008c07d8ec91e8e0ee4869808f21fe088c1fc80cd006a43ec7648223080203343fd8fff022a01146144035804e142c03884491ffe29848634033a64e2f0200fc01f078600d42198037006600ec0249114807700cc21b8050806f00cc21b8051223500ce01b80b3086e1b0401b80330076492433a8ad70016090201dc037086e00ec8e2842d00b62b6402e87e70096010202ec2670042264a02dc5170c7604fc0d490d7218617444ee4037886e00cc934842d006e01440059269086e03ec12b82790d8225d402d8c16806f00dc88d911920064454888850f0d46175411d911b1d9a1b0c88b8601045101468fb817880671a8421b80510076002c28f81f9046219d407380331dd616844b94033886e00ec028851f03f208c433a800b01ce00cc6418972806702cc005842d00661a9c024c6a3223100ce8558f3d21ae00840c085d500061d2c43088eb112a437200fc3c3006a00cc21b86a1086610b4028801f22b2453c2ea825d0091014631d805080af437c76090dd21862d2479e401f803e18ec23386a1086e014692480058a2e001200fc6a1003e0184216843708ce00ec028867501164a641d683dc80a3007c29e8061085a10dc233803b07ba0e5c1ca83d51b563064957829f1d09007e216843708ce00ec44a867515ae007c26e84e915de034a00fc4672842501400f845d08be1b6437086e900ba08ac110404f8a2e04e2019c0350786013c21b803300160974216805100ae3b9c014915f20ba2e0c04687890e9a045202bc00b00ae0a3c8b08ee905ce01c47b34057a0be3c9475480d500e1014680d901f202a40747f286410baa37c480c404f878600cc005825d0866455480b91571dc628b44ab905a809345648a991571be2416a019c04904ce00cc12e804e8097156ca68804a809f10dc76090df1e7a438486d90410042143c013933c809704d41c540498076310201acd3b078500b601c92a08017147c6cf804f009200f4029800b238a49ac4c48433006a01d410d8a95005900d628f804f0096012400591c51b3e49ac4c488a500a602d423e8035284a01e40164035809e147c2198049001647146cf926b13124d0402980b500a20c4423e842508ce376401a80731d8e06fc1ba8dfd16e500d628f8d9f009e012400591c524d6262423e803480a3147c6cf8037032e36145c94049a38a172c02b88a5009601246d0806a8093014c02b804b18d24fe40bf806a806b013c452851f0866012c6cf91c500e600b4028827301e64d34032817d1e2e3c841478f46805b147c02784331b3e01cc00582c700923cf401a802d014d015e02788a50a3e10cc2128d9f007a4ea402b946d19c21b4c292855308fe043419589251425015e02b83be80f3030c87a8065a1ee3fec147904480af013c8eb803d0a3e367c9d480570656229402581d1177a297421291c5246611fc03f8afd124a3a6c04c83ab03c20a74763956e80af)))) (q (q (ReplayFast.packedGroup 6 0x8c004800309e600cc0fa85190022097c00b802b0672003c1fc803b00360104164821d1ab205b2020c02b002e0ffc1f180488077005c015825f06720ffc1f183b7239201dc02440298046005c2ff80050056097c19c831107fe0f8c1088e2b08ce0fe45aa83b7163a01cc24f8e3500790046001803303ea13dc27980231c0a005c00283ff045e00a42ff821108221104a1f846503ce0044a4c8b9b23320f340724029845e090c0018519006600ac00b83ff07c600ec34b93412ad252644e18467006a267c0ee8c9d1c6a3bdc014403b84ba08bc0018519006607d40118d731c0a00ac00b800507fe0f8c24d80371926270c914803b155e2cbc2688e2a8077005c011826924d60b6c00740338a3a000e00480230056005c200803309f600ec04d822f00060104022804b08a2013419c94991386127410b854d009f2cbc023404d804635cc01580170099012e01580231c0a005c1ff83e305b214cc12e8b93165e2aba022c02b09f61864117809b002e197c17281a70a6e085490d825a808313ec01586190012008c6b98e05002e34ac022804a800700ec117809b006613ec00480231ae638140158017000634ac020804b84b611440264003807608bc04d80330012008c6b9802b002e000c007804b05920854027404b8046005c019803b013608bc00185ff00560ffc1f192190cda0122001c4fb0012008c6b9802b002e012c2288003093a013e12d804d8d2e276459b4003800a005c0158023019a14cc29b92cf26460ce44e192430e5e000a025c0090046381400b840129ca0b64a85821504b60bec397897a8093001c557404585c246aa020c0fb235500ee01984fb05ee00da019c009004635cc01580170a0a00cc2f188b7045e447412f4033801214140118d730056005c0029227045e097c19c8691271e542c2204009804600ac00b83ff080213d400480330b2a1c8432f866b01f64862019c0050781002600283c109fe00cc34a80231ae62ecc9c6872b00560ffc20080170b2a1c842bf800507f20ebc004848f0876286c0a995088013110c00484408067008c01580170066097c248833880670014a04402b802e01ac01d80410c1618440158017052e0bdc8fc803305c9010600b802b05da00ec30b860f00a900ae01d802b002e010430b80450dd21b8436c800507fe0f0410886370c66196ca1b806a808b011401580170082120c01d80230802185c06c922f02364c8c0238b69165d011e56a896717b90116020802b090600ec00b83ff010201cc21a842f163a00e405994dd06e50106309803a805700ec309804100760ffc2008045005607340238770808b0104011803b000a0ffc1208211008a2e6c1e04045808e506c022404780463812022c0231c0a118a020c03b0bbe005c28e8054807b557c5a8403b80760974360403b8c7e4c4401bc01700d500a65e980178202079401180e31c0a00a40f783ff07c6035c6f58dd30db22ef419580170ee204240f99209117e02ca00bcbbd1ba607940118e051ae61064014801707fe0f8c5308241021100a600b80070446079401180d70202094c36c8e051ae648440a882d70b7213cc27d832b123a07e200bc1ef080215b428c840104a604e405b853107fe094c36c80231c0a079407180d7177a07cc90488bf000a38aa004c4792a11000e8588ebb1e6a429c7398002800b005c1dc8399002e0fe41ff8023080210c401b80050336281401e8e050db21e94530811924d100160118e05006e005c21884250a3e00141dc83ff019a01cc026850f001211fc01d8029008a1a6c360825d008100ee0d4813f2755002600b803708621004023803b001200a2023c0a524d500ee05a92688053005c21283b9004635cc24c8491007600dc2188467000a0ffc1f18401019a01cc026804506ea29ec2dd8e350052439c15a8d92808b43d47a190cf05763b1201ec0231ae600dc00b84250a3e0fe41ff81e5140a066432e81a903d100ee1dc8017084a00dc002803b0b76011c052807300461244702851f07fe49a401e804504b2042c264813f0f49011e039934d0052434487a80f521cd01161ff8401014a1fec5e08df3008a57f408b82ae808b374c50281b4808322642c7885d0e9a223c7908f3f1e0a3cea01ec3ff000a005c01b803b0b7610941dc802300e610c402684910a3e00f42008a5511821cbc9a691db04ba02943fd93111b9a18745758b3d04c608043ac840f208900ee01b83ff004610042488b7300e500de9348017004610c407d4035940626644f5822713f9005e1bc80171882005c35080350852035c0354035802e035c1768023002e00dc01d803506ee035c07d85f3086e063c6b98e05092201041168045010a070a022c3111c9e06ea020c02307720014023801701ae0ffc6b98fe1093200ec8e783e30802012402280408093012450689ef143a187ca5a40499c6a27b409889f2808b011408b8d46808f3f447868fc305763a22022d557022e1762020ca8b150e4c34547403b81ae0ba201bc017006a035c1ff815e806b035c011842b0bfd005e1fc83ff00461004059801703ca066c50280e30db2501405c80bb053e4e5a00bc0b307f20ffc01183e3002e315c0a99421097a4c24020803707fe02cc1fc801718ae508401a804500d500de11384911b89005e01b801707fe00ec4fe4045843e4c4201dc1d50676) (ReplayFast.packedGroup 6 0x9c2cb833f01e24a0c5d2403ba4ba0ccc01b8d4b003600cc9418b84806f081c92e402b8052005c007800112de2e1c6088ba7006e00aa014c017001e0004aaa8d6312de2e1c0148a8b025a00cc5d34013802e000401880132aaa2d7a00bc00110d20b74977801680634eec014d39d002d004e0008b5f001e00040048b5b126e2d845a18b63006e2ce40588d4b03a6165c3808a4d16ca055c341819c801f0004ac289fd10d24e74aaa80131395000600484c3080651540008029001e21a49ce803113fe28044eb89df279a0a545018063066a266418c8c3103724222018c029001e4e7443480010012130ca2a803100762e2c5c4894708de394c41988310ec248d401f8b8d00c6053452f403f9ca620c4432883310de11bc18d85fd204a16ec5ae403b8012130ca2a80010052003c434939d0062100c096909b052a25cc0198a8f00c60ccc5de8cad27fe1b6c8c7831b11b2422401695768067045c18c80ce80632eac84d8b7a80530004004864b13964e740eb8029067e04b45ad893716c22d0c5b180b107ca165c3838621106620bc3d6812102ce0bc49e4402990d22ce2000c02913960b8c6c2941d0392358c00484c328aa003c704832b16b624dc5a18a4d10d22d940588157167200041b8402985c636146b18e09065600a44ff88ed13be26644fa8a028053003c43482e31b0a0cac7048d630012130ca2a84030052297c5468a8514de2a442cb8707052a1a0c9bd907d14262a1a014c00f0012130ca2a8403022e0b8c6c2941d035e06b438c8073031a4f547148225136600c444a80568013003c936939b001200a4aaa88f51c1225bc5af89fd093e2e1c5d38a8b129604b406740298012003c97e8243177607ec9cd926d006e00cc5af8b3913962d0c5b18a4d1a96504c5b280290f5500ce0198012806f018c5df93ea806753144b78b87174e3044015c1771515009e5c681771759004e4fe8a011a964fa2004c00f25fa090c5dd81fb273649b4261801300122c5c013825d1c95004e26189c911ee23d470483c68013003c97e8243177607ec9cd926d002600244a38953025a33fc14a8973058223d470487ab120a25d4014c7b526750026007926d27362eec0fd801309860fac0048027845a29745de815c8013003c936939b177607ec00992fd049a0af42d780c911ea0b8c704800910661eb40138b8d14be27d45bd40278e3204b45ed8a75284e0a5410c847917490026261925713ca04a4233836514520022009c97117122ea4096829505821ebc3b18013182a23d470482371519004e6329392801f5614325802703d6018c52e8d4b1c12004c16e8017005230544b88b89005605dc2f98c25001d00a60148947284625ca014c27f07d6476458c40278c96561434d8027002e55545df925d25de004c188832b05ba045c007801b019e04b4579827f1711009e325958500520b74171802706662a0c2fe802b00662bcc13f8946806711bc2fe86fd03ae3b94a6d402b92e22e2484d80dd28c5009e261869b0c96561400995b7004d00a637e958503ae130c34d864b177a004c08b95b7094e009c6c2832b001e2e5492581a509fa0a4c2df8d091711009ea9693c68047277c5d5864d16f5006e4a38973126e254c0498974802f303c0a7896e80272414546827f1471003e5d4895304fe2bfa005c9eb13fe0a1c47640038006039c001800580160f0a001c003001e004c32a864f006e001421c401380061b6400780130dc207d40a04013a69e003e00186e90dc200ac00b8029004e00ec00d800f006600fc991816d0072049492180fd09ea0112007c01b004e00a400186e90dc21b640158017004618b40078013000e54a4991833913862cba009c01b002e008c001862d001e00a401386e90056100400993230672011a009c01303ee13d4001862d0076009c370802b002e010458e812501fa01164ec95ee808300a400b80230036003c013808100e5004e00d80170046000c316800f005218a4313803b004e1ba437086d9005610040fc8505002635cc2a589d9271a001c023401b8052000c37486e10db200ac1ff85df09be147400d862b091e07e405980130a96001c6d3403b8052000c37486d9005600ec26f851d0c5a468201dc0272a1600a400186e90db2005c011803f0c5a003c01d848c807f009c01480030dd2005c1768033007701cc99180808053000c37086d907fe008c01d80fb023203ac01f81df1a9e372c6b980bb089e4b14014403f808a008c01d80fb0056005c00283ff07c6100401f8073008242fc85d907903fe3af485e94930b76351c10281be808b008c00186e10db200ec07d80eb023207d42f482cf024634aca5140418046000c37086d9007603ec07581f50dd200ac00b80410622270c6b98368808300ec01180fb00061b840158017004635cc4ec90b31d2e3aea01fc00303e607d401d80230dc21b6407d80eb0056005c002950b024a03f44ec82a3138639da01dc1f50006005c2ef8054806f000c2f386e90dc21b640158017000a008c0668037017a372c99191af17820ce44e1824d0a76141428e81f50a3200cc316854b001e00fc8588ebb214e2cbcad34033802e00ac4e18339004610042ff804e805318dc108401b8ca6499a008c33913860222004c83d0ce9000e00283c1004612440048017000600cc28c80110052006c93582448037)) (q (ReplayFast.packedGroup 6 0x88c0a3826112a60c4c00992fd01f225a44a38597052a29f400f87c70f921f0c3d687f70f6656fc9e8800b025a2f6c16292050342008a00ec34b03aa002a009c0170696357c121801d0026002a00fc34b1abe0a54189801712e2009c53e89750f86018c3d98b4d04c9004e4a38953069607540098027006d00760a3834b0036003c64c401780360d2c6af8c99028e0764143801d002e007c1218029001f0b84007402986962e240138029182d009e14a831305ea4fca00fc34b1abe007400b8313050e076400d8c990446051c13092fd01f22fdc5c480b1052a007c5468063182e1a0c9f994590f8e1f243e180670f5a1fdc3d986d127a25414005802717b50076143801b0696357c64c8147049200b407c803a80370d2c64c8147003600741048031049200b4135826d062206dc99f4031828e0d2c64c801d0412006c1438d5f01a6010460b8031176a3004a01846d001500c61a58d5f01a6006c0ec82870082305c00b831318061f0c3d9814719320074104824724da0a4c9148031244254145468c0904862e644c1826c80830d2c00d8017028e326400e8209050e357c06995f300c609940058157022e068c0c18c0101aa2ed4277922908ce473a00ec01b050e07641a58d5f01a63264111814704c22e24020801706260a540498c03182e1f1c3e1806300561eb43d9826528a256fc5a6801d240a090c4d4907a8083006c143834b1abe051c016803b808a0c8460b401b8696357c06995f3028e010400d804512ea0c842fe803b0562076c132896d2b1a05d40c2403b8696051c64c801b05360d2c06980412426357c0a3801b008a25d44a386210076570c6c0832f04ca073c0c484670879011603483310d1a06ac0db81b3268a540c35e401b869601046af801b0053018c01440418696357c64c8147000a003a01dc039021e0d2c64c81471abe00ec02282870cf61b8c4a3822b01fe011c1a580d30c420a1caf98147067656343e387c30f460484020859712a64e6c4b44045abe60d2c0698039021e051c6af803b050e251c022829301fe4f2c83b82490a0209ac13281fb2b1a515c1614045928e0d2c6af8147008a011e48280630562006a022d5f30696034c0a381cf2b1a1f1c3d1804112a6076c074896d2bc225d2020c31f070900ee1a58d5f01a6043c0a3897117120764022803b005a300c00b87c7052a0102022c9710072051c00e80ff27962a3483b8d0480831e8c15b403b86220c4c0d98ba880433cb406a8eb2803b0a4c1438b892be60d2c06981471abe484c18f958d005a1f1c00b82a7054a1eb40ab95bf09f613fc27b801d020600846008395275500c6149831502ae0a1ca1a87b30f862d841a593f5001500b61a58c99050e07640a38249135200b4132803101f22e2401d8c0902e2076c03492130526305c37f834d0f8e1eb49e181c5180100ee1a5802d04ca0a1c0a38159007601040d9403b869600b41328159050e00ec020c3311abe305c2528db9001500ee1a58147193205a49a282490dc60c14136820d03ea0da2016c147065e34141588255018a00b4a2e4031850e2d84af9834b01a6051c12489a919320a1c0ec958d0f8e1f143d6886500624e945c4803b182e465c34683310db603a408386bc807718842fe81890d66119c60481db052618bc9e18c0080630d2c64c829b028d0016018806b19322574002829b12a500c600082df123600349ce895300620c6c18c803792ea018c48240318002246c006939d12a625c44b987010ada23b40188d4b177e25d448285fd006b072c08b8d3f250625aa018c97311da000448d805312de11bc0188905278e045c19a80890d8210d4625403180c60ccc4ba917b007d00164b8834b028e1c241898c99041249b4170896901a6002c0ca87c70f921f0c3d188370f660f944b78031000a055c482806312ea17f415c403183aa0a4c5da896b08da187c2a182b3296900161799221286a090c4b6897504da00140ad827a8057018c000800900d60a6c014c01f04c9009e9028023812a0f2a010cbbb25fa07ec121941f0585007e00580198026005c019812d1af22df200bcba1050e2ea2009c94712ba04744a9400580020024031806b000a004c9cd8bbb25fa2da4452822d04ba42c450f90b30b7625c2009c001001207d403584030e2213641e08017002613e427f824d175e16549328209035e1ec431c4017a4720afa009c71103e607d424983b71cb20974009820d123d004e4aa816b23b90016000800900d6004c7638971000a0082009c1f303ea0a6c1168247175e2eec1e184d928aa0efc00f83b70026346c22886c104ba0a82009c24703e607d420d816104ba57dc105400f83e607d410481368013000403585a5057e006408f8e010b96078ca2285c907c600249d38b4f0412084c9ef8251036e06bc136802d048609249018035020a267c00883c71c2a557a004c00100d6169400c811f1c02078ca2289a10b960f8c03582e927fe0844007801300124faa009ca01279a272a007d321049206dc0de89a911050026174821127fe2ae40118009153638d470a84a108ce0ca4605400996a22df40498bd08003000400482e300324c2c667953b0b224d8a004c001003202a2000c009000251541f193a88003000401880130052005c007800900564974199803700762eac5d48b7b12a623244638ba31a96) (q (ReplayFast.packedGroup 6 0x4004800501061c745358ac525de29741959269153a06c40068901259e00941fd8210801b25441f191c110e1002e1f180010012001419a832b14d60ff40844007800200240028007158a33ec12e8d38800f1eec11f8b670522101c28c825d06c50016000800900d6001411f82ec800b0004002800900a649a40d84005800201ac004800d00160014003400b80020024006945b0d36002c0088001001a01ac2e583e30026005c4ae897311da089c23789050a02003a00bc013000200242e583e300160044006820f010607ec00b8a61003202cc43182810e6d0066382806b08ce133c41987ad00322abca1585011951006614089eb278201b4a778b711d89005e00083f70b95004e4d0800080230004004801112dd0036000806b0e2a003496a401195a60a045e6400d80d6000406085a50222001c245855d0aae08cc02c8467001628941f1800d001f25744b7957112a5003600080090106058c6f486a32319002e000845900d5001e000800915b22f4c1408974800b1694a2d94868003003c0098001000a2df400680d3000e21ec4ae8c9900d6002c0088d5f00322f4c00b809307d22e849cd8bc680330004002800b1abe01ac03180450032099200bc701119a232c4ae8bd328fe024c5d08249273626a45e3859701e22f245aa8477179618bc0ba82b114ed00465e687fd0c99003e000800d01a6004c0028b7d193201ac6af802b17a6024c14d8ba0801b000464c800d045a0004009800f174200145be895d001604b400882650066357a008c0010026003c5d0806317a6002c64c806b001a08340fd863b000a2df46af8ab9052a02b45ed8bcb0f5623ec1b287b508a242044289505210a17e46f8400f80023264035800d041a004c124800f046a1584a618501007a01cc01c812501fe244a007c00f00023264035939b000e3b1c2018d4103fa06bc714400f80023264116800d80023264035800f0536001c0008013193200140068d5f001e00ac5e986fb001601ac5dd8bc70b2e067c5be8ba100320a543418a7726f62f245098cef0806425c84c400f80020014009806b17762f1c0cf8c99001a09040fa81f3030e357c5be8ba1052a003c20193f9054a41f2007c001193200340fa806b175e288438b80ae801b00040358baf193220f42b08013177600145be8d5f001a00e40c38ba127960a540078001002632644ae823d0041003e0098001000a2df40038bc70b2e32640158bd30df60042006c0011abe01ac5d78c99107a001c0098bbb178e165c0028b7d001a00ac0058bd30df6003caaf8017174200467a9868326f62f22007c0070002004c5e986fb00d62eec5e3819f1ea62f247ed8bcd19de350400881af049209aa006c0010026003401e8072801b00040358baf193220f40098bbb000e018c00b8bd317421bec34180011abe001c0098bc70b2e00145be937b1ea62f22002c001193201ac0078001002601ac64c8209001a005c5d0833d000a002c0318bd301a6001c9368bc70b2e067c46688cb12ba357c0788bc9176a48a423b91ce801b00040358c99041249b4009895d04ca00345d0800b16d200f4067812f17922ed4257950b13520974044400d800201ac0068c98800b000406980050002357c0098bcd193201ac9368bc7033e0824003806317a6005c5d0803f0015005e1248c270a0100160008c9900d60014006c24905364e92002c00104ca004c5e6800701a61c044ae8c9900d649b45e380b1033e08245d08b69067a055c0058737007a1da40b2856717920e6c5e58bb50822052a000c0070002001448d827f1566003400b8ad7005e281c569870104fe2acc9ce8ac71576006c0318ad9007e26aa00dcabb15a62b1c515815706320424ad791f50d161a747fe4017a73a23d416f8abb25de29745038950801b00040028007123609fc559939d158e2b0c00688f5145626ac55d812d00650036000800515ae2b0c4d5802f15a6281c84d8aba800b0004012800d05d600340038285000a24da006c007050a00349ce895325de29745de896f12ea241400b82431992034200bcbbd120a29744ba92ef12de4e744a992fd28aa492c49b400780262f3c0008ad5004a00349ce8ba9000e005c60b8c1515aa25c446a825f06662d845468093171227fc02195b7290a300460781551811005e19a825e800f004c5e7800115aa00349ce8ba9004a15b40038c1512e2090c1258d49002e006c60b80631a962a349c48c0f13fe40ac04b82eb05320b3497188c28037004c5e7800115aa00349ce8ba900360c6c5b0401b80262f3c0008ad5001a4e745d48243004a305446b897111aa007c3db87b90ec220dc00d80db003a2a342cd8c0f16c21d4c4ff84671b69007e99d931f151a2bb4604401b80262f3c0008ad5001a4e745d48025182a235c46a88370ede006c00e8a8d0b36303c12e925c803b2efc6078e5313fd006e0098bcf00022b54006939d175225c41f1801b151a0ccc02989208037055c69293a9181d005e46b88d525de29745de8c0f182e2a3418e81572676166c3dc80db25e1004e1a5800b0696357c00b801d1932006c0a38013049203e4022897527e61f243fb876f0f8e1eb44a3939b0446007c14982b103b60994127896c803f25c44b48597135209849e18bdb12d607ec902826b015606f41e4847b28a9004e00b801d12e2006c1a58d5f1932) (ReplayFast.packedGroup 3 0x1800100120014535871d000e003c54e8011123628ac4d5801306560cd41a78ac7001a00cc097800b159e11dc8dc4013935629ac515871d24ba4d8400a81ab1342004c56c800d0556542c18540138e3a005400b40118002003c002871d004a004c92e82910022005e07b85c88027006c00b8005066a004c00c401b800a0094003897304ee2c6200cc0071581005e0038001000a29ac51c82771209004e37c80010012001c54e85fd000a0cd40088013006a23b2009c005066a0044195800704ee22c44db8aff00864a0c5884011800a00940008009000e2a7453593c704ee2c644db8b15147256dc58d400f800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35486 : (runProg 6 (evenMask 217) (s35486,get4 s35486 0) p35486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h36 h70 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R Z7342 u28 28),(R u1 Z3 1)⟩,⟨Z935,(R (R (R Z5019 u36 36) u76 76) u100 100),Z935,Z935⟩,⟨(R u102 Z2072 102),(R (R Z5776 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2986 u42 42),Z6610,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3878,(R (R Z7574 u28 28) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1199 24),Z5146,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2300,Z6018,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6736 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4756,(R Z7695 u118 118),(R u65 Z441 65)⟩,⟨Z1490,Z5450,Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6150,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z6882,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,Z4893,Z691,Z691⟩,⟨(R Z1787 u36 36),Z5605,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,(R Z7056 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7384 u110 110),(R u65 Z32 65)⟩,⟨(R Z969 u81 81),(R Z5054 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2128,Z5827,Z2128,Z2128⟩,⟨(R u63 Z3025 63),Z6644,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4067 u76 76) u90 90),(R Z7629 u110 110),(R Z269 u38 38)⟩,⟨Z1277,Z5184,Z1277,Z1277⟩,⟨Z2351,(R (R Z6054 u28 28) u70 70),Z2351,Z2351⟩,⟨Z3191,(R Z6777 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u106 Z492 106),Z4782,(R Z7723 u110 110),(R u106 Z492 106)⟩,⟨Z1513,Z5495,Z1513,Z1513⟩,⟨Z2594,(R Z6248 u28 28),Z2594,Z2594⟩,⟨Z3316,(R (R Z6934 u28 28) u70 70),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z732 15),(R Z4918 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),(R (R Z5653 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6486 u28 28) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3564,(R Z7112 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R Z7427 u28 28),(R u1 Z89 1)⟩,⟨(R Z1021 u88 88),Z5099,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5869,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3085,Z6678,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z340 79),(R Z4405 u90 90),(R Z7652 u28 28),(R u79 Z340 79)⟩,⟨(R Z1362 u28 28),(R Z5232 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6082 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6822 u28 28),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z574,(R Z4823 u90 90),Z7788,Z574⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5520 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z6288 u118 118),Z2647,Z2647⟩,⟨Z3357,(R (R Z6977 u28 28) u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4964 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118),Z5704,(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118)⟩,⟨(R u24 Z2878 24),Z6539,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3613,Z7144,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7475 u110 110),(R u65 Z130 65)⟩,⟨Z1129,Z5119,Z1129,Z1129⟩,⟨Z2238,(R Z5982 u28 28),Z2238,Z2238⟩,⟨Z3111,(R Z6704 u118 118),Z3111,Z3111⟩⟩,⟨⟨Z397,(R Z4734 u76 76),(R Z7672 u28 28),Z397⟩,⟨Z1429,Z5310,Z1429,Z1429⟩,⟨(R u49 Z2510 49),Z6112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z6859 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4855,(R Z7832 u118 118),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2688,(R Z6335 u110 110),Z2688,Z2688⟩,⟨Z3434,(R Z7017 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),(R Z4994 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,Z5744,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6567,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3647,(R Z7295 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R Z7351 u118 118),(R u1 Z9 1)⟩,⟨Z948,(R Z5033 u76 76),Z948,Z948⟩,⟨(R Z2104 u42 42),(R (R Z5780 u36 36) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),(R Z6616 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,Z7581,(R u1 Z195 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5152 u36 36) u100 100),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2314,(R Z6024 u118 118),Z2314,Z2314⟩,⟨(R u127 Z3152 127),Z6743,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4763,Z7702,(R u65 Z450 65)⟩,⟨Z1495,Z5460,Z1495,Z1495⟩,⟨(R u49 Z2542 49),(R Z6156 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R (R Z6889 u28 28) u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,Z4898,Z697,Z697⟩,⟨Z1808,(R (R Z5614 u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2750 u118 118),(R Z6458 u28 28),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3524,Z7067,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R Z7390 u118 118),(R u1 Z37 1)⟩,⟨Z980,Z5062,Z980,Z980⟩,⟨(R u106 Z2166 106),Z5835,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3049 127),Z6652,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4135 u90 90),(R Z7635 u28 28),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5189,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6062 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3197,Z6786,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z513 15),Z4809,(R (R Z7728 u110 110) u118 118),(R u15 Z513 15)⟩,⟨(R Z1526 u22 22),Z5501,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2598 49),Z6256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R Z6943 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4926 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1899 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),Z6494,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3572,(R (R Z7116 u28 28) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7433 u28 28),(R u1 Z100 1)⟩,⟨(R u86 Z1051 86),(R Z5103 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2198,Z5882,Z2198,Z2198⟩,⟨(R Z3095 u28 28),(R Z6684 u118 118),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4475 u36 36) u100 100),(R Z7659 u28 28),(R u79 Z346 79)⟩,⟨Z1369,(R (R Z5258 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2476,(R (R Z6088 u70 70) u110 110),Z2476,Z2476⟩,⟨(R u63 Z3235 63),(R (R Z6827 u28 28) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z587,Z4832,Z7807,Z587⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5527 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2662,(R Z6304 u28 28),Z2662,Z2662⟩,⟨Z3375,(R (R Z6981 u28 28) u70 70),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4968 u76 76) u90 90),Z758,Z758⟩,⟨Z2002,(R (R Z5711 u36 36) u100 100),Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u118 118),Z6547,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3618,Z7155,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z149,Z3854,(R Z7481 u118 118),Z149⟩,⟨Z1168,Z5124,Z1168,Z1168⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨Z3115,(R Z6712 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4739 u76 76),(R (R Z7676 u28 28) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5421 u36 36) u90 90) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2516 49),Z6127,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),(R Z6867 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4860 u36 36) u100 100),(R Z7842 u118 118),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),Z6348,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3451,(R Z7021 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z794 79),(R Z5001 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2040,Z5749,Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6580,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3663,(R Z7305 u118 118),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7368 u118 118),(R u1 Z18 1)⟩,⟨Z952,(R Z5045 u76 76),Z952,Z952⟩,⟨(R u106 Z2110 106),(R (R Z5784 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R Z6623 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z206 1),(R Z3996 u90 90),(R Z7595 u118 118),(R u1 Z206 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z5156 u36 36) u100 100),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2339,(R Z6031 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6747,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,Z4767,Z7712,Z460⟩,⟨Z1500,(R (R Z5467 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R Z6164 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z6898 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4902,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1812 u100 100),Z5639,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6468 u28 28),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3546,Z7081,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7395 u118 118),(R u1 Z44 1)⟩,⟨(R u82 Z1000 82),(R Z5088 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u106 Z2176 106),Z5856,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3057 127),Z6664,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4329 u36 36) u100 100),(R Z7640 u28 28),(R u15 Z309 15)⟩,⟨Z1295,(R Z5208 u90 90),Z1295,Z1295⟩,⟨Z2401,(R Z6067 u70 70),Z2401,Z2401⟩,⟨Z3202,(R Z6791 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),(R Z4813 u90 90),(R Z7732 u118 118),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),Z5506,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),Z6272,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R (R Z6969 u70 70) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R Z4953 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1906 102),Z5693,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2855,Z6503,Z2855,Z2855⟩,⟨Z3579,Z7121,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z7456,(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R Z5109 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,Z5942,Z2214,Z2214⟩,⟨Z3100,(R Z6691 u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u24 Z359 24),Z4540,(R Z7664 u28 28),(R u24 Z359 24)⟩,⟨Z1383,(R (R Z5272 u36 36) u100 100),Z1383,Z1383⟩,⟨Z2497,(R (R Z6094 u70 70) u118 118),Z2497,Z2497⟩,⟨(R u63 Z3241 63),(R Z6835 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z591 u28 28),Z4837,(R Z7821 u118 118),(R Z591 u28 28)⟩,⟨Z1645,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1645,Z1645⟩,⟨(R Z2670 u36 36),Z6314,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3412,(R (R Z6990 u70 70) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4975 u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2009,(R (R Z5715 u36 36) u100 100),Z2009,Z2009⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6556 u110 110),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3633,Z7164,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3861,(R Z7486 u118 118),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),Z5134,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6000,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3119,(R (R Z6719 u28 28) u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z411 1),(R Z4745 u76 76),(R (R Z7680 u28 28) u118 118),(R u1 Z411 1)⟩,⟨Z1466,Z5432,Z1466,Z1466⟩,⟨(R u49 Z2524 49),Z6135,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z6873,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4865 u36 36) u100 100),(R Z7848 u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5580 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6412,Z2700,Z2700⟩,⟨Z3458,(R (R Z7027 u70 70) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2054 u38 38),(R (R Z5762 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2961,Z6590,Z2961,Z2961⟩,⟨Z3670,(R Z7332 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7379 u110 110),(R u65 Z23 65)⟩,⟨(R Z964 u81 81),(R Z5050 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u106 Z2116 106),(R (R Z5788 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3013 u90 90),Z6636,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z238 65),Z4036,(R Z7616 u118 118),(R u65 Z238 65)⟩,⟨Z1260,Z5170,Z1260,Z1260⟩,⟨(R Z2343 u110 110),(R Z6040 u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3175,Z6769,Z3175,Z3175⟩⟩,⟨⟨Z473,Z4773,(R Z7716 u118 118),Z473⟩,⟨Z1506,(R (R Z5471 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6236,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3297 127),(R Z6926 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1817,Z5648,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6475 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,(R Z7107 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3763,(R Z7421 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1010 82),(R (R Z5092 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5861,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3068,Z6672,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4368,(R (R Z7648 u28 28) u110 110),(R u79 Z328 79)⟩,⟨(R (R Z1310 u18 18) u28 28),(R Z5224 u90 90),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6075 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6817,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4818 u90 90),(R Z7763 u110 110),(R u79 Z556 79)⟩,⟨(R Z1549 u90 90),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2634 113),(R Z6280 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R (R Z6973 u28 28) u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),(R Z4958 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1951 102),Z5699,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2871,Z6534,Z2871,Z2871⟩,⟨Z3595,(R Z7126 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7467,(R u65 Z126 65)⟩,⟨Z1069,(R Z5114 u90 90),Z1069,Z1069⟩,⟨Z2224,Z5959,Z2224,Z2224⟩,⟨Z3107,(R Z6699 u110 110),Z3107,Z3107⟩⟩,⟨⟨Z368,Z4704,(R Z7668 u28 28),Z368⟩,⟨Z1392,(R (R Z5276 u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2503 u110 110),(R Z6100 u70 70),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3249 127),Z6845,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4847,Z7826,(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),(R Z5541 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,Z6324,Z2680,Z2680⟩,⟨Z3418,(R (R Z7007 u70 70) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R Z4987 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2024,Z5738,Z2024,Z2024⟩,⟨(R u49 Z2929 49),(R Z6562 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3641,(R Z7169 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z173,Z3868,(R Z7568 u28 28),Z173⟩,⟨(R u24 Z1189 24),Z5140,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2271 106),Z6010,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3123,(R (R Z6727 u70 70) u110 110),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z426 1),(R Z4750 u76 76),(R (R Z7684 u28 28) u110 110),(R u1 Z426 1)⟩,⟨Z1471,Z5440,Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6143,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R Z6878 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z678,Z4881,Z678,Z678⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5587,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2712 49),Z6430,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,(R (R (R Z7032 u70 70) u110 110) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z2060 102),(R (R Z5766 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2972,(R Z6596 u118 118),Z2972,Z2972⟩,⟨Z3689,(R Z7338 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7346,(R u1 Z4 1)⟩,⟨Z940,(R (R (R Z5020 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨(R Z2081 u100 100),(R (R Z5777 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2988 u42 42),Z6611,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3879,(R Z7575 u28 28),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1200 24),Z5147,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2301,Z6020,Z2301,Z2301⟩,⟨(R u63 Z3128 63),Z6737,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4757,Z7697,(R u65 Z446 65)⟩,⟨Z1491,Z5452,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6151,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6883 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z692,Z4894,Z692,Z692⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6450 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,Z7057,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3741,Z7387,(R (R u65 Z34 65) u81 81)⟩,⟨Z970,(R Z5055 u76 76),Z970,Z970⟩,⟨Z2135,Z5828,Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R Z6647 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7631,(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,Z5186,Z1280,Z1280⟩,⟨Z2352,(R (R Z6055 u28 28) u70 70),Z2352,Z2352⟩,⟨Z3194,Z6778,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z503 106),(R Z4799 u90 90),Z7724,(R u106 Z503 106)⟩,⟨Z1516,Z5497,Z1516,Z1516⟩,⟨(R u49 Z2595 49),Z6250,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R Z6938 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R Z4919 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),(R (R Z5664 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6488 u28 28) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3566,(R Z7113 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3771,(R Z7429 u28 28),(R u1 Z90 1)⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨(R (R u106 Z2188 106) u110 110),Z5870,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3092,Z6680,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z341 79),(R Z4409 u90 90),(R Z7653 u28 28),(R u79 Z341 79)⟩,⟨(R Z1363 u28 28),(R (R Z5237 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z6083 u70 70),Z2454,Z2454⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6824 u28 28),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z576,(R Z4825 u90 90),(R Z7789 u118 118),Z576⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6290,Z2652,Z2652⟩,⟨Z3359,(R (R (R Z6978 u28 28) u70 70) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R Z4965 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118),Z5705,(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118)⟩,⟨Z2891,Z6543,Z2891,Z2891⟩,⟨Z3614,Z7147,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7478,Z139⟩,⟨(R u24 Z1130 24),Z5121,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2240,(R Z5984 u28 28),Z2240,Z2240⟩,⟨Z3112,Z6707,Z3112,Z3112⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4736 u76 76),(R Z7673 u28 28),(R (R Z400 u70 70) u88 88)⟩,⟨Z1438,(R Z5418 u90 90),Z1438,Z1438⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z6864,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4856,Z7834,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2691,(R Z6336 u110 110),Z2691,Z2691⟩,⟨Z3437,(R (R Z7018 u70 70) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z788 79),(R Z4998 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2030,Z5746,Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6568,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3649,Z7299,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3704,Z7359,(R u1 Z10 1)⟩,⟨Z949,(R Z5034 u76 76),Z949,Z949⟩,⟨(R Z2105 u42 42),(R (R Z5781 u36 36) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,Z6618,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z199 1),Z3883,(R Z7584 u110 110),(R u1 Z199 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5153 u36 36) u100 100),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2317,Z6027,Z2317,Z2317⟩,⟨(R u127 Z3153 127),(R Z6744 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4764,(R Z7703 u118 118),(R u65 Z452 65)⟩,⟨Z1496,Z5462,Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6159,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R Z6890 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z703,Z4899,Z703,Z703⟩,⟨Z1809,(R (R Z5615 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6460 u28 28),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3525,(R Z7070 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3747,Z7391,(R u1 Z39 1)⟩,⟨(R u24 Z989 24),(R (R Z5063 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u106 Z2170 106),Z5836,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),Z6656,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,(R Z4313 u90 90),(R Z7636 u28 28),Z300⟩,⟨(R (R Z1286 u81 81) u90 90),Z5190,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6063 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3199,Z6787,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z517 15),Z4810,(R Z7729 u110 110),(R u15 Z517 15)⟩,⟨(R u86 Z1528 86),Z5503,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z6945 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1900 102),(R (R Z5670 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),Z6495,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3574,(R Z7117 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,Z7445,(R u1 Z101 1)⟩,⟨(R u86 Z1052 86),(R Z5104 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2203,Z5890,Z2203,Z2203⟩,⟨(R Z3096 u28 28),Z6686,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z349,(R (R Z4513 u36 36) u100 100),(R Z7661 u28 28),Z349⟩,⟨Z1371,Z5267,Z1371,Z1371⟩,⟨Z2477,(R Z6090 u70 70),Z2477,Z2477⟩,⟨(R u63 Z3237 63),(R Z6828 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4834,Z7809,(R Z588 u28 28)⟩,⟨Z1606,(R Z5528 u90 90),Z1606,Z1606⟩,⟨Z2665,Z6310,Z2665,Z2665⟩,⟨Z3376,(R Z6987 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2003,(R (R Z5712 u36 36) u100 100),Z2003,Z2003⟩,⟨(R (R Z2908 u88 88) u118 118),Z6548,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3619,(R Z7156 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z152,Z3858,(R Z7483 u110 110),Z152⟩,⟨(R Z1176 u88 88),Z5126,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2249,Z5994,Z2249,Z2249⟩,⟨Z3116,(R Z6713 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R Z404 u88 88),(R Z4740 u76 76),(R Z7677 u28 28),(R Z404 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5427 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2517 49),Z6130,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),Z6868,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4862 u36 36) u100 100),(R (R Z7844 u110 110) u118 118),(R u79 Z657 79)⟩,⟨Z1712,(R Z5573 u90 90),Z1712,Z1712⟩,⟨(R Z2697 u100 100),(R Z6402 u28 28),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3452,(R Z7024 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2050,Z5750,Z2050,Z2050⟩,⟨(R u113 Z2955 113),Z6584,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3665,(R Z7320 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7373 u110 110),(R u65 Z19 65)⟩,⟨Z960,(R Z5047 u76 76),Z960,Z960⟩,⟨(R u106 Z2112 106),(R (R Z5785 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),Z6627,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z212 1),Z4008,Z7596,(R u1 Z212 1)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨Z2340,(R Z6032 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6764,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z462,Z4769,Z7713,Z462⟩,⟨Z1501,(R (R Z5468 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u49 Z2549 49),Z6167,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4903,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1813 u100 100),Z5640,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R Z6472 u28 28),Z2806,Z2806⟩,⟨Z3547,(R Z7095 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7396,(R u65 Z63 65)⟩,⟨Z1004,Z5089,Z1004,Z1004⟩,⟨(R u106 Z2177 106),Z5857,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3061 127),(R Z6667 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4332 u36 36) u100 100),(R (R Z7641 u28 28) u118 118),(R u15 Z315 15)⟩,⟨Z1298,(R (R Z5212 u36 36) u100 100),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6068 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R Z6806 u28 28),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R Z4814 u90 90),(R Z7739 u118 118),(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),Z5507,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2624 113),Z6276,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,(R Z6970 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z4954 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1907 102),Z5694,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2859,Z6507,Z2859,Z2859⟩,⟨Z3589,Z7123,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z7464 u110 110),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),(R Z5110 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2217,(R Z5954 u70 70),Z2217,Z2217⟩,⟨Z3101,(R Z6692 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u24 Z363 24),Z4548,(R (R Z7665 u28 28) u118 118),(R u24 Z363 24)⟩,⟨Z1388,(R (R Z5273 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2498,(R (R Z6095 u70 70) u118 118),Z2498,Z2498⟩,⟨(R u63 Z3242 63),Z6836,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R (R Z4839 u36 36) u100 100),(R Z7823 u110 110),Z618⟩,⟨(R Z1653 u88 88),(R Z5534 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2671 u36 36),Z6316,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3413,(R Z6991 u70 70),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4976 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2010,(R (R Z5716 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2912,Z6558,Z2912,Z2912⟩,⟨Z3635,(R Z7165 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3863,Z7487,(R Z164 u36 36)⟩,⟨Z1181,Z5135,Z1181,Z1181⟩,⟨(R (R Z2264 u36 36) u42 42),Z6002,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3120,(R Z6720 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z414 1),(R Z4747 u76 76),(R Z7681 u28 28),(R u1 Z414 1)⟩,⟨Z1468,(R (R Z5433 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),Z6875,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z669,(R (R Z4866 u36 36) u100 100),(R (R Z7849 u110 110) u118 118),Z669⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5581 u90 90),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2705 49),Z6416,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3460,(R Z7028 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5010 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5763 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2965,Z6592,Z2965,Z2965⟩,⟨Z3680,(R Z7333 u28 28),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7380,(R u65 Z24 65)⟩,⟨(R Z965 u81 81),(R Z5051 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u106 Z2119 106),Z5824,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3018,(R Z6639 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),Z4044,Z7624,(R u65 Z239 65)⟩,⟨Z1261,Z5171,Z1261,Z1261⟩,⟨(R Z2344 u110 110),(R Z6042 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,Z6774,Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4774 u36 36) u100 100),Z7717,(R Z481 u42 42)⟩,⟨Z1507,(R (R Z5472 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2575 113),Z6242,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),(R Z6929 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4915 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5649,Z1871,Z1871⟩,⟨(R u63 Z2824 63),(R Z6476 u28 28),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3560,(R Z7108 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7422,(R u65 Z70 65)⟩,⟨(R u82 Z1011 82),Z5096,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5863,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3071,(R Z6674 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),(R Z4380 u90 90),(R Z7649 u28 28),(R u79 Z331 79)⟩,⟨(R Z1311 u28 28),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6076 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u118 118),(R Z6818 u28 28),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4820 u90 90),(R (R Z7764 u110 110) u118 118),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5513 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6282,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R (R Z6974 u28 28) u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4960 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5700,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u24 Z2872 24),Z6535,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3596,Z7127,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,Z7469,(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),Z5115,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨Z3108,(R Z6700 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u24 Z369 24),Z4716,(R (R Z7669 u28 28) u110 110),(R u24 Z369 24)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨(R Z2504 u110 110),Z6106,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3250 127),(R Z6846 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4848,(R (R Z7828 u110 110) u118 118),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,Z6328,Z2682,Z2682⟩,⟨Z3420,(R (R Z7012 u70 70) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R Z4988 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2025,Z5739,Z2025,Z2025⟩,⟨(R u49 Z2930 49),(R Z6563 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3642,(R Z7170 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z179,Z3873,(R Z7569 u28 28),Z179⟩,⟨(R u24 Z1190 24),Z5143,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2274,Z6012,Z2274,Z2274⟩,⟨Z3124,(R Z6728 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),Z4753,(R (R Z7685 u28 28) u118 118),(R u65 Z434 65)⟩,⟨Z1478,Z5441,Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6144,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,Z4889,Z688,Z688⟩,⟨Z1765,(R (R Z5588 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2713 49),(R Z6436 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,(R (R Z7034 u70 70) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z917,(R (R (R Z5016 u36 36) u76 76) u100 100),Z917,Z917⟩,⟨Z2065,(R (R Z5767 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2976,Z6599,Z2976,Z2976⟩,⟨Z3690,(R (R Z7339 u28 28) u110 110),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7349 u110 110),(R u1 Z5 1)⟩,⟨Z941,(R Z5031 u76 76),Z941,Z941⟩,⟨Z2083,(R (R Z5778 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2989 u42 42),Z6612,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3880,(R (R Z7576 u28 28) u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1201 24),(R (R Z5149 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2302,(R Z6022 u118 118),Z2302,Z2302⟩,⟨(R u63 Z3140 63),Z6738,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4758 u36 36) u100 100),Z7700,(R u65 Z447 65)⟩,⟨Z1492,Z5453,Z1492,Z1492⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6152,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3271 63),(R Z6885 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,Z4896,Z694,Z694⟩,⟨(R Z1789 u36 36),(R (R Z5611 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6454 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,Z7058,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3742,(R Z7388 u110 110),Z35⟩,⟨(R u24 Z976 24),Z5058,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u106 Z2164 106),Z5833,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3037 63),(R Z6648 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4116 u76 76),(R Z7632 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5187,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2358,(R (R Z6056 u28 28) u70 70),Z2358,Z2358⟩,⟨Z3195,(R Z6781 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4800,(R Z7725 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1519,Z5499,Z1519,Z1519⟩,⟨(R u49 Z2596 49),Z6252,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,(R Z6939 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4920 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),(R (R Z5666 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6491 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3569,(R (R Z7114 u28 28) u110 110),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7430 u28 28) u110 110),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),Z5101,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R Z3093 u28 28),(R Z6682 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4411 u90 90),(R Z7655 u28 28),(R u79 Z343 79)⟩,⟨(R Z1364 u28 28),Z5247,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2465,(R Z6084 u70 70),Z2465,Z2465⟩,⟨(R u63 Z3232 63),(R (R Z6825 u28 28) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z580,Z4827,Z7795,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5524 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z6291,Z2654,Z2654⟩,⟨Z3372,(R (R Z6979 u28 28) u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4966 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z5706,Z1977,Z1977⟩,⟨Z2902,Z6544,Z2902,Z2902⟩,⟨Z3615,(R Z7148 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7479 u110 110),Z141⟩,⟨(R u24 Z1136 24),Z5122,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨Z3113,Z6708,Z3113,Z3113⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4737 u76 76) u90 90),(R (R Z7674 u28 28) u110 110),(R Z401 u70 70)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5419 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6124 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6865 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4857,(R Z7835 u118 118),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),Z6340,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3445,(R Z7019 u70 70),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z792 79),(R Z4999 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2038,Z5747,Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z6570,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3651,Z7300,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R Z7360 u118 118),(R u1 Z12 1)⟩,⟨Z950,(R Z5043 u76 76),Z950,Z950⟩,⟨(R Z2107 u42 42),(R (R Z5782 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),Z6619,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R Z7586 u118 118),(R u1 Z200 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5154 u36 36) u100 100),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2318,Z6028,Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6745,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4765,(R Z7708 u110 110),Z455⟩,⟨Z1497,Z5463,Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z6160,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R Z6896 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,Z4900,Z709,Z709⟩,⟨Z1810,(R (R Z5616 u36 36) u100 100),Z1810,Z1810⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6463 u28 28),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3536,Z7071,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7392 u110 110),(R u1 Z40 1)⟩,⟨(R u82 Z998 82),Z5069,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u106 Z2171 106),Z5853,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),(R Z6659 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4315 u90 90),(R Z7638 u28 28),(R u15 Z305 15)⟩,⟨(R Z1287 u81 81),Z5191,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6064 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3200,Z6788,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),Z4811,(R Z7730 u118 118),(R u15 Z518 15)⟩,⟨Z1530,Z5504,Z1530,Z1530⟩,⟨(R u113 Z2621 113),Z6264,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3322,(R (R Z6959 u28 28) u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z743 79),(R Z4934 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1901 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z6496,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3575,Z7118,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R Z7451 u118 118),(R u1 Z103 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2210,Z5918,Z2210,Z2210⟩,⟨(R Z3097 u28 28),Z6687,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z353,(R (R Z4515 u36 36) u100 100),(R Z7662 u28 28),Z353⟩,⟨Z1376,(R (R Z5269 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2478,(R Z6091 u70 70),Z2478,Z2478⟩,⟨(R u63 Z3238 63),Z6832,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z589 u28 28),Z4835,(R Z7810 u118 118),(R Z589 u28 28)⟩,⟨(R Z1629 u28 28),(R Z5529 u90 90),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2668 u36 36),Z6311,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3378,(R (R Z6988 u70 70) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4971 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,(R (R Z5713 u36 36) u100 100),Z2004,Z2004⟩,⟨(R (R Z2909 u88 88) u118 118),Z6552,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3620,Z7157,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3859,(R (R Z7484 u110 110) u118 118),Z158⟩,⟨(R Z1177 u88 88),Z5127,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2252,Z5996,Z2252,Z2252⟩,⟨Z3117,(R Z6715 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z7678 u28 28) u110 110),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5428 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z6870 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4863 u36 36) u100 100),(R Z7846 u118 118),(R u79 Z658 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5577 u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2698 u100 100),(R Z6404 u28 28),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3454,(R (R Z7025 u70 70) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5006 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5751,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z6587 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3666,(R Z7330 u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,Z7377,(R u65 Z20 65)⟩,⟨Z961,(R Z5048 u76 76),Z961,Z961⟩,⟨(R u106 Z2113 106),(R (R Z5786 u36 36) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),Z6628,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4020,(R Z7603 u118 118),(R u1 Z213 1)⟩,⟨Z1236,Z5168,Z1236,Z1236⟩,⟨Z2341,(R Z6038 u70 70),Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R Z6767 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,(R Z4770 u90 90),(R Z7714 u110 110),Z470⟩,⟨Z1503,(R (R Z5469 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2569 113),Z6168,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R Z6900 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4906 u76 76),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1814 u100 100),Z5643,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2808 63),(R Z6473 u28 28),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3551,Z7096,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3761,(R Z7397 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1005,Z5090,Z1005,Z1005⟩,⟨(R u106 Z2178 106),Z5859,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3062 127),(R Z6668 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4356,(R Z7642 u28 28),(R u15 Z318 15)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6070 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,Z6815,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z551 79),(R Z4815 u90 90),(R Z7761 u118 118),(R u79 Z551 79)⟩,⟨(R u86 Z1541 86),Z5508,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2632 113),(R Z6278 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R (R Z6971 u28 28) u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R Z4955 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5695,Z1911,Z1911⟩,⟨Z2860,Z6514,Z2860,Z2860⟩,⟨Z3591,(R Z7124 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7465,(R u65 Z117 65)⟩,⟨Z1063,(R Z5111 u90 90),Z1063,Z1063⟩,⟨Z2218,(R Z5955 u70 70),Z2218,Z2218⟩,⟨Z3105,(R (R Z6695 u110 110) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4577 u36 36) u100 100),(R Z7666 u28 28),(R u24 Z365 24)⟩,⟨Z1389,(R (R Z5274 u36 36) u100 100),Z1389,Z1389⟩,⟨(R Z2501 u110 110),(R (R Z6096 u70 70) u118 118),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3247 63),(R Z6837 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4845,Z7824,(R u15 Z620 15)⟩,⟨(R Z1654 u88 88),(R Z5538 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2673 u36 36),Z6319,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3415,(R (R Z6999 u70 70) u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4978 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,Z5726,Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6559,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3637,Z7166,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3864,(R Z7488 u118 118),(R Z165 u36 36)⟩,⟨(R u24 Z1187 24),Z5137,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2267 u36 36),Z6004,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3121,(R Z6725 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z415 1),(R Z4748 u76 76),(R (R Z7682 u28 28) u110 110),(R u1 Z415 1)⟩,⟨Z1469,Z5437,Z1469,Z1469⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z6876 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R Z4867 u36 36) u100 100),(R (R Z7851 u110 110) u118 118),Z671⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5583 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6419,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,(R (R Z7029 u70 70) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5011 u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z2058 102),(R (R Z5764 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2966,(R Z6594 u118 118),Z2966,Z2966⟩,⟨Z3684,(R Z7335 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7381 u118 118),(R u65 Z25 65)⟩,⟨(R Z966 u81 81),(R Z5052 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2122,Z5825,Z2122,Z2122⟩,⟨(R u63 Z3019 63),(R Z6640 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z244 u70 70),Z4048,(R Z7625 u118 118),(R Z244 u70 70)⟩,⟨Z1273,Z5178,Z1273,Z1273⟩,⟨(R Z2345 u110 110),(R Z6044 u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3182,(R Z6775 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u42 42),Z4780,(R Z7719 u110 110),(R Z483 u42 42)⟩,⟨Z1510,Z5484,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6244,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3299 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4916 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1885,Z5650,Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R (R Z6479 u28 28) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R Z7110 u28 28),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3765,(R Z7424 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1012 82),Z5097,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5864,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3073,(R Z6675 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z334 79),(R Z4389 u90 90),(R (R Z7650 u28 28) u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z5230 u90 90),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u110 110),(R Z6819 u28 28),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4821 u90 90),(R Z7766 u118 118),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5517 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6284,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3353,(R (R Z6975 u28 28) u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),(R Z4962 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5702,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u24 Z2874 24),Z6536,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3598,(R Z7135 u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7471,(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5116,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨Z3109,(R Z6702 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u24 Z372 24),Z4731,(R Z7670 u28 28),(R u24 Z372 24)⟩,⟨Z1425,Z5307,Z1425,Z1425⟩,⟨Z2505,Z6107,Z2505,Z2505⟩,⟨(R u127 Z3251 127),Z6851,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4849 u36 36) u100 100),(R Z7829 u110 110),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,Z6330,Z2684,Z2684⟩,⟨Z3432,(R Z7013 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z768 15),(R Z4991 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2027,Z5741,Z2027,Z2027⟩,⟨(R u49 Z2932 49),(R Z6564 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3644,Z7171,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3874,(R Z7571 u28 28),(R Z188 u76 76)⟩,⟨(R u24 Z1191 24),Z5144,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2280 106),(R Z6015 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3125 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4754 u90 90),(R Z7686 u28 28),(R u65 Z437 65)⟩,⟨Z1479,Z5442,Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6147,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R Z6880 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,Z4890,Z689,Z689⟩,⟨Z1783,(R (R Z5598 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z6440,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z7035 u70 70),Z3498,Z3498⟩⟩,⟨⟨Z922,(R (R (R Z5017 u36 36) u76 76) u100 100),Z922,Z922⟩,⟨(R u102 Z2070 102),(R (R Z5774 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2978,Z6600,Z2978,Z2978⟩,⟨Z3691,(R Z7340 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z7350,(R u1 Z8 1)⟩,⟨Z943,(R Z5032 u76 76),Z943,Z943⟩,⟨Z2096,(R (R Z5779 u36 36) u100 100),Z2096,Z2096⟩,⟨(R Z2990 u42 42),(R Z6615 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z194,Z3881,(R Z7577 u28 28),Z194⟩,⟨(R u24 Z1202 24),(R (R Z5151 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2303,(R Z6023 u118 118),Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z6742,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4760,(R Z7701 u110 110),(R u65 Z449 65)⟩,⟨Z1494,(R (R Z5454 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2541,(R Z6155 u110 110),Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R Z6886 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,Z4897,Z695,Z695⟩,⟨Z1791,(R (R Z5613 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z6456 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3519,(R Z7066 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,Z7389,(R u1 Z36 1)⟩,⟨(R u24 Z977 24),(R Z5059 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u106 Z2165 106),Z5834,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3045 127),Z6651,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4133 u90 90),(R Z7633 u28 28),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5188,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2364,(R Z6060 u70 70),Z2364,Z2364⟩,⟨Z3196,Z6785,Z3196,Z3196⟩⟩,⟨⟨Z512,(R (R Z4803 u36 36) u100 100),(R Z7727 u110 110),Z512⟩,⟨(R Z1521 u22 22),Z5500,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2597 49),Z6254,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z6940 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z737 15),(R Z4922 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),(R (R Z5668 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6492 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3570,(R Z7115 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R (R Z7432 u28 28) u118 118),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z5102 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,Z5872,Z2191,Z2191⟩,⟨(R Z3094 u28 28),(R Z6683 u118 118),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4473 u36 36) u100 100),(R (R Z7658 u28 28) u118 118),(R u79 Z344 79)⟩,⟨(R Z1366 u28 28),(R (R Z5248 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2468,(R (R Z6087 u70 70) u110 110),Z2468,Z2468⟩,⟨(R u63 Z3233 63),(R Z6826 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4828 u36 36) u100 100),(R Z7796 u118 118),(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5526 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z6292,Z2656,Z2656⟩,⟨Z3373,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4967 u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R (R Z5709 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2906 u118 118),Z6546,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3616,Z7151,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z146,Z3848,Z7480,Z146⟩,⟨Z1155,Z5123,Z1155,Z1155⟩,⟨Z2242,Z5991,Z2242,Z2242⟩,⟨Z3114,(R Z6711 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4738 u76 76),(R Z7675 u28 28),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1442 u90 90),(R Z5420 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2515 49),Z6125,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z6866,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4858,(R (R Z7838 u110 110) u118 118),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5562 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,(R Z6344 u118 118),Z2695,Z2695⟩,⟨Z3449,(R (R Z7020 u70 70) u118 118),Z3449,Z3449⟩⟩,⟨⟨(R u79 Z793 79),(R Z5000 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2039,Z5748,Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z6572,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3661,Z7304,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7365,(R u1 Z15 1)⟩,⟨Z951,(R Z5044 u76 76),Z951,Z951⟩,⟨(R Z2108 u42 42),(R (R Z5783 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),Z6620,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,Z7587,(R u1 Z201 1)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R (R Z5155 u36 36) u100 100),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2319,(R Z6030 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6746 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4766,Z7709,Z459⟩,⟨Z1499,(R (R Z5465 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z6163 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R Z6897 u70 70) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4901,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1811,Z5628,Z1811,Z1811⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6464 u28 28),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3545,(R Z7080 u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7393 u110 110) u118 118),(R u1 Z42 1)⟩,⟨(R u82 Z999 82),Z5070,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u106 Z2172 106),Z5855,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),(R Z6660 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4316 u90 90),(R (R Z7639 u28 28) u110 110),(R u15 Z308 15)⟩,⟨Z1294,Z5192,Z1294,Z1294⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6066 u70 70),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3201,Z6790,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),Z4812,Z7731,(R u15 Z519 15)⟩,⟨(R u86 Z1534 86),Z5505,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z6268,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,(R Z6968 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4952 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1905 102),Z5683,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),Z6500,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3578,Z7120,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,Z7453,(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R Z5107 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,Z5930,Z2212,Z2212⟩,⟨Z3099,Z6688,Z3099,Z3099⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4516 u36 36) u100 100),(R (R Z7663 u28 28) u110 110),(R u24 Z356 24)⟩,⟨Z1382,(R (R Z5271 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2479,(R Z6092 u70 70),Z2479,Z2479⟩,⟨(R u63 Z3239 63),Z6834,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z590 u28 28),Z4836,Z7818,(R Z590 u28 28)⟩,⟨Z1644,(R Z5531 u90 90),Z1644,Z1644⟩,⟨Z2669,Z6312,Z2669,Z2669⟩,⟨Z3380,(R Z6989 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4973 u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2006,(R (R Z5714 u36 36) u100 100),Z2006,Z2006⟩,⟨(R Z2910 u88 88),(R Z6555 u110 110),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3632,(R Z7163 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z162,Z3860,(R Z7485 u110 110),Z162⟩,⟨(R Z1179 u88 88),(R (R Z5128 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2261,Z5998,Z2261,Z2261⟩,⟨Z3118,(R Z6716 u70 70),Z3118,Z3118⟩⟩,⟨⟨Z406,(R Z4743 u76 76),(R Z7679 u28 28),Z406⟩,⟨Z1447,(R Z5430 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2521 49),Z6132,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3260 127),(R Z6872 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4864 u36 36) u100 100),Z7847,(R u79 Z659 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5578 u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2699 u100 100),Z6410,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3456,(R Z7026 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5008 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5752,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R Z6588 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3668,Z7331,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,Z7378,(R u65 Z21 65)⟩,⟨Z962,(R Z5049 u76 76),Z962,Z962⟩,⟨(R u106 Z2115 106),(R (R Z5787 u36 36) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),Z6631,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4028,Z7615,(R u65 Z237 65)⟩,⟨Z1259,Z5169,Z1259,Z1259⟩,⟨(R Z2342 u110 110),(R Z6039 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3166 127),Z6768,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,Z4771,Z7715,Z471⟩,⟨Z1504,(R (R Z5470 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2570 113),Z6234,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3296 127),(R (R Z6920 u28 28) u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4910 u76 76),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1815 u100 100),Z5647,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6474 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,Z7106,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7411 u28 28),(R u65 Z65 65)⟩,⟨Z1006,Z5091,Z1006,Z1006⟩,⟨(R u106 Z2182 106),Z5860,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),Z6671,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4364,(R Z7647 u28 28),(R u15 Z320 15)⟩,⟨(R (R Z1309 u18 18) u28 28),(R Z5222 u90 90),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,(R Z6816 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4816 u36 36) u90 90) u100 100),Z7762,(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),(R Z5510 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2633 113),(R Z6279 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R (R Z6972 u28 28) u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z5698,Z1923,Z1923⟩,⟨Z2870,(R Z6519 u110 110),Z2870,Z2870⟩,⟨Z3593,Z7125,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R Z7466 u118 118),(R u65 Z118 65)⟩,⟨Z1064,(R Z5112 u90 90),Z1064,Z1064⟩,⟨Z2223,(R Z5956 u70 70),Z2223,Z2223⟩,⟨Z3106,(R (R Z6696 u110 110) u118 118),Z3106,Z3106⟩⟩,⟨⟨Z366,(R (R Z4579 u36 36) u100 100),(R Z7667 u28 28),Z366⟩,⟨Z1390,(R (R Z5275 u36 36) u100 100),Z1390,Z1390⟩,⟨(R Z2502 u110 110),(R Z6099 u70 70),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3248 127),Z6838,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4846,(R Z7825 u118 118),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),(R Z5539 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2678,Z6323,Z2678,Z2678⟩,⟨Z3417,(R Z7006 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,Z5730,Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6560,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3639,(R (R Z7168 u110 110) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3866,(R Z7567 u28 28),(R Z167 u36 36)⟩,⟨(R u24 Z1188 24),(R (R Z5138 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2269 106),Z6008,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3122,(R Z6726 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u1 Z423 1),(R Z4749 u76 76),(R (R (R Z7683 u28 28) u110 110) u118 118),(R u1 Z423 1)⟩,⟨Z1470,Z5439,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z6877,Z3264,Z3264⟩⟩,⟨⟨Z677,Z4877,Z677,Z677⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5585 u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2707 49),Z6428,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R (R Z7031 u70 70) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u102 Z2059 102),(R (R Z5765 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2969,(R Z6595 u118 118),Z2969,Z2969⟩,⟨Z3686,(R Z7337 u28 28),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,Z7382,(R u65 Z28 65)⟩,⟨(R Z967 u81 81),(R Z5053 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2125,Z5826,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6642,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4065 u76 76) u90 90),(R (R Z7628 u110 110) u118 118),(R Z268 u22 22)⟩,⟨Z1274,Z5180,Z1274,Z1274⟩,⟨Z2347,(R Z6051 u70 70),Z2347,Z2347⟩,⟨Z3185,Z6776,Z3185,Z3185⟩⟩,⟨⟨(R Z484 u42 42),Z4781,(R Z7721 u118 118),(R Z484 u42 42)⟩,⟨Z1512,Z5486,Z1512,Z1512⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6246 u28 28),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3300 127),(R Z6931 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4917 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1886,Z5651,Z1886,Z1886⟩,⟨(R u127 Z2834 127),(R Z6484 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3563,(R Z7111 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7426 u28 28),Z88⟩,⟨Z1016,Z5098,Z1016,Z1016⟩,⟨(R u106 Z2186 106),Z5867,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3082,(R Z6676 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),(R Z4391 u90 90),(R Z7651 u28 28),(R u79 Z335 79)⟩,⟨Z1341,(R Z5231 u90 90),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6080 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6821 u28 28),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z567,(R Z4822 u90 90),(R Z7768 u118 118),Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5518 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6286 u118 118),Z2645,Z2645⟩,⟨Z3355,(R (R Z6976 u28 28) u70 70),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),(R Z4963 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118),Z5703,(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118)⟩,⟨(R u24 Z2875 24),Z6538,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3601,Z7136,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,Z7473,(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R (R Z5117 u36 36) u100 100),(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118)⟩,⟨Z2237,Z5972,Z2237,Z2237⟩,⟨Z3110,(R Z6703 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z386,(R Z4733 u76 76),(R (R Z7671 u28 28) u118 118),Z386⟩,⟨Z1427,Z5308,Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z6108,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R Z6852 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z643,Z4853,(R Z7830 u118 118),Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,Z6332,Z2686,Z2686⟩,⟨Z3433,(R Z7015 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2028,Z5743,Z2028,Z2028⟩,⟨(R u113 Z2940 113),Z6566,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3645,(R Z7172 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3875,(R Z7573 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1192 24),Z5145,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6016 u110 110),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),(R Z6730 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4755,(R (R Z7687 u28 28) u118 118),(R u65 Z440 65)⟩,⟨Z1480,(R (R Z5444 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z6881 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,Z4892,Z690,Z690⟩,⟨(R Z1786 u36 36),Z5603,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6447,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R (R Z7036 u70 70) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z934,(R (R (R Z5018 u36 36) u76 76) u100 100),Z934,Z934⟩,⟨(R u102 Z2071 102),(R (R Z5775 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2980,Z6607,Z2980,Z2980⟩,⟨Z3692,(R (R Z7341 u28 28) u118 118),Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35486 ok35486)
