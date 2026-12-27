import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s30154 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 9297996766251510611992) (lf 6509830161) (lf 6509830161)) (node (lf 7583965257) (lf 1062972118612672548) (lf 7583965257) (lf 7583965257)) (node (lf 7584211023) (lf 8560226080294565445652) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174032212100) (lf 927831143100301328) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189349415) (lf 11677532206) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295802005) (lf 891820484734795844) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 8707800041680603316260) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475160) (lf 1135001672419442732) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241820701) (lf 1099005867393450088) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 990893079265738800) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416458905) (lf 6346364587667236257808) (lf 12416458905) (lf 12416458905)) (node (lf 1035945575395639430) (lf 1004392885984198664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 9003074032256896827400) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 9003056044246666379320) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 3020201989) (lf 94568469331996) (lf 3020201989) (lf 3020201989)) (node (lf 1728595) (lf 1004423674323501094) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 8707610890496253411364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537279627) (lf 927848735823216664) (lf 10537279627) (lf 10537279627)) (node (lf 1369121227842879504) (lf 136351925076026) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804116164807) (lf 909835982755938374) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130793) (lf 9002812839971183280166) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525670547) (lf 954870335869190202) (lf 117108525670547) (lf 117108525670547)) (node (lf 2072763) (lf 100062001168438) (lf 2072763) (lf 2072763)) (node (lf 778331) (lf 738665108900970504) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1044946171204288560) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 6862963493724590800912) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 1062924286098661384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 8707610881700160389140) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 8560235113882099269700) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 774704904257503260) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 1062942977796333610) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 936838887815643172) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 5301985295) (lf 5301985295)) (node (lf 7852154901) (lf 14227996756) (lf 7852154901) (lf 7852154901)) (node (lf 67626072629275) (lf 990902975072010314) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 1062942977795948586) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 981897981551394894) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 119853210615880) (lf 581699) (lf 581699)) (node (lf 843811) (lf 8707628889501600137224) (lf 843811) (lf 843811)) (node (lf 2105593) (lf 8707691962986127622194) (lf 2105593) (lf 2105593))) (node (node (lf 14832378013) (lf 963849491537641488) (lf 14832378013) (lf 14832378013)) (node (lf 7315628113) (lf 909808494965243924) (lf 7315628113) (lf 7315628113)) (node (lf 136355080093924) (lf 1062930883168043028) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178821) (lf 9003056051943247773766) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 1134992876326617116) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135043605) (lf 936846585403932722) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 9002839860469435924516) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429036952849072136) (lf 1335392) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 783720899605282860) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 990907373118521426) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227553884) (lf 8117477213021594533930) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330428896601853558792) (lf 117660831318102) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026937276495052932) (lf 116555749523540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 7674728341350577111096) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 10201137176) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297862) (lf 1004400584444756004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 8560117993903508357140) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 9003056057440805912656) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 7822347312344609701912) (lf 10805780625) (lf 10805780625)) (node (lf 7583965201) (lf 122606686961702) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 8707809040083765051412) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 89619862126608) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 136351119769646) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206549) (lf 936856481008582724) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 8560280132286187012132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957909018) (lf 8043735273822407524396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 6272559592575707807752) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 909834881834975280) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 94567664025616) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 801715506838388744) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 6567779561946705330196) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 8707755023276515573828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 10469572636) (lf 125355399856260) (lf 125355399856260)) (node (lf 102157552558725185994768402) (lf 1062972118746890278) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991730552880) (lf 7305676355290286866468) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11611119761) (lf 107212585041944) (lf 11611119761) (lf 11611119761)) (node (lf 1466419) (lf 14362001480) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 945864779774967878) (lf 16711868569) (lf 16711868569)) (node (lf 17249018101) (lf 8560226090190170095654) (lf 17249018101) (lf 17249018101))) (node (node (lf 117108525670533) (lf 107214866874426) (lf 117108525670533) (lf 117108525670533)) (node (lf 2072749) (lf 1116994970222919738) (lf 2072749) (lf 2072749)) (node (lf 1827031) (lf 7453223270889304653832) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 990906273405468720) (lf 2023647) (lf 2023647))) (node (node (lf 1279039888305635348) (lf 7895981161854204739600) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 981897982089117834) (lf 1004392886789505044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 6789167512429386874900) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 8707854102468317904964) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 837755300114546716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206032956583854226) (lf 111057050353712) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 1062939679261065252) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 1116999920441557020) (lf 13892722831) (lf 13892722831)) (node (lf 7852040213) (lf 14362214486) (lf 7852040213) (lf 7852040213)) (node (lf 121510733439131) (lf 1062960569982378058) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 7453313361573549899818) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 113262784806990) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 136347495825480) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 936823494652854280) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8560172053591711318066) (lf 3219847) (lf 3219847))) (node (node (lf 1810589) (lf 85772107743256) (lf 1810589) (lf 1810589)) (node (lf 43435743043599) (lf 945837291984273428) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 7305712375291212873748) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 8560235117180634153034) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351106279510458404) (lf 102266124582956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916741) (lf 1099000916571226162) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982863572) (lf 8560172045895129923620) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10805715081) (lf 1597552) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277846) (lf 7896026213243641315372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241869909) (lf 1062964968028889170) (lf 6241869909) (lf 6241869909)) (node (lf 16980599021) (lf 8560226092389193351210) (lf 16980599021) (lf 16980599021))) (node (node (lf 101715094462613) (lf 119859854573658) (lf 101715094462613) (lf 101715094462613)) (node (lf 56630687948871) (lf 117655261151318) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 9002893914660080746552) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 10201464856) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 1004411579561197604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194605) (lf 7674728321559367811092) (lf 7584194605) (lf 7584194605)) (node (lf 3211601) (lf 9003056058540317540434) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 8043735262827291246616) (lf 319523) (lf 319523)) (node (lf 62128917192721) (lf 1004410480183771174) (lf 62128917192721) (lf 62128917192721)) (node (lf 1076488969238724782) (lf 9003001981259928535060) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269899) (lf 1116999919636250640) (lf 1269899) (lf 1269899)) (node (lf 130853629149350) (lf 12214730806) (lf 130853629149350) (lf 130853629149350)) (node (lf 65426781003847) (lf 990899676537126980) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 9003056033251550101540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677893651) (lf 927848737836482614) (lf 1677893651) (lf 1677893651)) (node (lf 16845856947) (lf 963864884700430380) (lf 16845856947) (lf 16845856947)) (node (lf 138553297944788) (lf 7305577260705321746440) (lf 138553297944788) (lf 138553297944788)) (node (lf 974959) (lf 1044942872669356080) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 9664266256) (lf 10537361555) (lf 10537361555)) (node (lf 57729796874309) (lf 891787499385962504) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 7674584206371291693076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 8117477227315245695044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 119857237147676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410953392339) (lf 882798991828877354) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 8560054952304818077732) (lf 7852679219) (lf 7852679219))) (node (node (lf 94568470151306) (lf 10940022812) (lf 94568470151306) (lf 94568470151306)) (node (lf 1089971177395601554) (lf 16643981384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136353804877976) (lf 1044943972181205062) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712114361) (lf 9003074048749571244070) (lf 16712114361) (lf 16712114361))) (node (node (lf 954846693886673028) (lf 116559171977288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516151) (lf 113256140750920) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 8707601867903835865096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1098993765584617520) (lf 8658067577) (lf 8658067577))) (node (node (lf 1279072873654468628) (lf 9297933711458680799248) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5436432453) (lf 81370236190740) (lf 5436432453) (lf 5436432453)) (node (lf 66528037642313) (lf 9002776801278559600660) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506487) (lf 9003074065242245660740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 129204361732267) (lf 85769423749148) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 122610311200816) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131093) (lf 7305712384087305895972) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706439) (lf 11678277678) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 136354072559706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 990906273606893648) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 7674728333653995716650) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 981901280086278228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5704851525) (lf 8043744299713359953998) (lf 5704851525) (lf 5704851525)) (node (lf 1925351) (lf 8117369107938839773192) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9002947954557074407474) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 8043483061248158040088) (lf 778273) (lf 778273)) (node (lf 131405666967755) (lf 1044916484390510612) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 8707664924895688933396) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 9003002010946742485066) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417387) (lf 117659287601196) (lf 1417387) (lf 1417387)) (node (lf 134705007206611) (lf 1004411580903374904) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 878301994438541356) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 9297978762848117375020) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 1044957723861254236) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050869) (lf 9003074050948594499626) (lf 17249050869) (lf 17249050869))) (node (node (lf 12416393367) (lf 13087146080) (lf 12416393367) (lf 12416393367)) (node (lf 98531217785703672605851654) (lf 138546787516512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 8117504215927661133832) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8117504242315940200504) (lf 3375389) (lf 3375389))) (node (node (lf 1826967) (lf 7822194189957278826520) (lf 1826967) (lf 1826967)) (node (lf 7583965263) (lf 1004417077119418404) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590573) (lf 8707745989688981749780) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342673) (lf 9003074078436385194076) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 9298140881439586730008) (lf 1368227) (lf 1368227)) (node (lf 14027440272) (lf 936839988334166054) (lf 14027440272) (lf 14027440272)) (node (lf 62129722695761) (lf 747687701318516772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 878297595049787416) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365777) (lf 116560715481146) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650899) (lf 1062957271447494724) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 909818389160394790) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5704491029) (lf 107214598307894) (lf 5704491029) (lf 5704491029)) (node (lf 102816351084699) (lf 1116987273641721900) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 8559955857719852957704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105595) (lf 1044943972181000240) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 9664593936) (lf 12550627475) (lf 12550627475)) (node (lf 12101532530700077023300) (lf 945830694914506760) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274535) (lf 747678905225494548) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 8560226106682844512324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 138548935098396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410819158163) (lf 990885382885965866) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 828752495148138532) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 3154255887) (lf 3154255887)) (node (lf 3825623061) (lf 13825343566) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 1099000917913403462) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 909820588183650346) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691192343) (lf 13087146056) (lf 3691192343) (lf 3691192343)) (node (lf 2105505) (lf 116555749425224) (lf 2105505) (lf 2105505)) (node (lf 942181) (lf 7305676339897124077576) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 1099005860212703280) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286299) (lf 79171280240656) (lf 1286299) (lf 1286299)) (node (lf 7315480645) (lf 882786897200971796) (lf 7315480645) (lf 7315480645)) (node (lf 13282196226605860028488) (lf 936830091722620948) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506491) (lf 9002947965552190685254) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 9298113862040845713436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 134148203995184) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 9002812838871671652388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44533509398537) (lf 1335368) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957911) (lf 16912449632) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1062963868517261392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 8560181056392919564330) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 116561319690324) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 1117005965339525198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 9003001997752602951730) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 94568200896536) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 1098959680724262932) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 7453313349478921994260) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 9002956978249003581520) (lf 3162443) (lf 3162443)))) (node (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218149) (lf 136350985551916) (lf 15906218149) (lf 15906218149)) (node (lf 14832804037) (lf 990893079467360312) (lf 14832804037) (lf 14832804037)) (node (lf 16712130803) (lf 8560199067492894195748) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 878301994572759086) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 927836086473392172) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 1099000919389798492) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 1044932977064558640) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101715094446217) (lf 136352529055856) (lf 101715094446217) (lf 101715094446217)) (node (lf 118211393151111) (lf 122608834625599) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564517) (lf 8707854069482969071624) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 9002956965054864048184) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 819738702581776408) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 1004423674189283364) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554371817644) (lf 7674755343157132083220) (lf 138554371817644) (lf 138554371817644)) (lf 3277139))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 10805813401) (lf 83569326751768) (lf 10805813401) (lf 10805813401)) (node (lf 5436416017) (lf 1098968476817285156) (lf 5436416017) (lf 5436416017)) (node (lf 7584210991) (lf 8707800032884510294036) (lf 7584210991) (lf 7584210991))) (node (node (lf 83572078723204) (lf 927848735286345744) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941189316623) (lf 116559910174766) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416725) (lf 1004411581708681284) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 9002947946860493013028) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 981891932828155950) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 927836087681400876) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1099008059235991647) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 1062950674377408560) (lf 1056891) (lf 1056891))) (node (node (lf 12416393353) (lf 6715299469142098378768) (lf 12416393353) (lf 12416393353)) (node (lf 8486466157489704943750) (lf 747672311309844488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241445) (lf 6125057704176870785044) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 9003074058645175894072) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 95667980976156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033618231379) (lf 1044926379995160614) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 765702099828031524) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11611021451) (lf 963859940656201752) (lf 11611021451) (lf 11611021451)) (node (lf 11216124826914795126800) (lf 138550948364346) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798001593970114710) (lf 1004413780866187334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 7674728331454972461094) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657349) (lf 963877535123947578) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980074669) (lf 100063074910262) (lf 16980074669) (lf 16980074669)) (node (lf 778327) (lf 6567779555349635563528) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1062960569982206000) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 774698305577123856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 1098953083654496264) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 9002758786880050085908) (lf 15638257831) (lf 15638257831)) (node (lf 3211569) (lf 8707809066472044118084) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 9150359765465805717532) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 1098971775352168490) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 945846087204601892) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 9731956875) (lf 9731956875)) (node (lf 3825508373) (lf 136353669906516) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357961242) (lf 1004423676739420234) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1098971775351783466) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 113260637192270) (lf 12282175639) (lf 12282175639)) (node (lf 614467) (lf 119854284357704) (lf 614467) (lf 614467)) (node (lf 942187) (lf 882780298319101960) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371))) (node (node (lf 1286293) (lf 981863890047156240) (lf 1286293) (lf 1286293)) (node (lf 7315628101) (lf 1004413777510744084) (lf 7315628101) (lf 7315628101)) (node (lf 16644907238) (lf 1098959680723877908) (lf 16644907238) (lf 16644907238)) (node (lf 3195205) (lf 8117504252211544850506) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416811) (lf 1134992876326748188) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308438262509879364) (lf 990889780932476978) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461525) (lf 7305793448880598712356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035389090458612408328) (lf 1597536) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 135801968418983) (lf 9150368781461153497132) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1004423677276291154) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025498824900700) (lf 8560199070791429079082) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10330428900450345598984) (lf 1117010368419266646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026937276495052932) (lf 1117009263874277460) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1597603) (lf 8707745983091911983112) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 7748515317645549535288) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 116558433779736) (lf 1319063) (lf 1319063)) (node (lf 8191291231262545068174) (lf 882795693293994020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501035) (lf 8707691946493453205524) (lf 8389501035) (lf 8389501035)) (node (lf 3359055) (lf 9003074071839315427408) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 1319065) (lf 927825092565123096) (lf 1319065) (lf 1319065)) (node (lf 62128917192777) (lf 1004400584578973734) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 9002956945263654748180) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 107212048171024) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 138550143057966) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 1004417079266902084) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 8707854084876131860516) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 954857685445673004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733455517) (lf 6567707497755597504520) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 936856480001851440) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 95667175669776) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874311) (lf 828737104602660872) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 6789140490831622602772) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 9002902928456405270596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 113260167282716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102158438002440724053245970) (lf 1098969576328912934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279994892218925104) (lf 7453250307880231714852) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 774704907479498884) (lf 107212585173016) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 3959873587) (lf 14630469704) (lf 3959873587) (lf 3959873587)) (node (lf 16711852185) (lf 1004418178912763974) (lf 16711852185) (lf 16711852185)) (node (lf 141303956283577) (lf 8707800042780114944038) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 702645114753925252) (lf 1116999922454822970) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 2072733) (lf 1135009369000837178) (lf 2072733) (lf 2072733)) (node (lf 1827023) (lf 7674584199774221926408) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 1044949469739221040) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875818004) (lf 774698307187736592) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053955576127045770) (lf 747678908379611156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 7453250299084138692628) (lf 16577781927) (lf 16577781927)) (node (lf 3506485) (lf 9003002007648207601732) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 9150422815860589019164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 114355585286192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 1098968476816900132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 11745222795) (lf 11745222795)) (node (lf 1387172460663029780) (lf 136353804124246) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 138003542139083) (lf 1062972121162809418) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 8707691958588081111082) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 1117005970372755534) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 138546787516488) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044909887320358920) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 9002893911361545863218) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 6346382606463792283672) (lf 270363) (lf 270363)) (node (lf 100949364644900102929465358) (lf 1004418175557320724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 7674647256766074994708) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 9002956974950468698186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1351139265060642858) (lf 11543314476) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 16443416787) (lf 882806688410271800) (lf 16443416787) (lf 16443416787)) (node (lf 1117027414004498644) (lf 8707745998485074772004) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14026940553) (lf 16644595832) (lf 14026940553) (lf 14026940553)) (node (lf 1107986675685179542) (lf 8043600165833586163756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605909) (lf 1098993765584724050) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 8707800044979138199594) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268893333) (lf 1117012567442522202) (lf 10268893333) (lf 10268893333)) (node (lf 47834057990151) (lf 119854284406874) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 8560181064089500958776) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 136349643374616) (lf 1269903) (lf 1269903)) (node (lf 1712209) (lf 909817291058266148) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 7748515297854340235284) (lf 8389501029) (lf 8389501029)) (node (lf 3244369) (lf 9003074072938827055186) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 954846690329395224) (lf 352291) (lf 352291)) (node (lf 101553901350691461298454544) (lf 1004411579695415334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946225) (lf 8707908119275567382548) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400971) (lf 878287699444989976) (lf 1400971) (lf 1400971)) (node (lf 130853629149326) (lf 136351656640566) (lf 130853629149326) (lf 130853629149326)) (node (lf 12618104422856248672278) (lf 1004423676336767044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 9003074047650059616292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946361877) (lf 954870335600754742) (lf 1946361877) (lf 1946361877)) (node (lf 12550758555) (lf 9150548925446248644652) (lf 12550758555) (lf 12550758555)) (node (lf 121510666338460) (lf 7453151213295266594824) (lf 121510666338460) (lf 121510666338460)) (node (lf 974943) (lf 1062957271447273520) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 113259361976336) (lf 10537361547) (lf 10537361547)) (node (lf 44535120437257) (lf 1004411577682149384) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 8560199085085080240196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 10469769244) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 1004411579963850794) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 8707628904894762926116) (lf 7718199347) (lf 7718199347))) (node (node (lf 94568470102148) (lf 13087506460) (lf 94568470102148) (lf 94568470102148)) (node (lf 1089973376418857106) (lf 16912449608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136353804877976) (lf 1062958370959122502) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249018089) (lf 828755793683021866) (lf 17249018089) (lf 17249018089))) (node (node (lf 954848892909928580) (lf 119859854393416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516143) (lf 963886874261880904) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 9002749773083725561864) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 1062970465587003440) (lf 8658067569) (lf 8658067569))) (node (node (lf 1279072873855819796) (lf 783705504831881232) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 6241787979) (lf 122605479002132) (lf 6241787979) (lf 6241787979)) (node (lf 108807751488355205487820872) (lf 801722100888240148) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522871) (lf 8560199086184591867974) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 1116978477548503068) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 127550328922160) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 7674647265562168016932) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892968591) (lf 12215148598) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 1004423677142073424) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 8560172049193664806954) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253401) (lf 116554675683363) (lf 1253401) (lf 1253401)) (node (lf 4899512325) (lf 963883576398102606) (lf 4899512325) (lf 4899512325)) (node (lf 1990887) (lf 9002812823478508863496) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 9002956961756329164850) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 702645111196188696) (lf 221207) (lf 221207)) (node (lf 114912858300559) (lf 1044957719029415956) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 9002812830075578630164) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 9003056054142271029322) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906218155) (lf 119858310889516) (lf 15906218155) (lf 15906218155)) (node (lf 121510330785941) (lf 909828286174543928) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 8707755005684329529380) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 954857689941966892) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 7822257251347178405932) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 1062970465587028060) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 828760191729549360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88520954912905) (lf 136352529055840) (lf 88520954912905) (lf 88520954912905)) (node (lf 98531217821732469624815622) (lf 1135043453861691504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 8560226073697495678984) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 8560226100085774745656) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 8043555118842196099096) (lf 1826959) (lf 1826959)) (node (lf 53331750412361) (lf 945846088077295652) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554371817700) (lf 9002893894868871446548) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162451) (lf 9003074085033454960744) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1134990677303361560) (lf 1400995) (lf 1400995)) (node (lf 14027440272) (lf 1004417077253636134) (lf 14027440272) (lf 14027440272)) (node (lf 62129722695729) (lf 7453232293481722200100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 119859250413626) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134423) (lf 1062972120760156228) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554793) (lf 936839987327270950) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980732527781374738436) (lf 107214598438966) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126002723126591642) (lf 1135001672419639340) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553297895580) (lf 8707529810309797806088) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105591) (lf 1062958370958917680) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 136349106503696) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 990866691188293640) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 6567788569145960087572) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 8707800059272789360708) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 6715389547731715719196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361377491) (lf 1004423674591936554) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 882795691481890852) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 878304192388087836) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 136353267253326) (lf 7852204083) (lf 7852204083)) (node (lf 51133398278219) (lf 936859779543466058) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 936842186350526506) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838675991) (lf 136352529055816) (lf 5838675991) (lf 5838675991)) (node (lf 17181376672) (lf 1117009263874179144) (lf 17181376672) (lf 17181376672)) (node (lf 876647) (lf 7453250292487068925960) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 1099008059235991600) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345243) (lf 79172353982480) (lf 14832345243) (lf 14832345243)) (node (lf 7315628107) (lf 1004410478975811604) (lf 7315628107) (lf 7315628107)) (node (lf 136355080093924) (lf 945837291111579668) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522875) (lf 8707854103567829532742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 981870487116922908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 134155384815664) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 7674674287159932289060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389081661512728584) (lf 589891) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 16643981424) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1062972121565462608) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 8707755008982864412714) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84626873552489231146975240) (lf 1117009268907638868) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 125358554259650) (lf 963886874932985940) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925315) (lf 9002839845076273135624) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217))) (node (node (lf 778263) (lf 95667712540696) (lf 778263) (lf 778263)) (node (lf 113813078204559) (lf 1099000914557960212) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 7674674278363839266836) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 8560280156475442823248) (lf 3195211) (lf 3195211)))) (node (node (node (lf 84122371432581) (lf 13087408144) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218149) (lf 138550008840236) (lf 15906218149) (lf 15906218149)) (node (lf 16443482325) (lf 1044936275599810616) (lf 16443482325) (lf 16443482325)) (node (lf 16712130791) (lf 8707773020082839044132) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 878304193596047406) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 94564443029548) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 1062977062656868447) (lf 6510321693) (lf 6510321693)) (node (lf 16980549869) (lf 1062947375842476080) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268876937) (lf 138551552344176) (lf 10268876937) (lf 10268876937)) (node (lf 1035945575865442498) (lf 666607518017028104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6778560549) (lf 9003001974662858768392) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 8560280143281303289912) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 837753098406936600) (lf 6509830173) (lf 6509830173)) (node (lf 53331750412305) (lf 1044925280483532836) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413930598572) (lf 8560199058696801173524) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293523))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 83570400493592) (lf 10805813393) (lf 10805813393)) (node (lf 7584096337) (lf 1099000915631702052) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 9002947938064399990804) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572548509830) (lf 963877532305375248) (lf 83572548509830) (lf 83572548509830)) (node (lf 91277957943850287122169870) (lf 11677728814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 909834883244310596) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 8707809048879858073636) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 107214061436974) (lf 12013756563) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 927836088755142700) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389369885) (lf 6051198663690790535176) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 1098979471933243440) (lf 1056887) (lf 1056887))) (node (node (lf 6789122479188201341064) (lf 9150269686876188377104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 44535120453701) (lf 1004393985495842824) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 6272631656766815633428) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 7674737355146901635140) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 100066027552796) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033618214931) (lf 1044957720237375526) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225344864161882050265136) (lf 6567806592340562624548) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537279621) (lf 963877532842246168) (lf 10537279621) (lf 10537279621)) (node (lf 1369155862660497424) (lf 13825065032) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16711868629) (lf 936857580520210502) (lf 16711868629) (lf 16711868629)) (node (lf 16712130745) (lf 8560199068592405823526) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525703317) (lf 981891933633462330) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980074653) (lf 1116992771199991862) (lf 16980074653) (lf 16980074653)) (node (lf 778319) (lf 7231862342004387381256) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1098989367538040880) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 7600833256674315042832) (lf 1286173) (lf 1286173)) (node (lf 120410416439435) (lf 1099000913752653832) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911047) (lf 765693303735009300) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 9002956971651933814852) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 25841543503883) (lf 9297933718055750565916) (lf 25841543503883) (lf 25841543503883)) (node (lf 8043744303020015894674) (lf 107758515421232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 990882084149395492) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 107212853477404) (lf 9731956871) (lf 9731956871)) (node (lf 7852204069) (lf 138552693194836) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608357357895706) (lf 1044946171204460618) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 7453286339975785627690) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429659287) (lf 113262784675918) (lf 14429659287) (lf 14429659287)) (node (lf 680003) (lf 7516979272) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 891787497708060680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 7674728338052042227762) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 981863891120898064) (lf 14832345237) (lf 14832345237)) (node (lf 1695823) (lf 936830092729516052) (lf 1695823) (lf 1695823)) (node (lf 16644907236) (lf 6789203541226405904404) (lf 16644907236) (lf 16644907236)) (node (lf 3260741) (lf 8560226109981379395658) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 95669054717996) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879316) (lf 1044957721042681906) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040563618513108) (lf 7674728330355460833316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956873) (lf 1335408) (lf 9731956873) (lf 9731956873)) (node (lf 828762948696850582) (lf 6863008545114027376684) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057755) (lf 1044950569250971730) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 8707773023381373927466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345582600) (lf 1135024766928781398) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630279) (lf 1135023662652194900) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9002893888271801679880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 8117450199120411656248) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 119856968712216) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297806) (lf 1004410480049553444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389533805) (lf 9002839851673342902292) (lf 8389533805) (lf 8389533805)) (node (lf 3408207) (lf 8707854110164899299410) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 927825093638864920) (lf 1319057) (lf 1319057)) (node (lf 53331750363153) (lf 1004403883113906214) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 8560280123490093989908) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 89619862257680) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 12214403126) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 945863680263340100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 9003001990056021557284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 12550824107) (lf 9150539918246993887276) (lf 12550824107) (lf 12550824107)) (node (lf 139103053766813) (lf 6789068426640514777096) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 945863679390810160) (lf 1007727) (lf 1007727))) (node (node (lf 6107127819) (lf 100065222246416) (lf 6107127819) (lf 6107127819)) (node (lf 44535120453641) (lf 882780300131205128) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 7231862348601457147924) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 7674755369545411149892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 7674611236765148987428) (lf 1990771) (lf 1990771))) (node (node (lf 85771571773572) (lf 1116999920173121560) (lf 85771571773572) (lf 85771571773572)) (node (lf 837769598262853778) (lf 786504) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644751572) (lf 990900776048754758) (lf 16644751572) (lf 16644751572)) (node (lf 16712114409) (lf 9003001991155533185062) (lf 16712114409) (lf 16712114409))) (node (node (lf 7822122132367603810436) (lf 1135014320964337722) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138550948757660) (lf 1135009369001164858) (lf 138550948757660) (lf 138550948757660)) (node (lf 12987084341976450695248) (lf 8117306057544056471560) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153058960071049438) (lf 1062963868517138480) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10478164982626875818004) (lf 774698308261478416) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173196812426) (lf 1004393986301149204) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 8117333085738890510356) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 8707908145663846449220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 102816082665643) (lf 9297996768450533867548) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 115455096930352) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 6789203550022498926628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 11544059948) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 14630518874) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1098989367538212938) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 7305793452179133595690) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1135043453861691464) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1062924286098276360) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 6862891440528599253016) (lf 270359) (lf 270359)) (node (lf 100949364644900102929432590) (lf 990873288258060308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 7748434233061047418900) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 8560280153176907939914) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209159) (lf 3383707) (lf 40133852209159) (lf 40133852209159)) (node (lf 11611234469) (lf 113261241024556) (lf 11611234469) (lf 11611234469)) (node (lf 14295916693) (lf 1004410481391730744) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513980628) (lf 9002893903664964468772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14027071633) (lf 16912769148) (lf 14027071633) (lf 14027071633)) (node (lf 1107986125593821334) (lf 819749696624312364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369947) (lf 1099000918718709842) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 9003001993354556440618) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094462601) (lf 1135026965952036954) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217821735768226848834) (lf 1117012562409160794) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 9002902921859335503928) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 138548666662936) (lf 1826971) (lf 1826971)) (node (lf 5436465225) (lf 1004413778584485924) (lf 5436465225) (lf 5436465225)) (node (lf 8389500973) (lf 8117450179329202356244) (lf 8389500973) (lf 8389500973)) (node (lf 3260753) (lf 8707908158857985982556) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 9298113859841822457880) (lf 417827) (lf 417827)) (node (lf 1712334) (lf 909818390569893926) (lf 1712334) (lf 1712334)) (node (lf 62129856913489) (lf 9003056024455457079316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 10939990040) (lf 1663115) (lf 1663115)) (node (lf 130853629116558) (lf 138550679928886) (lf 130853629116558) (lf 130853629116558)) (node (lf 12618104422856248573974) (lf 1044942872669577284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 765703199339659302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190542357) (lf 963877534855512118) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856939) (lf 981879283209945132) (lf 16845856939) (lf 16845856939)) (node (lf 1135028616763703452) (lf 7674512142180183867400) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 909407) (lf 1098986069003108400) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 116557896908816) (lf 12550643867) (lf 12550643867)) (node (lf 57729259970569) (lf 909801897895477256) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 8707601874500905631764) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 7748569367438147846212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 10469900316) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 936842187357421610) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 9002776810074652622884) (lf 16577896691) (lf 16577896691))) (node (node (lf 94568470151300) (lf 878296495806578716) (lf 94568470151300) (lf 94568470151300)) (node (lf 8929061901273685835922) (lf 116562057658446) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751512) (lf 1062972120894373958) (lf 16644751512) (lf 16644751512)) (node (lf 141303956185273) (lf 882798990016774186) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848893111279748) (lf 10939531336) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1515681) (lf 981901273039798344) (lf 1515681) (lf 1515681)) (node (lf 12987084341976450596896) (lf 765686706665242632) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 1098999263142838320) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361557) (lf 9150404794865009737744) (lf 10537361557) (lf 10537361557)) (node (lf 7315529803) (lf 801722103908155412) (lf 7315529803) (lf 7315529803)) (node (lf 13282160193960349040712) (lf 828743699055116308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 8117504250012521594950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 1134992876326420508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 127558314950704) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 8560090981101837107236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 917600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1044949469739343952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 8707746001783609655338) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 116559172075604) (lf 13745439023113) (lf 13745439023113)) (node (lf 6778691653) (lf 1117005965339394126) (lf 6778691653) (lf 6778691653)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 8560280139982768406578) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 702645112269930520) (lf 221199) (lf 221199)) (node (lf 131405666967751) (lf 1062930883168428052) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 7231952420594004721684) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 9003074068540780544074) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143286557491204) (lf 3539327) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218155) (lf 11543511084) (lf 15906218155) (lf 15906218155)) (node (lf 134704470319301) (lf 936849883938816056) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 9002902910864219226148) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 954870334929666092) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 837764095133827116) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 1062972122370768988) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050861) (lf 882803388063301680) (lf 17249050861) (lf 17249050861))) (node (node (lf 101715631349909) (lf 138549404860512) (lf 101715631349909) (lf 101715631349909)) (node (lf 98531217821735768159698950) (lf 122606552866852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 8707800052675719594040) (lf 3440925) (lf 3440925))) (node (node (lf 999887088542466190) (lf 774702705234247704) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 62127843434569) (lf 1004418176631062564) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598572) (lf 8560181044298291658772) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195219)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1116976278525575192) (lf 1466531) (lf 1466531)) (node (lf 14027440272) (lf 1004418176765280294) (lf 14027440272) (lf 14027440272)) (node (lf 62129722499121) (lf 8117315080136474017828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624369291) (lf 878304192119652376) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 12483035194) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650887) (lf 1098986069003329604) (lf 16577650887) (lf 16577650887)) (node (lf 16712130805) (lf 1062940778772693030) (lf 16712130805) (lf 16712130805))) (node (node (lf 86321931657363) (lf 1116999922186387510) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532077) (lf 1116987273641852972) (lf 1532077) (lf 1532077)) (node (lf 1826911) (lf 9002677715489687502856) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 936859778536783920) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 138548129792016) (lf 12550627467) (lf 12550627467)) (node (lf 6107553867) (lf 1004423672310235144) (lf 6107553867) (lf 6107553867)) (node (lf 16040927463) (lf 6789149498030877360148) (lf 16040927463) (lf 16040927463)) (node (lf 3375405) (lf 9002947964452679057476) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 7600833263271384809500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953375891) (lf 1044928579018416170) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 891802890870849572) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 927848736091652124) (lf 5301723147) (lf 5301723147)) (node (lf 3422855189) (lf 119860995244116) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278171) (lf 1004417079669555274) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 990885382684278826) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 954876383787122766) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 1135023662652096584) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 7674611221371986198536) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 7674674294856513683506) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813397) (lf 927820694518611984) (lf 10805813397) (lf 10805813397)) (node (lf 6241787973) (lf 891794096455729172) (lf 6241787973) (lf 6241787973)) (node (lf 136355080093924) (lf 990873288056373268) (lf 136355080093924) (lf 136355080093924)) (node (lf 3350935) (lf 9003002008747719229510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 9298140883638609985564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 882803389875388466) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 8560118002699601379364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389090457605750792) (lf 1597512) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107859607) (lf 16912449648) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1098992666073096272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619436) (lf 7674755355251759988778) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330320810210796666888) (lf 1135023667417153620) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 116561454579844) (lf 981901273442500692) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925283) (lf 7305793433487435923464) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 9003074055346641010738) (lf 3375377) (lf 3375377))) (node (node (lf 778255) (lf 100065759117336) (lf 778255) (lf 778255)) (node (lf 131405532717199) (lf 1004393987374891044) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 7748461254658811691028) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 9003002014245277368400) (lf 3244363) (lf 3244363)))) (node (node (node (lf 684626317392527492) (lf 878301992559493136) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1941677) (lf 100067235512366) (lf 1941677) (lf 1941677)) (node (lf 14832803989) (lf 1044957721445335096) (lf 14832803989) (lf 14832803989)) (node (lf 16712130775) (lf 8117504231320823922724) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 107214061240366) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 94565516771372) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057693) (lf 1062977070374420584) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 1098976173398310960) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416393365) (lf 1135043458626453624) (lf 12416393365) (lf 12416393365)) (node (lf 963883583311200390) (lf 1004384089891045384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 8707854095871248138296) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 837753101091291160) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 1044957720103157796) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554371768492) (lf 9002920916466635718676) (lf 138554371768492) (lf 138554371768492)) (lf 3342675))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 1319069) (lf 1134990677303164952) (lf 1319069) (lf 1319069)) (node (lf 6510223377) (lf 1004396186532397094) (lf 6510223377) (lf 6510223377)) (node (lf 16040943823) (lf 8117513229723985657876) (lf 16040943823) (lf 16040943823))) (node (node (lf 83572548509828) (lf 981891930814890000) (lf 83572548509828) (lf 83572548509828)) (node (lf 96218744414351) (lf 11677859886) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 1004413780731969604) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 9002956954059747770404) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 107214061568046) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 7896161321232462676012) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105181121531399715726983196) (lf 6124985639985762959368) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056879) (lf 891820483057057840) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 85771570872336) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 74773166424072) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 738671705970737172) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 102265050841116) (lf 125355869642914) (lf 125355869642914)) (node (lf 102158438020456222141603906) (lf 1062940778773078054) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991998988336) (lf 6789167521225479897124) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11611021445) (lf 981891931351760920) (lf 11611021445) (lf 11611021445)) (node (lf 1369155862660481040) (lf 14227767368) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430150809) (lf 1004417079401119814) (lf 14430150809) (lf 14430150809)) (node (lf 141303956283625) (lf 9002920926362240368678) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117108257235077) (lf 107214866743354) (lf 117108257235077) (lf 117108257235077)) (node (lf 1417373) (lf 1135007169977909302) (lf 1417373) (lf 1417373)) (node (lf 1827035) (lf 7305649318299359805448) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 945870276460675120) (lf 2023663) (lf 2023663))) (node (node (lf 51129505521685) (lf 7822194185559232315408) (lf 51129505521685) (lf 51129505521685)) (node (lf 1053962173398212802) (lf 738671709124853780) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 6567806583544469602324) (lf 16040911015) (lf 16040911015)) (node (lf 3309873) (lf 8560280149878373056580) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 58827026554891) (lf 837755297430192156) (lf 58827026554891) (lf 58827026554891)) (node (lf 8929188018558074372242) (lf 122608834625584) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1044925280483147812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 107212853608476) (lf 11745239183) (lf 11745239183)) (node (lf 7852204053) (lf 14362083414) (lf 7852204053) (lf 7852204053)) (node (lf 121510733439179) (lf 1044957722653294666) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 9002812842170206535722) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 113260637323342) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 138546787385416) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 909801896485978120) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8117450195821876772914) (lf 3195139) (lf 3195139))) (node (node (lf 14832345237) (lf 79172354179088) (lf 14832345237) (lf 14832345237)) (node (lf 44535523139655) (lf 1004417076045676564) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 7231925398996240449556) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002947967751213940810) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 100067101294636) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804051) (lf 1098976173398679602) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863588) (lf 8117450188125295378468) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14026940559) (lf 917571) (lf 14026940559) (lf 14026940559)) (node (lf 1107986675685277862) (lf 7822239236948668891180) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555816989) (lf 1044957723190165586) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 9002920928561263624234) (lf 16980599029) (lf 16980599029))) (node (node (lf 84122774184073) (lf 119859854442586) (lf 84122774184073) (lf 84122774184073)) (node (lf 47834058006599) (lf 981902372954128470) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 7674737322161552801800) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 8560172056890246201400) (lf 3375385) (lf 3375385))) (node (node (lf 1826977) (lf 10201333784) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125265038) (lf 891802892548751396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930605) (lf 7305793440084505690132) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457359) (lf 9003002015344788996178) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 9298086838244058185752) (lf 303139) (lf 303139)) (node (lf 62127843385361) (lf 882796792805621798) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040714415) (lf 8707854076080038838292) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171595) (lf 107212048302096) (lf 1171595) (lf 1171595)) (node (lf 96218677297294) (lf 12214599734) (lf 96218677297294) (lf 96218677297294)) (node (lf 1761367) (lf 1004418178778546244) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 8707908128071660404772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944596496403) (lf 107214598111286) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550824091) (lf 9298113870836938735660) (lf 12550824091) (lf 12550824091)) (node (lf 139103053717661) (lf 7231790284410349322248) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007679) (lf 990899676335603760) (lf 1007679) (lf 1007679))) (node (node (lf 6107389979) (lf 102264245534736) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 1004410478170505224) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 7305649324896429572116) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 7748542345840383574084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 117658213859356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 93464864096298) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251))) (node (node (lf 94567664795780) (lf 1135014318682636312) (lf 94567664795780) (lf 94567664795780)) (node (lf 1089973376620322978) (lf 917576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14363033752) (lf 1004423676470984774) (lf 14363033752) (lf 14363033752)) (node (lf 136905641238713) (lf 8707908129171172032550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954848893111279762) (lf 113262784528456) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 516155) (lf 954876376337989704) (lf 516155) (lf 516155)) (node (lf 12986944728738600452128) (lf 8560027915313891016712) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105473) (lf 1098992666072973360) (lf 2105473) (lf 2105473))) (node (node (lf 1279072873855819802) (lf 9150359758868735950864) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8634058124478159274122) (lf 1004396185324437524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 8707628896098669903892) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 9003056050843736145988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 96218878664843) (lf 85768350007324) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995625029) (lf 120952655151152) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 7231925407792333471780) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 13087637548) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 14630649946) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 945870277333106768) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 7453367404769078444074) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 963886881576763476) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 954876377143345230) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 7674647250169005228040) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 9002920932959310135346) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 702645109585575960) (lf 270351) (lf 270351)) (node (lf 114912858300615) (lf 1004423673115541524) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960235) (lf 8560090972305744085012) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 8707854105766852788298) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234469) (lf 116559775957036) (lf 11611234469) (lf 11611234469)) (node (lf 121510330785989) (lf 891813887665029176) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982748884) (lf 7674737337554715590692) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 936836693155233928) (lf 16913031292) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1515577) (lf 9150404810258172526636) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1044956066809110620) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 8707908131370195288106) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893321) (lf 7516979235) (lf 10268893321) (lf 10268893321)) (node (lf 98530627489893313900199942) (lf 1135026961187078234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 8560199052099731406856) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 9002920936257845018680) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 774702703623634968) (lf 1237135) (lf 1237135)) (node (lf 6510223439) (lf 936838888822538276) (lf 6510223439) (lf 6510223439)) (node (lf 139104127639725) (lf 8560172037099036901396) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293521) (lf 9003056064037875679324) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 981868288093667352) (lf 1351843) (lf 1351843)) (node (lf 14027440272) (lf 1004413778718703654) (lf 14027440272) (lf 14027440272)) (node (lf 62129856913457) (lf 9003074038853966594068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 12482838586) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134471) (lf 1044957722250641476) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 7453250308979743342630) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5704458261) (lf 981891933365026870) (lf 5704458261) (lf 5704458261)) (node (lf 16845856923) (lf 9150566939844758159404) (lf 16845856923) (lf 16845856923)) (node (lf 138553297944732) (lf 8117233999950018412552) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 936857579513495600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 9664462864) (lf 14698127515) (lf 14698127515)) (node (lf 57729796874249) (lf 936823495659749384) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 9002749779680795328532) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 8117504248913009967172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 136349911810076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361361107) (lf 945849386612178986) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 801730896981262372) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 3825623077) (lf 13825212494) (lf 3825623077) (lf 3825623077)) (node (lf 16644735128) (lf 1098987168514957382) (lf 16644735128) (lf 16644735128)) (node (lf 17249018041) (lf 891806189405732906) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 13087014984) (lf 1237015) (lf 1237015)) (node (lf 2105529) (lf 116554675683400) (lf 2105529) (lf 2105529)) (node (lf 843877) (lf 7231889363602151653384) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 1062977062656868400) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361557) (lf 981863889644355600) (lf 10537361557) (lf 10537361557)) (node (lf 6241738821) (lf 1004400583371014164) (lf 6241738821) (lf 6241738821)) (node (lf 13282196222757368004680) (lf 882786895388868628) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 8560226107782356140102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 954848889352650780) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 129749620613168) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 8707664933691781955620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175854089) (lf 12483584058) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957927) (lf 16643981408) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1044957723055947856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 7453376411968333201450) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 116561319559252) (lf 18143619751945) (lf 18143619751945)) (node (lf 5704818693) (lf 1135020364117311566) (lf 5704818693) (lf 5704818693)) (node (lf 1892515) (lf 7305739390291907379208) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 8707854092572713254962) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 9297861658262689251352) (lf 778267) (lf 778267)) (node (lf 114912858267791) (lf 1062972117538930708) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 7305739396888977145876) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 8560235120479169036368) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205143287027277828) (lf 878285499884830736) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417381) (lf 11543642156) (lf 1417381) (lf 1417381)) (node (lf 134704470319253) (lf 1004418177973239864) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7674755351953225105444) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1116999921515298860) (lf 5570453523) (lf 5570453523)) (node (lf 8120639513) (lf 9150422824656682041388) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 1098999263142862940) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050845) (lf 936846584397054000) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805780629) (lf 138551552344160) (lf 10805780629) (lf 10805780629)) (node (lf 127008023109831) (lf 122606687084582) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 9002947957855609290808) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 774702706307989528) (lf 2214830105) (lf 2214830105)) (node (lf 44535523123217) (lf 990882084351082532) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307833233580) (lf 9002902902068126203924) (lf 130307833233580) (lf 130307833233580)) (lf 3227987)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1134990677303492632) (lf 1351717) (lf 1351717)) (node (lf 1712272) (lf 990883183862710310) (lf 1712272) (lf 1712272)) (node (lf 70926084153393) (lf 8560036937906308562980) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13624500363) (lf 107212584845336) (lf 13624500363) (lf 13624500363)) (node (lf 62125695672337) (lf 12483166266) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430036119) (lf 1099000917779185732) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554745) (lf 1098969576328527910) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108257235091) (lf 1135014320695902262) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532061) (lf 9298276000423524368428) (lf 1532061) (lf 1532061)) (node (lf 794719) (lf 6272631650169745866760) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 990902974870536240) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 6715389541134645952528) (lf 14698111115) (lf 14698111115)) (node (lf 50033081278475) (lf 1044909887320743944) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577798375) (lf 8117315071340380995604) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 8117513256112264724548) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 7822194192156302082076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 1044957720505810986) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 909817289648767012) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 954870333855924252) (lf 5301723143) (lf 5301723143)) (node (lf 7852154917) (lf 14227865684) (lf 7852154917) (lf 7852154917)) (node (lf 67626072694859) (lf 945866978798223434) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 1044928579018031146) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 963883583041880142) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 117654187327560) (lf 565315) (lf 565315)) (node (lf 843843) (lf 8560054936911655288840) (lf 843843) (lf 843843)) (node (lf 2105597) (lf 8560118010396182773810) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 927820695592353808) (lf 1319069) (lf 1319069)) (node (lf 7315529797) (lf 1004411578487455764) (lf 7315529797) (lf 7315529797)) (node (lf 15638249700) (lf 1044916484390125588) (lf 15638249700) (lf 15638249700)) (node (lf 3547567) (lf 8707908146763358076998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1116978477548699676) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 1004411580500721714) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 8707691955289546227748) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389090458612408334) (lf 14362894422) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1099000918584492112) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 7748542331546732412970) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330428900450345598996) (lf 117660831187030) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125357547602052) (lf 9298140914424935563348) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 7674728314962298044424) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 7305793459875714990136) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614215221262) (lf 102264782405656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532684431) (lf 1004396186398179364) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 8117396136133673811988) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 8707908152260916215888) (lf 3260747) (lf 3260747)))) (node (node (node (lf 684626317392527492) (lf 107212047974416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 1062950674377728056) (lf 16443416773) (lf 16443416773)) (node (lf 16712130743) (lf 8560226089090658467876) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 1116987273641525292) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 1099005860212703327) (lf 8389369941) (lf 8389369941)) (node (lf 16980484317) (lf 936849882931986480) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805780617) (lf 83572547584016) (lf 10805780617) (lf 10805780617)) (node (lf 1035941177349128326) (lf 738665112055087112) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443580645) (lf 9003056017858387312648) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 9003002001051137835064) (lf 3408159) (lf 3408159))) (node (node (lf 6509830169) (lf 9150422813661565763608) (lf 6509830169) (lf 6509830169)) (node (lf 6510223433) (lf 1062939679261450276) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 8117504222524730900500) (lf 1957999) (lf 1957999)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p30154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c11350c38432430a1b1c34706c5432e1a690caa1131604844507b8b5a41ea112c21704494236100908c849717341255077869641da840c645210141961a59064a0b70cbc82d4135842e04d2835c34b20d541561a09054a223010c80850158b024052803c50d200d443e0229026a037011c80d4229842e08a21f4c52b07d1095610d825484b3086c12c42578436095a7fbc34b1fed135629384d486bb0d1c1ae435b868e0d6a1d7c34b075d0ea61a583a8874f0d2c1d3466f843a19ba1f1c52b07c50f8629583e087cf14ac1f34443869a110a11ec219047908e610c8238847f086411f425b8436096a156c21d05590ac610e82b088970d342254445869a111211bc219046d0e061a48380894714a425142b5843a0ad2157c21d055d0ace10e82b284bb086c12e438386920e0a1bfc34906fd0dee1a4837a86fb0d241be43ab86960eaa1d6c34b075911261a6844889bb149c26e44d98a4e136226bc52709ad136e29384da9ff70d2c7fd50f3869243ca869c58921a543061a690c0a15f086c85750d18ac64342842c58d2109428e10b90a2a0af087482b510d80860d7a80cc0472031442e077805f0475442628f8531103e21943b98189035d441e0af910590421dae42b876aa20708dc11e85a705251dfe3bf81dea20300cc1ac50ff8aa6199a403c827100d1ebe42b87aea1fb017c0fa50fb841203ba87cc47d025d43de2d585a30d7543d60cf8226851b1cb414681f4a1e7019c2d68382a1e3033c065802686b30cfc1ac50ef82860ba2223c34d088d43b60c481aca1d711647cf4fa188c211647d04803833e030c0fa44c38e72148c2618423101620344368865103a200c29881cd092543a62be85c0a1cf1ce427b90dd03f606aa3bdc7bf0ef5130e0c786c30846130a872c209030914d628f853486c300f41b050e38a5212b2870c14305c9437e410885590ae215286ec51f03f613dc29845bd8b4616f284ac58f2129436e7088fab08ae3f9a86cc71b0e421c02223c645088d435e5ed8ced08ae327a86acf151b86115c79844478212111a869c04104f6403a868c555003608f2867c1e103d206123cdc7bd0f3543360f381f103090d8e0248362a19703fc22450c9a17e430a863c01700f9431629484b0a187016c11e50c18a4e14a422150bf8b56169c39650bd8406061285dc34d01fe111a85cc34d088d42de2cb80530b6e01d485ac8370eb3206c3ac50b3807205ec04150b1869216841bf50af8bbe027c12d50ad8e62193c36f422b842e163411550ab8ada16da854c291214f18343048564a14b0e542b683588497084c046824aa13f085c13b909e8f8f206c3e350a38b1e012411450a18b1a199a112c0410449427e020822aa13b1ac4241817d025e0cac334509b8b0a1bec33350998dfa425e23d86688ecb1ef43b250958092403a369c5510aa61b4a802c5ad2009424e08c81aca123180c199829d01720a1241fc86310ca20fa847c6030bce189a846c51f0e761044299508b8f321e1a844c5830afa39aa362c6c50e7a1cb235ac3490a5614a41c146a38d461ad43965087811a0922842c217008a08a2841c5650cae17ca840c10908950b4e19882d2a0ff1d5c3e1507d869201840698382a0f70b5c80250798082403a83bc095075141d629485fd004e06440fa47a190da1e82839c51f0a6606ae0d59071903e1b1e43287728d8b1b1c3628564a0df0834836c0c701dd02d62eb8610816302c400680b48477086411d506b812a0eaa802c219200941a679683b91e39419e3a082fb06750f9629580d307c9419604a83aca0c715f4830c5d30bed20964138824a0bf0834077505d807e40a4013505b8d86063c18450598a4e1b4439650578c8a042415850558b3601541b9505384464146039904f8f121d5e42f8756a09b03ac040504b81d602b2824c15300e9411e0e480b2a08b1d143e050438dfe17e2820c261044540fe18981f4a07b06fc07480aaa0771a1c0a782e8a07307ec0ef85310efa21b440e469b8d361a9c39650378eda209c42d5035890604ba819c1e503c60a5439382eaa0630cc409c867505aa1a5c3d6886d10a1089e36484d8826b160c113412f826a003c0974087812602aa042c08700160212817c5bb205b1a84359c6b30e5940ae1a5902a82eb40b40ba812aa05b40a40fa8169025540ae2ef809f075540a607d80f903e9409e10b822487cb183c1f250258a56183c1f4502380ca009a7fec21d1ff940862fe81f48f2f14ac1f247518ea21e5a3ecc7950fa7206c3e947cb90ba1f623a2c7450f95407e3e5885d106540661a390188f3321743cc47db8f9a1f6a3fcc14503e91d2e3a587f8906b165c1b847498e9220d280ec5b70a7a19523e6c7490f99406e1a3848106b940662c5901886bf0d1c2c0835ea033122c1b0501782fa04aa80ac48120270d1c1b0479190ba1e42808c34706bd403e10b822aa01b03fc2368132a017208c3b0c8450ec117f60a4814d004d17e62fe85490bf1052e0a58147004d40260a0813f004d401e364819709b14016033823ca0071ed44368860a003101439d8521017208042998fff90461d4e3a9876101bd19be07e82b08cd319bc2a586689ffb03f431d82b09ff7064c0cb83ac8447083c11149bb9ff226f45a28407137526f61ff840307da26f27fcc401080a0fc45984ff780860d8a7fac03f0265) (ReplayFast.packedGroup 6 0x2c00a80b2a3f306540fa51c18c1e034c1f3413d827a47028fbc09323eb175412c4b59880a0fbc5ac51838c7619aa820c5050bca1ccc0fd8405230241048a945c583f21ccc8c145c38b86151c2e251f39ffe46023bac38107d108ce09e867703be1ec4169415b819e08cc14a40d783120cbc0fc81a90eea1dc43b5874f01ae056a8f8c051046147be13985f8a38b183c8e251ed851e07bc17651eb8bba096a8f4c11303ee06b28f3c1fb080a46028f2c6bf0dc1189e14e8626a2bb45740d951e38226478615587b98d82062418487b90359297e27c850514bd477e2f29152a3bb1cd43b94147828e0b928edc3cb23b31f9c411505b8556416a8ebc4f503fe473a8e5c13d2395475607e82aca3a713d488b51d1853e29e28e7d113239b445436f51cb8a460cbc33b82ab05a647263d9886aa2a71cd48a951c7869a0d2c26b51c581a60a528e1c4390215470633b82d2a37f0f948579126a37b005c09547698ed206a28ddc19b03e946e638c871d09b646de0f58796a36b1dec0d747b98ef21ee28d9c76b0ef946c60be812ea22f179c14f84110e6a423488b904190461c3482051af80a216643a651ad807e02aa3b9c4fd0ee546ae19787b50e9e0c2409b82a905d146a60f584daa24f034c893407d909201f28d3d115222546960f580eea34700f41ae51a180ca127c2d48380a0d341a4785519f807646762c4900ea33720144105199a012052c1805197901a207a8cac0bb0ec5460e2f29182a327160c2e05191814a41d28c7c1910326009a3f2c80d0fc94636340872ca3170e7430283caa31318fc39642858c0a0a128c3c045201d46163a48788a30702e43018762a30313f439a8532a2ff0624360830a8ff314a43fc517d82460474013517b84860c2a8bcc06f01c118ae05b81d50c5545de29a910502c5445e39d9117211945d6021835ca2e70a3c14a860904b545c60d786c7103e14ba848c78f0f911d7603780e3201614d206fc29f0172090c06f90910f421d728b7c1ef030945b6361839d098945ae0a582eaa2d303041e6475389fa1d4a895c6d109b91d4e0fd8411053e4234895882303aa1d4a8b3c0a70146009a8b2c36722c719dc09e8494a2c300fc056515f818a03ba3dec5e50e6614140c586bf073a1b843de84c4a2bb1dd43b5815e90d31b1c3bf477b8ef621a28adc0c901dd45660a182eaa2af016c11d4e9584ca3a528aac73509f217b48a9d1170a6545462d1823aa29f161c1ad514d830602128a5c13b02c545262c49078a28f065c26d513f8c020f2a896c5ad07011ef63de8866a25707ec89f4857a25a189a41ec6c110ae180c121883d0f421ed489582848e0f068436884da8c570c2c12082928c4b18ac3838624a28b031c1495143807608a28a0c6630e0144fe846913da0e206ba89dc57f0b8144e604a80b2a26f06bc8388532a26b1b2426d51338c020d9c1e65131807643223b4c6c70ed144be177833aa25b211c29a512b83aa0c2a894c8490101211e4128846a24f183c14951258b46430a891c5a10b81448613b8224a23f16041ad511d8e961f1288dc84b1061446688991178dc24456425881ea213402c070479b8f8e1e0a3c2c79b0f09440e02290c98b0608a285bc82d10394296103833a9093015c02c81f48e9b1d343c1476381be189c3b18848a11f005403e50878076409a841c73520e713f4889504d88aa36da820c8430c4d40f618590398f7620a2818c7b5061140760848645056540060fd910890eb161484148738a3e40e2438c56b203921be271900090db086488144c38ce6130a432c38f216d218e10c90c890bf07ec839485d805a414a298c7390a61215e399908e909f0bd481848038a4e200a422c02f214920d62e69086904f0d0441a481b806e40f2408c03720991efe2b79040850b0ccc1424249842609221d0c343074114ce28f853286db0d041b6437386820dca16ac33105a908c61088230845f084411742d186620b42167c331059d0c1e197830688570d14215436f86820dba1b8c34106e10dd61a08374884f0d14213442f868a10ba214c3450851131629084c4879714941e547818f7e1e023ddc7bf0f751ece3df87b28edf1efc3b747638f7e1d8a0efc82703bd1de641387788f7b209c408476d904e1db2004c7bd00111e3e3de878e8eb71ef43ad474d90361d3240cc81b10311fbe40d87ee8ff7206c3fd4843908a210a3f3c8450fcd1e7e422879e8fff215c3ff480590ae20123ebc8570fad212e4328862901b219440647b790ca1eda416c86d10591d3e436874e901721b4405480190da20023f1c86d0fc51ed643687b48f5b21b43d6483b9076212a40bc83b102d205642788148fd7213c3f547dd909e1f723d2c84f0f491fa642f87e88f47217c3d1482b90ba20aa3a1c85d0e851fce42e87f28e2f21c438b486b90ea1c5a418c86f0e2d20be4398716905b21ac38b4545905a1512415c82b0a891e1641885448f0720bc2a241df8f06077a3c0c78503bd1df63c081de8e9f1df40ef40098e9e00223a6c74d00111d1e3a380088e871d0c004477383f6147c299881f10ca1dcc0c481ad10c61b0436f881d10da1ed41608308860b0cbc1824309865e0c22185c32f0615124e2918492892b148c24a43cd8a4a0f32216c3450859444e28f85308a5b147c296452f8a3e14ba87ac52721e90d861a38360844f)) (q (ReplayFast.packedGroup 6 0x149c2884a1b8a4e14ac04f85df075d27d637e851493e718ec15949d18a4e27444f986d50392145a4f9c9d113ea33f450d8a0d13e5286e4e88a198a4e285e0e48512941f149c29583a9074e00342a49012941b4cf41dc8cc6817f101450640bd817a02fc3a149f58a4e14ac9968cc713ea28641ce8a0e93eb1bfc4e849f388f2325a4e8c52719e2285c50d8cf10a4e285c4e889f5064e27ca4fac25f13ea33c42938a1713a24d2462a8cfd03862f4c9a68bfd04ca0af461f830d18c931566788527142e27444fa934921a62ff462a8261187e070c1868bd3057a31929a4cc55269e33f49a48c3f04c24d029a7c25f04ce2ff49a6c58d20f14d2612f85d5142b024c12d49f599e2149c50b89d1142a070c5e949f38a4e27cc27289f4943728642718a1a942b33c450b810d1a02117c16482c117fa3194869909f268e33f42c786d9091a285250bc7250e3e285c5fe934921a61c029a4ca1717fa4d162c6909e942f33c49a28bd3057a31949a38ce708a6278c50b9348a6971a2c25a5349a68a2f4c1648d00a68f14a4293932e942f197c50b5345865640d4195934517fa340401f812b01fa0afc63253458e4a1c7c8c3870104570ca41155343808e12040984a178a5212d24e8c9d12686285c27e8a18a687139c2788a1a83cf1c7c0f3833aa683434c5fe428581820a12115c04504554cfe663933d8a4e14ac83b4847908e18a299dd04f00ed4ce61be837b0016151c80851958f921d6c8ca92a0a66f0a0411753358df21442998c5290a4e4cc2999c63921814cc607f8444a65f0d3484052e18b6a4b8403951958f861d243e4875b0f821d142cb92d12606014c2da80730c020a7c0fe9194a30f09e42c49186a65b149c29585d3074d4cae29386ff0a214ca602e837ca64f1cd4371532589f21a4c991d0df22254c8610582ff067544b6033912c93af147c27a864d0a62274e86f869293a327444eb89d29a4701541174d0b9a160afc1608d049a17342c1648d228d471a8c2e0528ba516109a98fc30d04b54c7636484d48bf7175413985faa63717542fb53198ade088a98bc55104754c562ef83aca59f15a49679185044506060c0931382e207d2988c511032e146a987c19709b94c361e280d5082d4c2e06a841ea61312dc33e84aea60f0afc6e853058d1612b2981c597071e014c1b853018582395a963c597071e4b1a97fc2d704794bf62cc91f0a5f7165c1c785b6a5f30e5c30c85b4a5ef0b5c15852f58d0e484a979c5490a8e0f3c1bf8793802a0eaa151c22f05461e943c952f1807e04cc977c01d01654bb64288696a5d7007405752e98d624262973c57f0c721ab433552e5806e02ca971c6fb04fa16142e985faa5c30a7411752df8d6219aa96ec6b10cd146c623e91b0a5b71d443e452d98f2208ba942c03725094b5e007801d01594b561c992b8a5a70f3c20c52d1872e165c02985b500e60ff41b852c780a64b1a967c5970c324b3a965c59725954b3e1c585b4a59b01cc85a85b4a5970e2c964c6210b694b1e1e38370a58b165c2da52c380b64aaa960c63921714afe0e180b2a57b1ab42dd52bb81aa02b283fd07f06b14ae6017835920fe01ca95bc02f0f921f0c3ad874900ea0bd485552b58cd64ace34590aaa56315442fd52af8b0a19942ac85f2a55b03ac955c03902f601fa954c13b241a40de81b815ea54f174c83552a58b0a1be433252a3898e110a950c05300e94a7e2a98238a53b1564333529b8016005c098529980a6056403a529781d6107a94ac5df013e0972949c61b0b694a462e5882aa51f003c809528d8aa20eaa945c74b0fa1413e8278222a51316b4033823ea50f174c832528580fe4a0e00a80aca503011c243835ca4ff0f3c815527d8b2e0db293dc4c720c949e602e8380a4ef162c1ad4485890a0d6a93ac6390cc949ce2e985f2a4e316049275015808e4052937c0490b1e404a936c63b055d49ae2bf866aa4d307147fa526781260952932c38f0b2e498e0298372a4c30e1c2cb90aaa4bf125c85d525d892e496e2d08380a4b318cc07b842aa4af03fc09852558b1611fc1b052538a9649460078228a49f00f4808524d8076492e2c68228a493016c11b46278c06189a923c32f0d8220b2848d0910445491610d8219052110fe21f84a2a313190c8c442d18cea0aac17982d0a4871b0437052419bb63ddc1648e5a90df0a74437523f8b16444291ec65b0cc6429a91dc603081e0a7431452398ce604ec24a51db840202ec8ed8534a04707d40819022a46f068436884d8a39f1cd48e7523581860314013523383260644918c07b00f2009a917c6c1061148b639a84e50a653f0e271839d07de3f0a915c201081a14d2914c31f22e5489e27e81ae892704ec33984929e333c641c48f10a44b15ec1ac5223a22a1b8a90fc82110462154421921f0d2d488681c9112a43f1c4431142d58a6a0b54414c7b31051400627d9000a0bb024c10d905ca43b024c059521b83f6062c273913da27a444a905c2f524150b5617a81390cea0b5290cc47109b9485e2d88adea42b179c3715213829e128a4ebc4e513ad484635f9152a41f07fc0b1520d8ce61a4a905c13923fd040e083810303e9482621884b494bb13e427d84e314b9481e27c84fb13ad48161f48414a40713e427d84f314b148060068015010547fe39c917783fe45da8fec86d23f7) (ReplayFast.packedGroup 6 0xfcc55c40bd982616bc673820e809b16bc2c985990b2e01345c98a1702ae443c107934d097a013c05e82bf18e22f0c4e844bd8b5e164c2cc8597009a2e4c50b8157041e1094638937918be120c4e84425942e4dca0abc5990b2e01345c98593182605549a69143249a152c4e882c7058231c4045804e82ab0af4161804f26e231c205ec2b705724dd2045c72b03e6304c16b82b1055e005c1868293047d01362cb85990b5e02f402689d10116443c107934d02fa00fc15f804f01fa4d8a045c5970b3201344e882c922424d32027c5290a564dba026c0bd0b2e166438f8cf1072a00bc5bb85950a6e14f429f85410a5214742958bc3175a1df4226847b08d60d646638cab0f8203d43f9842b085a12ec25e84251436013c0ab8155092a20243c0804d0e86022c9ae404f8b32165c3be846b195611ec663853d089a02f45e18bad01ea1c7c6788395005e14dc1ac87c10fe610b425e842b0f921d6c3b28b770b2a1474027811a8efb165c2cc80bd17862eb4358871f19e20e540178b770b2a14dc29e85290a3a4ccc2588cab02a6115c07a83590f821f243f987650eb610ac216811b0316013e03b807503f2013c026877d092902f62cb859903e214a4394852b0b5e31c49bc89d1017a443c107934d09060adc62f90f305d621ce7fe8c0a817b165c2cc8c7126f2274438f8cf1072a00bc03585370a7a04340ac90cd017a113423d846b06b2331c65587c10f9203d43f98765085a13bc08d40bd82b2165c2cc937913a21c7c6788395005e2ddc29b853f0a82149c2959333218a32ac345845701ea0d645098a0914221f043e487c3017a1d943ad8749023601d42dc818b09ce013c39d88728e3f165c2cc859326da1c7c638937913a211fc2c58c5f05860d8c9a64c5f8b2e16bc887820f269a0adc9958c5ea6f30b1416393748e3f16bc38f859326da165c2cc937b13a211fc358858b0cd618ec62f82bd26f14dee1649379a1464d3238fc20f17861c7a9bbc46108ae27449998caa96f3304c0c1803b19ad2dde294852b16f243cc5bb5375a21e4d329b9cc1326e3016c97f536f98be43cc6054cab8a5214ac60e90f319554db6294852b06f52e4e294852b172643cc5c24c718a5214ac63890f318194da6107817d26d14dae3c88754a6d3083c9b3c0fd26cb00fc9b1c1c302554c7e049931ea69b14a4295934ca6c300fc80bc0fd0386405a9afc09304b14d0607e93318386120c7fa532b81fa453e0e18ff497871ac45e14bd78eb61f525e1c17d090643125d7c4772661083e887872517524d045eb932b175e083a5d9c2d7055d2ebe2b7932b229e2eec01a8bc30f921e3c2c29363175e1efc5d94bc38a4e4a1c5e18359076e113499a8bcea29f11fc8a7532ba65631945dd420fa51e2f6c9b0852726822f5c9438bc306861c948878ba90ade083c5d68bc726be2eec2c393650a8a1d245d992c98ade4b229b1c5d526c54d96293934117ae4a1c5e185c70b9a2ebc9b1c2750bed4d7e293928707622f0a9a0c5270a564d041da928f178d0e9e293852b074d4d0683b8bc2a21f4d7c88790d317ad443e9af910f26c62eea887d341221d4d8e9af852b0a4e41dc1dc8bc2a6c314a4293862f0c622f2c9978bb6a6bf443c0e285270a2611f48875291842615a4948510fa6be09dc887535fa1a6149c2958bd7179e41dc1dd8bc288e311c4999535d986643cc603535b8db21952151c28105454d66028885ca6574cac1c38bbea6af03f40954c8b882a322a9aac41519790dc61e38370a6a71664028822e996b32d48798c2893eb071c293848913e94ade1ca92b6a6a3175412d534f88e64cc29a6c5990b2e4cfe5ee90f317d14ce6294818309694cae294852b072a0df402e8b7c975b14a429585990b2e2eb48798bbe9a0314a429593388e3f120438f44258a5214ac2cc8597182e43cc651436b884a0dac3a14cfd8ada0e542db4cf18a5214ac2cc8597190730448798c8299cf00e40bc8cd780b6020a4e8c5290a5630b48798cb88e3f1c7c39489d119cd331e294852b0b32165c64bcc2121e632ba5e9c63b141b03f415945fb8b0a1bec2fd4725941a1c9423d8cf119ae325c1db933e86e301542cd8370941b335c64b933d141a331c67e83b719e24cac66b8c97141a33f46808bd319ae325c99e8cc7076e11f4678534981d6105a66bd349251e335a9a4c5270a5641dc66383b319e24d0623c8a18a51f14ac20a50e3888a430400b85530d691c96392815319cf14a42574bfda1be1a5a3bec8050ef92d7e88391128e4b4cf46638bfd0e4a0ee464b4a1780ba1ad2392c5272682285c39249d182fa1aec8714725a6824a3c67389d11a022ff42f0933d198e1c9438f852719e21c0422884bb0db22d7a9a0d33d198e2ff423c83bb19e14a3e23485270a521114860854b251d27462c589d108fe0d8480c90cd0d62438a63ec5290a564ca25fecc7d17fa4d0423f8c96a6832ff463e933d198e11ec1db8cf097fb31f45fe8cf108fa33f46808bd3a6822f4a958c54725614d06164934097fb33f45fe8c9718cb161c8884bfd89be31f467e89d1069e31945fe8d0098cb3404294852717a612341a690810582319263eccfd18fa4cac6784c7d99fa4cf466393490b0e31f299ac52726694d2699e8cc7222231f61db8c96987f11ec61f4c5588f20d6a5fed18717fa0b140be8c7c987f))) (q (q (ReplayFast.packedGroup 6 0x2ebc6af838b1ac1304e60b8bdd18262f0a60bcbaf1ab9304e5ee83971f09304673f838d1ce12f0e5e18f9897bb0e4c5ee4c0d981a0e1c1c28fe0981b3f041c88fb8845f16641174c0b98160af41648f509817381415f8dca9813302415f82bd1bed30266e482c91e99301e6038f5b0592373a603c2bf057a38525eec39507123eda5e1c397071a3e1a5d7cbaf1ae60e1c6b34baf87220e146b44bada17e08f40a090fc972707b45c2d18905652de629580c903e92dde2359212914b139c88948a3914622942b242cb85560b2a50ccdff1cfa0b247ee4a178c0e1592508c29d017210447ff908c879b02ec1fe86010799282604e84cd075927d638e87230e0127461048803246221ce29391ba8f031d04990477da01206123b2c1fb03591c7e0fd81ae8b2b1ce4906444585920b045f04363870e44020f9c275015d07c655a8abf07f22b0208dc1c5206903ce2d780f3221e083c5ee803f023630b415f82c51816405c606411b83e21ca45e18c0d05d60adc43940f3809e07cc38f8c110ada0e1c1b183590f921d6c3c0877d185a03cc31689f502361a2c335858d17ba0b0c606859525422e1208dc71f182215b40f9804f070e0d8c1ac87c30e924982079c1f3009e1c7c608838706c615b41ac87c10fe603cc2228c1d085a1e043e487650a4e27d408d81a509de274428a8c2093eb1e040f9804f0e3e30441c383630ada0d643e1874902a64314345926093a307cc027871f18220e1c1b1856d06b21f043f980f3088a3074216877d185a13bc37e8c208efb07cc027871f18220e1c1b1856d06b21f043f98445183a03cc317842d05921df45ee89d1182e12ec61086ff077230a23bec71f18221e043be49d183e6013c38f8c11070e0d8c2b683590f820d0402685270a56286c6038213252220ac61485c70b1209e41d7800d201d1df6293852b0a221df461047818f02308423d8c2d13a230a416490d317b927462228c1d03e6013c38f8c11070e0d8c2b683590f821e04610847b185a18bc4e883b9182d27460278341009a286c9968c07252230a23c0c71f1822149c295877d876e41dc60b471fa51e1c7c23c8c2118360ecc99e8c168e3f07cc027852b251e306c1c58a0f182e0f1c59744458a52149c1a6908118161c7c23584448e3f14a4293834d2102302c9998445858230b2079c5290a4e03d40798c1d265e302a1b1c033006a443c5ee41f3809e11340f98363088a0b0c08b877d18da165438f477d889a4ccc22e845719c64ba463b471f889a4ccc018856f191e2e3c229886519261a2c84c45958a521ac40c184b0888b0d8c0f984450592327a222c36303e60434294852708c2435c1a69081057a31a21b1c1f306c616542228be508c23012222c44d021a14a4293871f08c2111486b471f889a14a42938c8f088b111492990c08d6b152c114459586c61134999934517e90d8e0f9844d009e115c229845917ca327c649924d25d20d8c2b49335193515062c692de86c72e3c015810d219a31b486281590d1621920f9c363089a152c860858b143207ca1b1c44d06b507ce0f98cf908b2338a0f9c45f08a633b20aac7d30f1902f60159298809f013c04580bd0ada16540248567202602f42b589d10ada07ca05ec0bd009e428c04540bd809e022c05e90d302a902f629585290a8243cc2ca833f06c6113405e8b93108a1f0c3a48395009a4a4c60445418b2a0cfc1b1844d017a2e4c42287c30e920e542a04363809e022c887836324de4ddc2ca4363809e022c9378595067e02f45c988450f861d241ca83630a83013c045804d21a605549498c4686c7013c045910f017a2e4c38f8cab068a15044e8858d06c61e0400580490d6a16542a988450f861d243be866a8f03013c045910f0a8227442c683630e3e32ac1a280bd1726404c2ca88450f861d243be866b0aa64db23bec0bd17260e5402692b286c71c7c655845706c616522a0c71f1956013c045910f08b21c7c2a08caa8e3f14a429390e28a8314a41a29305009e022c05e8b93009a15042db88370f8e211493785948a83013c04580bd17260e548518594811714a4295933e809f022c4e885af057e0b24162804f26d231c21d3c8390f1e4c620aac5290a5632d2045c5af0116083c2418bc30a8231c2045c08b057a013a045c2c318e218ec35885290a560554879808a83e711fc2ca41558c76426c2b780bd1726013460481f318524a4c8c28154811702f45c9802d1826311c04582d70aa20abc1d38303061a328c61987bf04c2092e845824a8b2b14a42958c828a8300fc15b804f038614fe07e81328a6f0df4005901283e714a41ca84ad08fe30420aacc13017a2e4c016931904be09946038093061a096c1598551002e1ad205ecc7d017a329c0758c7d017a329c2958416817b31f462386210b5e055405e85510a4e07cc1078baf13ea0e9c6558caf194612ec56741f398fa0554609924d17d2016c05e855303e60af4161804f18e20b5c157830d10d910960e191ac82ab31f40aa8be913a20b2460980bd0aa616bc10782bf058a013c63882d70cdd055605e8547228502f650b80bd009e1094638815517d2443c92682c713a1055605e804f084a31c450b8c130b5e0554162820f2682274205eca171826016c0f88729055202f4174823c817b285c05e8b7917d112f60c18082817b0af405e415795aa) (ReplayFast.packedGroup 6 0x187c4d982251c3e15242a38335265a39cc308935f07aa38a45574e739c3e08944d9861f066a4cb42a48547155e39cc90a9055142a4ddc190916ca6fb019c11d519582ae2aba866c063273d187e11293831c3e0a6c2a485470c3e1844540935f07aa38a230fc2251366387c19a90cd0a92151c90a9055142a024c18f861f008602ca30fc5e91a624ddc30f50cda7060a6c73993991501187e2b3859125d2427430f49b3844a26cc70f508985fe19844f48117158126fe6c9861b1b2926ce4d993bf137d39ce2a390cd271638a69be937704c638c41c78e288c3f3a3c7358e731d16365430f802f08ba46541b149b3937e0a7c14d85490a8e4f0c9c9861113660f542f49088a7274e4c4df53c3866a151c14d829f0a92262c4c893c320aa4ddc30d82630bce38c44ce832114294f0e2a390cd27164ddc30d82631c614dc60659370937f47dc4df537d9a62347e1318d1e9a67342c69949bf866a4df455782990c1e4f0c4df83f715714f0e2a38d2b1cfe38b41c790cd20aa39ba716ce8104c638b24dfc3ed137d4df68fb938293a7193c4e94d7f8cea19444e9c9d30a6935b60f5937d051d35966b68d7f070e35929e0c1a1032e0cb29dfc4190c1e0a664cc8299150d4ef6032849f07014eee18782b2a7732f0c557539b83fe19d409c87392771415682a939aa75b266414c8a87275a2aba9dcc53510424ede3b587af10aa4eda8ddc02b23754e6e307872b070641f400a939aa76f0b4c0af82c10d254ed630d8f9aa7674ed49d950558c1e1cac24f8c1d002a033c82a4c139bde304c70a53b58c42187470953b39c06186c70053b1840a105407753af822e194470a861b1c2d4eb6307837f08322f0a9d2c71d27494eae398864f0d254ea602d805905d9387e70f8a76a74f1ce49d0c1ff0a69387e38e8e1f27424e9619d9321041602129d1ce830576394a9d0c2251c3e1c7419d820b264227649ca860f14d626ec20e93911a552eb696d83628fa71c8c395871d175a1f4c11e52f1837202aa913c03f25e1387e8fb8e1ea11342249138d30a65b15242a3932ca73b0ee473b539b80ca41568b9903f051d1f4e00593868f2b1e543e99054a727183c20c4e1f844a4e0c70f938f81d645328ccc72b242a4e3c041816d03ea026c8cc538f8e5600548cc8848a70b1c8c395871d10c6016c17c8082a3334e1490a4e1f844a4e0c19a854d0a8e1cac9c7861b1a5e4e4c0738a6b27364e747348043270e07d48cc8015012638c49cf8e1f242a0a04532539f85ba08f29cec0e70a92151c39583891ce20f549c5837b0c22485424f903f14294e6e19a854b05f60bfc9ba8e552736162c0218e9126660b046c9539b8d6216429ccc60f08294e5e2f28b00a7274e4c307939593120a74532539388324e0a9c8c06f13114e3e9c185490a8e3a3c6988a6b26ee16c41ca83d527160dec1bf8a791cd6184424b84a5002a033c17f858b24523a14537812f1d2611646ca5383a71e18749c1538f9d1e18847405141a28229ba9c6c47922e94e2e1ea938980ce0dfa9c3c091037202ca9c2c31322e54dde74793771a614e0e30d8e7ea11f0034847538180a64ae29bcca6d26f229aa96ac0d925a94dfe0158d24a6fb0c4c04d9172a6f70c4c12d537986ce29c29bbc38f1ce54ace39c92b2a6eb1cac15882af061e04040fa5373838e04ba9b8c093051d4dbe089936ba20e14d29b4c535022e441a9b1c32105654d761908a7aa6b747444d7534d82be4cfe0e981a8a66b070c09753338e56070c908d029025521669088858a65b41bc07780c90c213e261c783951f1142d685a8072a643083419d530586764be60df80b0a16f1b0c85b52f1838604ac970c01d0155457608981f722b94b7e0e480b09f9f0e747e752b397fa14d294cc117147d4a4e33a8696a4c30174858525fa1be14d2929c5e514f5489e1c48e7290831cdc33a86230d2e21544205215818e0a3a909c8232423210c31151f78d72170a8f3ca7714f216c453551db812602ba8ebc1c525e146ee028935326d601ca8c5c0eb006e02ba8c0ca7722db17b456e43d187a241aa899c05d06fd43362a485472199443e4288692a1fb01443e087c90f861e443ad874925c1438e14e85b4a19b0a2411d801504b143161448256a183152c2a382d725fe005c15a508d8322042a119c52304651d760fe875ca11715c49ad50818ad24be24ebc73113ad40d62b49292a02f1394908500787f6476a7ffc73324293ee60fd922698431cd48eb45c5881217125eec59d18412ebe5ee8bae972704145c948a583f62292508c20114210d8e2b683629f0f03048c54ea9831e45b26b4c3f5226514c628f8530909f1ce44274b778d0e2dda6b0c02d263110fe340843e9abb11b492f4cf183f64602422c33f108920d6109883499cf09d48fb4c258a4e401a079c0f31849338e77482811d51331e0219138996b186c53b4cab898e0eb2653d17304a9328e02281c70265326e8148132991f00e40bd8130990715fc35685bc98ef16742cf872c98db142c63642d38cea0b4a638c093011e0a4a636c4311865317e39d85e52446479a623c01d001e03b40e080ac9867065c26c4c2d8aaa15342dd4c2980ca0df2610c5cf0afa159260ec5a506fd306e03081f4938f0ffc2018401138d305e10280c503e9304e22d84611c192f0e6098c1717ba0e3c5e14c179826)) (q (ReplayFast.packedGroup 6 0x183c9f148418b6221020b0c16127864be43078153010a05942c3857d0a8e10745e18e2713f20dfc145800b002a0656914808682c31c740b0932118be06549ef4c5f82ca1c740b0932105f60bbc568829b18be29f454281390e7607fc20585350bf22084195876b14464f76089815e95a305942fc832b064229d45108a6910c71cec80041958c1e218c3d14161a7ba2ac40b293dd0e3a083499082ef0bc21cac53c8ad703fe0a6c544873b081614d430780c71042207c3d1876b109601ac9078161026e044c0fa8a37032a065c1958aa115a22b7c2729242a7bb054c38e93210d164f741804e5585820b2472a53dd98be4f729f1d3770f454f863278b1aa7bf39cc53553dd8a92151c308871d26421a2c106815302ca152c9ee9393806e4e4a9eec0c9041a1cac99683d50bf20cac19084b5096e053c97a843103ea040c04881a2a413102c90447958f2a187a9edc1390e6e482c907862127b31db442d9292a7af0cac2fc53d583124f328ffc68d23fd4f4e6068f9ca79704ec9e553d183a6217a9e7c13905a51d1e3ab8746a7771ce49dd53cd82721da60898768a7970d9c339849490a7212c42953bb83fe0b529bac73b0a694dce39d852c9b1f301c6c947738e761dca604cc091b1d1da60fb876902bd4cee0fd913789f644da999cdb104c2365a731c395071e398a98fcd2b1cca0e5473f52098b6248220b2c54f02c94c166b681f4a16b014c85a92c4a5b340a40a85219807e4cca909c67505ea1a5a904c73b242614d28e8c02d267546ce8d9815e9d5f338c30e8eaf05023bba8dad209096d454e38e93208efb153c2a6877ca283166c1ba50319b020b2468d4fcf805a35841c7805320a13efe0a782ea9dab11f49b94d23a5b21e1a685c2ab13411e9e6be8fad07123efa30fc59b1a4510666cd82bf1b450a9608293ba844328ac5178a3706ce16c47df41cb8226384a0b2c4190c3e059413082670a92151c8a08ad5039618449af822101d63bac1ff8aae844308349968d4107aa40c455741cb8e3a0834990826104ce03542a485470e4609fc30782a520d62ae43d382210eb206cc51a8d0b008600fc98f857f1f9e072c6a08ed51dde0e548a94fcf946a285418983211f9e146c90c8516a2a735046d7811300ed06ce05081b90365450630f816504c2099c20c85490a8e0a6c62f861126be2a142028eeb01d60f546a08a8120633b6c1c783891dde160476a47a3841a1e8a7e7c4db1f9e2b3a803c18b236a47927e7c4ef1f9d342e05993870126401c90a4c5f841a183c0e587a3882a4cb238fc21f1a16347415e8d5283971c749bb93208367083438e9321018e401c914416588321c74990816514e906c60d881cb0365059620c861f14ee0594510873b03f61e8c1908a690312317c38f86c7103e10142994c5f8e461c7426f84f722811e8e510820d14ee03542a585490ace151c1968a7b09fa1e8c308935f019240c453c864f18bd40c653d84fd03f61cec39182fb05fe4dd44ec831b0226061c9e081b1278e29cc3bc861d10ce47923d1c1fb04fe183c1508a6d0f460fe43c493c7039b00c41114165863e0cac0e481c314d229ec53a85e50e661b0420284f922a6490c70781cb10c20af4818416182ca07340b051ad83a606b2844c4fd18bd106638e93050832187a803c7230e561c7439390cd0519106697c8335235a10648038a7704ce098405886490a920cac18f8add142a2a7c6d786c121120af41838adb0f6a1cc443086dca00f106432492f9066a46b42a4900704ce098414f91d101613ffe27e8cf1222a3ffa8e8c32b063e267450a898f0e6636bc36082bd0dba400c183500788324be4058860f14da14944c4864905de1c8c2ff832b063e06e40e48a7b14d21ccc19786c10d624744334900705f2299c33a91cb10d629c43dd8c6d20b629ca803c7330c1e29b4803898888334be419a91ad0a9210649e58a76a35b1cac91381c3235a05a4065809103e94f2e1338261263f4f2c16482bd1de24c7c7ae53cb9c2e36bc15f8a15061a374220cc41901614f2608c8a6ea78f13f46789071036510662a4831f0386285420c826704c236bc1648ef08833070c0e481b9063e0cac17792f90c1e152c2ff898914da4f1453d8a690a4a1ccc360841926b6193c9e382f9200f276453a81fd0e4617fc80391cf0736139426d8a72a78f193c3998a69055e299c33a82ab248e3d74428861b0d2110662a582fb055e106460553c593120ff453653c394d60a7c4c85395930e0a7c51052f985324e5453b4e278a8e27e4713507da1e641f41474e278a92151c3088b2586fe033c14749f9a6fa019c3078c1c9307260c14f89f8936b12dc25a8467094526161318e269307261417b82f3130526164da82f1130928764cd829f15b5187e30f871d06764c8497c49f9943a0bdc17989f8943b2c941788a1c9ceb018c11e4e5188f20d726c7ce751b1e0b0472852f181224bc29dfc095015d4ea650a831f010d4e7e02c84a2a70b0a6c73985b11511262e4f0811314510a6614c829f0536262a30fd3850c3d4e4e395872701060c0400b884927764ea29c2c037066a1cac0c19384a7172ddc180538581064e1c4245377806e46660638335270a4662431c0c70e461cac38e80e9006e4664431805b05fa020a30fd1f70c3d45b65578e7385362a0270fc1a1063526ce2f68b4a8c3f) (ReplayFast.packedGroup 6 0x2c645868a430e7606aa479c7370e3a441499082ef0966054c0b0866b253204bc88381ff148a23cc51f93e3147523ce38e910506420abc39b932105de1c8c8d681ab09be23d44798ae715e61c0472a82ab17ba18846e75107961629048838aeca7c704e433a8b1c948b4f8c58781ab14894f8e0ff89d7182e28fa173c219043a0b9a9e5c5d926bd4f1686f869489671a640b08a7926b612cc510832b0cce29ec3279313271717949ef85b11fe512ce34c871d220a29e439b932102c20bbc25981530e4e07dc08993910c92199c954832114e2053c9c583490b4a4df4176821d0566159400b860718394e4638e9105264229e41778a75022607dc39b8161182e29ec8d684df26df4c4c4fa51ad83ee444c410881f0ed61b1c8d6815e982f13f43279324901b203441844b3982e12ca9b4ce1526b716742dd4c17829e054c882869902c21c8c395871d0e4e29bc53c866b26b604bc0db831f182e283417690bf04754d6e328811727be170c2d88e14a0a300b48288d60a627173c2fb52ed8e764c841778a6f035629e44eb870594f60cac51041ab83fe044c38284f721ba074c0d551058d324be250bc60b142d12ce0a984b2898313041e5415da20a0572949c013004202ca8ddc437186545962d883511bdd441e09c867503ee2c72400c80127952c7608b8651206d2c1609c81ff05e24dba4fbc03f025926f68dd92928fa700dc041470583fe045488390dc8d33183c53581610c1a16fc38287810416389c34c87d30e3a082c4fb833a8fa72c744de841d26263edc25393788d331a643e9870493ef183c0c1841520dd26b673883891cd11a66382871d04160cec17c82ef14d61e043078a6f13ee26b458283f70d3127de3c082f905de4f1434cc69914e92006339880125d91c1638e89f714d64c849ad82fb0e0a29dc30789d914ea29b453393f503fe4dd441084a5100a4594538470594ee27dc38e932126b60bec30789d914ea299c9fa873b02721c129adc60d0e3a27dc1068e2713e24c840b083011aff12dc25a8433a5ea0d3421990a69acf10cc25b49f794d627dc9c8808502c218342df860f137a10746b98d7f26262c74252837b26f2359a989c5b114ed35fe4fb808514de12dc0b0860d14d616fc30789bd272210746b98a7526d2182453b861b1aea17d432b935b27c604e453347d38e3a4c8417c820d018e183439587d31ada4c4a4f8c21b043248524e5d29913e204644e5470583fe1c7499082ef0c1a4dac0d992988d332c7439c898914ce08046bf46958d321c1434a536982c2233446790a6a6b71cec0ff871d0e4e1aec17793689dd718240b085f693ef317c4fb4b1da6b62c72716ceeb1c59503e39a940e994703f423e8ca2a823194c08c8464a21f19d4887540f89f214b2a06c6510c9e2b124d2c7390c9e26924c9c7230bfe264c6368a72934b503429649a3934a0fcc4d1540d9042207c42a884b0d261c2c856540b812e0962a04cb4d0ca22cf23f2cea90fca3e1aa03c4dd280b07a42515403822e28b2775c2671dd5500636f81ad8ef606b2775ceeb04c23a0288dd11b23c91dfe3db877e817f0fbc05f51a7a34e490a9ffc5ed0f4607fc55d83ef22aa1b04550831f1dd228da3d1c64f0f4541563279054a7fb044c51653f1896a4fc425b53fb8c9e4fca9fbd3f707fe0fb458153f988d2128a606cc0d1f5e0e2c7c553f795f60fbc57c53f594da0fcc53553f38e6213e40ff9325a39e1c2c99253f188624bd23d1c7310f45442e8ab910a8f4713e40ff87a2a7df09846a049d783fe275c326870b1841451e08a81b08a1b14348a349ab934a0fbc4d55037a06e1a4a371c1130dc54fb6398864f0dc717b428281b10ef61b8a923c7390a69443e923910ea7d71eb43da82cf05020c1a9e8c11305ee1ce49e8936aa7d307f4774c113278d3b4677483951da14f9e0a782eca677044c67884fd1042207c3b586c702ba074c3b2532789ba119c28d499394f629a45338a7514e21b0439a91ca8f47469c99341658e72193c4c9416182ca1e8c0b087810bf20cac1908aaf15b62b5451a8a9f0e720ffc99d416182c21e8c4f4522393b20a6c4ed4c5f93b20a7c4bf4ad1980e30241c7871e932713f49118cf08f4705840b285e10e3a17fc4c9932105de2b4414d8c5f0f020be43d193df14fa2a14544840b1081317e38e932118be276a3d1c71d2642183c3d1807b23314f969b891729327264c9ca93d702c9264e97c860f02c2059438e93e7053e4ee44c9897f07f21e041058a1d06764f944ce8fff8c9e3ffa9f3d2f90c1e05840b2871d13b2082c19d85f927cb0be42c4857d0b0a152c190841b055e05f46c7529982264a628ddd1bb26d547268e482d2a7c71c7439393d585f61aea4c9c993053e29b29dcc997053e29d250eca1d26b54eb68389112a7271ce456d4e5595ce4e6c5854d8f98161884603cc071b1e39547484c0b98163a0c6c882c11ca54cb602992651a672f5c039471f8e3e34ca82ac6dd0e161a4a713c9f920a9065632786e282c34cb40b0815302ca161c2be854725f20214307841d14ee4eb49dc800b002a033c71389f903294cb60b285f90e3a4c8499682ef02c20cac1908a35153e4f54548532d82a6059438e932105f64cb41f581610bf20cac19093e2a65b1c7410693210a964e4c99653e395aa2b6c51a8a9f0e724cee0c4933a98bf)))) (q (q (q (ReplayFast.packedGroup 6 0x21041318267279638c209ec2ab02790b4625982d08abb1c748cc93208967036c38e818326410b4606d8bdd15b606ac56a8aaf0e3a036c99082f902c241e49ad8739096615442d2860b26be30342fa832b06422a1c8ca8a3515222a7c0fd818905a214d2259caaf01b608240b0907926b6308460b834918ce18441bf855d0016005406284b30165319e06483d521f5305e0d58161182e4d7c62f4c2183560584610860701924d7c87d83d518bf17dc6064c218c220dec60bc5d90b9e3036714826104ce3bbc76d838f1a812ff60fd93c697bb031c9cc90fa96bf0244047817f03e9072e0da80b281b7036c0e58b59a44627a23d1c1e12349072e0e587a315b52c7e07f812a963b00fc0598b1b803a04b258cd111091920060ff82f710012c5e324869495eb044c0fb87310c9e29024dec29903551e8e3d181cb01b64be44de8ad4937f147c85b88a4937b0cac39c871d26420bbc51d8a348f471e8c0e58ad48f47036c0e587a29003193c39c93248f471c7497c932105de4fec56e46e39b0a098c6ca443389fa4eb47dc41cb82c24c4c06d81cb25f20c840ef832b041a06ac14d935b20f2288c08989bf243200fc06180b2844341c40d441cb81b606ac14d81cb1511077e2ec82568397036c0d5829b150a06ac14d8a8b0bce1e8a0d9c2f71639036e0d980db13cd06ce0d980db15ad06ce06d8ad515ea072c30681b283972bd438e932106021c7457a932105de08344f880c702c24d6c06d81cb0c1a389c39b860f02c226f455b8aad086616c44008ac6839705843068e27035628f44f880c726b61cdc30781df08661b8c2d892190bd2072c11046e394521b8c55941df825e19a4a0693af27fa077a57ac0db277126f651981f70356044c0b090790e6e1cac0978abf0ca24aa4563814f03ea35b414489bf0df64cca371c64f0dc50c160fd818926ea40e418240db8e3a036c106932113e2058430683011c4e35fa06dc0db13d2317c06dc0db137a2b6a578cd67094526f606d873b0c1e2d640ff871d143a4c84177853515ea207c19586c715e228da06dc71d01b64c849cc937720dd036e0ff860f1376491c4118761137a2ae4557899900de02ec06d49bd8c1e10740ff816126b606ac0b085ff278648242f0826720f24e0a16ac1ff248e208442a873902720b544de920a96270a2481949bf937e2c3613382611b5d2bde27d885e95eb06ac9ff8ade95e7142c8dd4af183fe044c99f936a95df04e433a93b695db491c3398bfc95d7137c2464ae98436086410e91ec95cf4e5451a4a1d943a2b6a572cadd053e2672571c59d0b7d268e20689a295c300641bf41ab835629da522cc0d27a5290e2a985590c2120362928ea90d8620323bdc77b2159290609c8675206d264e1f78f86859f1cd416748f58e6a044c52048f383de03ba430c13b2365216628194008f531cc43d447ab828a12b234cc7370c9e179442c869083571a6488281ab0e3a4c843d58a7924460be4479832b14f629d4521831f10c20bbc4d284e513250b461558821103a1ebc3da82d091e71a6488281ab0e3a4c843d5922314f229d451082f914ce23cc53d8321148607ec39b88f50a69290e20593de91eb208440e87af0f6a2994534818905560b461688281060923ce327908890c31a6488281ab0e3a4c843d58861065619a40b08a3d0d3229e49ad8a7b0c9e4e2a430d1050d3206ac38e93210f5605849118a7926b629bc510811927be0d6c0be91648f570bfc91147a983f6305a165c189212506ae0d5871d220a4c8417d8a6702720bbc53a873b03fe0b2c195831f14f60b3c53784050bca405c4c944b38e5602940dc80a120410b3e0ff811709ea2d7a165ca750356441439d871d26420bbc17d8a670272288408981ff080a4daa0d5ca79220a06ac38e832b26420bbc53a93fb14f506ae38e9105059e06ac165865b27222882167d1050e3a1cdc99082ef14ea288453d81ff182d0b2e9768a74850707fc09c87372736044c31093d902bd077e70b861b26d106ae38e910526420bbc259869902c21c8c2ff81ab03be0cac18f8667055e0a0c5718b1915de2c7c57b873b03fe04e436082ab23964fac589881d10c231b458b84e523ca187491642838e3a441418f832b26420bbc34c85ff0e6e23d439b871d220a0c7c195932105de1c8c20281ff0a6a4e6c4108af1050621543278c6d0b2a2ba2141caf115ca2bac32786c109ca473a0efc1ab0e3a441499082ef09661a640b088f315c62c645218aef0666147c0ff8139022629141908af703120aac570936f0c920b2c3d587a903be1eb414182ce95c3062426f85090eca2c5c3b887b520b52916521811316321cec58f8a4189fa46b2479c71d220a4c8417784b311e6290457681f70272044c522832115ea062415582d30f621de40d44a4589661c74882932111e629040898aed0cea04e40fb873705de4f8481b4a3f807e04aa51ec5cf0be923ce38e9105041a4c8417788f30e3a441439b932105de28ee08984fb235923ce51d93db273601ac1f583f901de032451e41ab8e3a441499082ef09661a640b085ff03560cac18f8665055e23cc58c8b0d163e2bdc4ebc6530d823082479c73711e623d65708af515da2c6c9f0833305561b0409c867518ce4722479c1ff11e62c3c9f18af091e7147c32789d715ce443c57941ab8e3a441499082ef11e6) (ReplayFast.packedGroup 6 0x5076226911ea833148429180f508514e7ea0c8c9d283a4e7aa0fc0ff004d5076a0c84811939506e029836ea8330ef41df83b119ee340c666803f038a09f489c541588261fac3c554138af6088a95bc02d016602b412f905381aa414a8f8c59900a21f0495b879123e1466e9ba919b09291e161098784a62b00ec02d8080a5d719fc3964ecd813e4c52731c0672829393e00792ea9b8f393c16482bf1b8d34de7668ed3071e34da4d6d4131cc626b2a0bc18302fa2b42a0ac5ad06fd504e6978d25070e349a8f5c31523d5393e6c682c11c9d50362a885490b8150268c482ae96775024329864f1675501ea03895d0ca225f2a03c6530c9e256aa00c2910526033c11e53ff9c8a0b246de463d8c8218f439653fd84fa4b7a8bfc5a30479400e39886c122fe400c36f51238d72448a31ac6370c6a1cb20d7c1f9035d4fe62c6866ca39b1cd427a86530d82473429646798cf619e42b242fd85fa45629fac1ef07cd4fbe3a09320a7c71cec9f153eb8e7a1c02314c73708224f8c410882310aa210c34787110c514f8e10084110a694f869dc8aa6a7bf16a43964c7798ee16ea9edd40d27b531b689682950c1e31b20c9c123023a43c40fa819322f93e8678c88d89e0f491401390f100b60a52609cf071f42304a9edcac30ca62b7a14bc219052d4f6615e8de49c0f1cdc703485390a61b729e9c14303094f3e7858f2908ba36e29e5c5530b753c1e7838fae95c3155c57053c78aa601829cad3951e1e3cd42308dbc89d713ac32690daa787017404053b9958616c4560539f808e0d72423c7370816211a9bbc5a10b7d1a8e2be85510ba21a8a95ec0530c3615a42cb838f259916762ce92bc957b4ddc56284e515794dde27b93768b8b0a742e2483d853620f2261c4e109854bbe2bd92ee9e1b0714786537d85ea4f3a8b4c60522d143162ec90c495e71b34579450d8d9214327dfc6871f7d10fe2d6937c87a3175c1e84149829210fa811c34920450dae1a0836a93f301749cf45a78b4e27e29dbc3d5183905760ff815ca75f003c00b80829e130ef41d98f08a75b25844b4842312b14e76557840515594e6e2be85f6a1ab100456a41578802055a7f4c587249d3c1e7f484571c293a1e7438d969b773c1c6dd90d49ff33fe48ca5395a72a370c22d8db6a72b117c22e8f14a7231cdc9544a9b8316062454d48358b4e08e23c2c5cd0f0a20d29c5c5830b7d4e161ca83891f814dde2708a30a6df402487253698aee3a42980cdd51bca11546ee52ef8ae615b47474f878ade15d42bd8fac9ef34e747404f639ec6118422b8f789ec73da422c8f628e9b0154108808d0e993a1e22b8e869e1b00fc2398f869e0f435422c84611e19351600792ee9a6b3534690cd2104ca34d26a1cd451e163c1c6a14d45a6023c1c1c28d44a6034c046a44f07871a0e4c783534d9e5a099475d517189f607ec8b8533f8b3a15f42df4d4b9a96352479583951e15352e6a58391072e350a6a5cd4b07263c42999c8f30f4603bc5bc80609e333c646a58d45070e350a78ccf19071e0e547835325896e12b40a284a2a507181c8328e309da3238420588e49a7b3b4469b8d3f072234f2768ced1072e4a0a883c645220d4c160188d0e80ef00b403b530187123c5a976c1fb10ad3afe7898f1b0712353275bce471d7e099479b4eb5876a0efc7844e3d9d6a099471d47a19c7a099475b42858f420a123d5c7ab0309413625b93f90969290617a8a4090af1cec42b4b49880a2d2242bc4050bd2215a423d3750b62211a703c5b10c5137b670384551bd91d960c584e70ec936ee8268dbaa53303f4096528387263b4a923c73b10ad1b863608189035b06b4370522d8ca6473a4e9c67505e61eee39c89d28b2b1ce492f859486130cbc33a82f3055621ac3d987bb05a70b4c0e98308a43314243805137840244da8f6c64d09ea473a80ed01d25e9479602a8230a0e71cc483951cb8bca490a8e4c03701592036274880ca3770d9497a51a790a24eaa8d2c1f723c546662e785f2a2cb080492351418bca059236dc84b0db52bb639c8aeca21f4b5c51f51078212112236bc82d0dae1a3a882c05522811e561408794a16f00dc03f50ad86f201a2850c1f702264d323bcc7790361413e8278074a1270cec0f182ea909f1884427503f80164a0a633d2d70565282e63383ef07fe24ba1f6c7230e4e501a05fc0bf14060fb45055039870e4b1281bc387181140ce08492f4a04313f48d350178b0a17ca7dcce0d1d120af47aa4f8781fe04b2777c5e51fe13b6e08991ac9ce74c046ca4b17962e301a6becd7d0c42186c6ba4d7d9ae618746be4e558c760ac2718c0c907c538a62cb90349c4f0bdc3d44d7f89ce13dc59a4d678afe4d6a636c5a506f52bc639384a315e20d3450b48f383c623ca3dcc1130f71319e4a283ed126d317e2eb83aa984318ec8504c178e560b46048808f03e9036e06d820b0e3a0b445eec1830675157691480b085a3036c168855d02c24d6c105871d067641e40b889bd0356182430681611c4e317c42049bd8e560a24145930490834f0c55741df8e56077ca05903e8c23041418782ac80c301841bf455d85a226f2259d3ef1a610b460b082d101b6184403d900f0aba12ca308c16105a2036c83c8bdd096705849ad81ab0536036c38e85ff270a39cc5448a8508164c8417c82ef14fa)) (q (ReplayFast.packedGroup 6 0x16243fa87e908260e5c5c6805d006e020c2918b631591162631785210a4650ec217844d08b203c49348bb883af075c2a2c077222205d41df87ec842b05d41df82150b221fb210ac175077e01dc10a838b072e32045c8847906c108560ba83bf00ee085462a8c80842b05d430c83b5273e0efc2b580770a4a147c1a0859724fa1f443e787450f9a1d2c3f58833082616cc06a821518aa323464280950b1108562b5846706b63214263927b220e432c2e38c5d0c9608542a24b398086025405641758b2205d240bc5d30ac91fc61648bf68b2301dc888447385922ffa0ebc07718a905d60eb81750b224e7c2b5847308aa44740198bd518ae0ef43108cf308fa2ce2239c47307623322239c3bd073633a4679943d098e1564239944317a9164613e8077077a0ec48309043198112f62928521011a17341d041759932434c0eb939f0a3a2f8c25e8b8d0b22358415f82c504be0b2462e8c6b1772087407e803f03864e1c9498175246a02c22c8cbe3005a4e7c2b587870f1a1e243a287590e9249f46408591191a125c8968c0f0b3201442da840900e516463c687590f0e1fcc29085230c5e10bc002881700e512f65f181d7273e12f4646942708da1644a1c44bda73e1484291862f05922ee43f88c8124fa1f443a5943b085e113425e47f180ba4e7c31785210a4605ec01c807f0fe210bc07892808fe30354292851f0fea1fa43f85281807201740bd807f069203dc62e821d004e028409550f98aa217da0ebc077273e0e441c583972222326464081d71719164624b8447285912f60788c8e83af0174a1a81d717c6461c5dc82c7097a31aa0ebc2c503ae31aa03bd39f00ee16042c785870b2243e467d8bff072e2e848d18481288143e62c7804322ea43e472883c1059212045e650f99ca20f045fb459180ee164487c9280a597125c65f50f98c3243e295dc5250a3e0364a0a8d60a503161c62b862121f3147c5a24b5f802e04b23f7c0fd02611efe1ed80608b2301dc2c7858117f6161c67d939f05922f441e0928119dd01de2a4939f0a4a147c87c87bf00ee511464c83b5190a025493d906b20ca3234266942f0fea1fa42c88c950b062f8c3f79429082516469cf87bf00ee511464c8549076a321493d8c8d012a41ac83284cd285e07243fa87e921f2149428f85af0c3216442098041257520de13e85f8902f036462247f1a87e104a2c4c1c9287602b422c85888fdf035404a81c9286602b203bc7bf00ee32542be8c990fdb0f0464845b984be02c22c4c03f177101de3df8c91273e0f0464c858917c601dc62241d785920afc5dc936118b901de87c85670a4a14840eb81db0a3e18843f785b925961a346408b5f171a036420987f10fda1d6c40b80770ca2193c3b485068fdf188487c85250a3e20cc41b87450fde49f42098c8101b250daa1fc621188950e6640859724fa1d1441992c918891efe9cf9439287e1efaa23c3bf19e51efe3df83bf18730ef467947bfa1f2152c2a4856707d616241de83b117ee330401a906b223a33843df8d5d05922f323dfc035195a470493e8ce70faa30e43c787bf189d50fea239439273e43e42a7854d0a92159c28e944908aa4474a1d8029005e00cc3fa87cd24fa0efc1d8944d0b122f546598ba119920714a1f944aa89b153c2a685490a3a2dfc5d38be717d601740e2944b812a41ac01380f928455126a238549289216245f9927b07622faaa24c4df0a920efc1d8943ca88f50e42d7821f0b22511613e9042a887118423390caa8734e7c87c9438a197148459a447388e6432aa20c2c917a950fe2928523009601741b78cb2a23b115488e5439a872116c22a83bf076250faa1cc567077a0efc1d89439287e44761ac911d287550fe2a4943d0afa33bc662927b19c950f66798cc924f633a2a1dc5210a4618bc2135439806a50e42be858317fd50e601a8bfb0b1250c61df8cfaa1f315242a390f928720e4c1c88385173e32c489993bd00ba50ec85b83bd076233bc6628a09286150ee0bd818317a20b1c63d5439a1f232541c58c81072e50de5af8b8ca86b00e401d8bb923230b245f14b5f8a8e49e424b8c8d16c644cc02e854f0a9a2d7c85b80c9014208148c84b638a3e05ec0c184a9094e2ee463584590d1a2d8a5afc0370a8e44cc02e93bd0a9e1534290851d0a3e2d7c0749431188a0b44310802703362daa5afc037015a2d7c942543181d22de2a11c03720ca0f6c04a84cd03ea03a405650f98afa508c64c83c1076a324464281c9012a15248359065099a160c5f19431059243e45dc5431a86250cc056820916f150ce01f9426a86305aca13542f8c5e153c2a685210a4610bc21380f101ea11345dc803f038a009c056812d028205dc5bc542d857e3172a15c095004d50a630e8c44a84f0b245dc54238afa0e4c1c2854f0a9a15242a383bf076232cc5d08cc920d60f6c01b805d277a419404a802710e605fc074807ea73f4e7ca139423193a0e441df8cff0afa340aa13d42728463272a13d39f0a3a0e4c1c88385077a0efc1d88ba319fe32dc67b8d03199a168493083d924f2174c943849d09961cb437985f2a73f4e7c5ec85210a46508c64e8033077a0efc1d88cf71a0633342e9927b19d603d422b84290e961f141ac857b284b434c6015423a222161c68183c1271a33da93ec5250a4649f2a10d11d2831) (ReplayFast.packedGroup 6 0x473a1ecc6610cb215921bbc60d0e5908560fd913c83af16841bd419f833e1f420cdc03728550126292851f042a01240cd86a907ba075c23f847b136e1614376866683af01240cd86a903ae0f7428e83eb07be1bbc98886651382131c256871d0e360ddc1ec43df83ae066c02483eb23720f7c4db85850dda49ca1efc19b03ae0fac8dc80490b163fda1eec51f0b22066c02483dd07be1aa493b89b70dda2daa1efc0490cb6156423f9017136d0f76024847b0a46147c3fd819b009218e438e87190e3614741f583d90c961e5c26683778dde1aa41bb851a87b305d41f343778bc6080c25b419b8a3e066c024837708f616221bbc1d712de0fac1bb8b55092e2d5a1bbc96f07b207ac1ee83770e42126426c43d9874625bc024851f07d62da41ec87210e4618dc340834b0092159440b858b18710f6628e804912de0f7c1f58b6907460d2c20183d90aca162c4db43d98336147c1ec44038a3a01244b783df07d62da40cd851f102e0f661ec895487bf18e426c81e916c10f664b7851d07d610c426c81e90bd61b321d2c51b246d066e28f85230fda066c1d280c90a42100a1d2c3a507d6066c1bb83d907c20e8c1a586850a3a012431a80c9089a012428f9277126a15942bf8b31137210245a243d98e4212843254377819207bc28e83eb0e5a0f641a4837707b6147c49a89c10a890f6625184cf07c10e96393819b03de0f7c25180490c720d341ee80c90a3e270449a8a168337075c1f58b6900920f64356819b07c60e941f343d983ae0fac5b4844d009249dc25b8145138a066c1f183e70bd618e42638817136d066e4e28049089a49dc0eb88750d920fac1a48497093a0de45a183d912ea13745aa819f03361be4830802696871b2428e872c938b147c34046cd8d9a0f9a4dbd01316d921d60eb83eb16d211340249277136e0e8c5a1869d0d5a0e9480b8c38874b0e941d1834b0092113493b851f07b21a045988875168a404c4e290ca968701242269277136e075c28f84b7028a44745b18d670bd64abc5a284c7168544760eb89b7089a012428e83eb07ce127461c85850c6a199261cd0131871432e67984c70bd617f4830cce91932115c01f8bd4936f0fac3cb8975138246644db5013877a0f0464c4c398a3a1cb42658b6da88e32425b5c66900912da6305837707cd2d8e02483d91ace2cc65988391071632025b0c5eb0c69205e1a58585102d2d0e4e28c39193127161df86191929270602485850b1625d44dbccc9076232624bac3b5077e32123e8c19b004d192e0f583db09b9100e201864b1685100e20184011389192e20489b68093147c02485918a421f42209c3e107c61c9c0bac1ef094501de0f584dc8093104c02481750b220d3403b851f12de1a045b545918a46147c1f5879707c2032424b89c108062cfa0bacb690826012403b851f07d625bc2c8834902ea1e5c5b081eb12ea1b2426e41758092192c226817500ee0d6c5718b6296d32da43254b5787c20f8c39191a896ab135426b8723236d2d3e0d0912a8c97012429285230a3e192c5aa8b6d16a62d3c5ab8cab8862142498e4b6d92de147c2c484a7094a0fac03b804916aa192c28f84b7236a2db43cb83e103d60d2426b8b610a1225d25b6cb55236a12dc024817500ee147438e872309aa31dc23c8b6296ab148428f8acc8c974e7c290851f12de192c5ae84a50c9e2db2325c96f273e149428f864b169e12943278b548c970fac03b804912de147c325879707c203241a48b61126b24d420188888c9701dc024896f0daa05d428e871d0e46192c252843118ee13546628479192a46641dc8cfa96d710ec50b47ed967e148c28f87ec96d3194c9cf4b63998a0ec464a4b6187c21e5c24b837703d6151426e46cd893a1cb22c8c3ed07c1151636686cf0ac901262a28175009233bc2c883bd1929012603b8049077a0f048868c990ba61faa024c54500ee4e7c5b0901520222f3402487f096c3151464883bf19e6174c03b87ea966332c41c28c94963703241f349c3808e404a4dac577223915162a2896f8a46147c3fdcb3f0fdb10045b445458a42147c2a287d1968210045b54783813a0eb22f5c72707b2128a2f1c49f07b607d22cfc2c917e515163c185450bc60d2c2f584a7094a14240ba80770a3e0fac2f98681286216ec9ad859f0b421f422f5c783074a4e7c03b81750a8a178c26584c70c96118422a8bc919ca147428f85ea8fd709f42fb47e98a3e2cda3c1c54520d51ace0068b1a8bc7104c9cf807702ea131c2f18c55191a11645dc8c950996151428e851f074a17ae340803f0bd51a0676889348bd70d2c2cf85fd094616841ec86b30b75178e325850908f2151403b851f0bc62d1c5a285f30bca32622cfc59f0d0215922f1d39f098e192c23c8c8d28761fec317834502ea325428484a50a8a01dc28f84010b7625bc2f98b710b2632642f585e30f051f469fa89b48c97147c2c4cb3708022d822a2c1d70746104e292851f042b055c59841d783ae148428f84011681075e290851f16d505d69cf85210a3e05d430c83bf042a15140eb83b5190a02542c48c8d0826192c3e889bb07462d0420189c28fa3127c04a851d20d641941ed84cd03ea070405880ad2846097c0208b8d17c60e5c95d8c448c97148c28f8b688b13125c23384c7195615642214413877e186406a85250a3e))) (q (q (ReplayFast.packedGroup 6 0x8f28dbc31d056644728d4c327119121a609c833110d247a288ec20b05f2050c88e82e8a32f229c5a7889c9f6f246497a895e9d1b06248f4488590fa4bd4442488f9d1a0af47ac4883911e21fc2d8888307ea006c1a38013069210747db8bc306ce01fc25388849e633cc48cb51a7a34e25cc39d8978a34f1cdc39c8970a3330b4c44d4f31864e466225dc34706960d349ca8f251e6a3cc425d8950a333008400980aea32f008400980ac95eb243444e892b15ea24b2460c8b925ea23028cac0210ab61c8c365825b052546361a5834d263945063009246a27b070c24648598232194c42c51258c1e0d241a580d307d1441e3909324a04b065c8e3501389fe13a44b64f6381a640926e3d4071fe1363e17d867f05d2078c8334c1d840647e2570c3df052507c657085c303e21e0404241f195c2170c0f89261238a401c8924ae183e23d8c63e805d15c24714859932906fe30740f581e5018e154c1489129001e00e46e3824d056632bc12680850aa6151c3c083292026199c20e8d8e9b8f31f402e81f12166079406381eb225200e40078085238a3074148837f0b52154c0658f630f02371c158910723d60dda883c5530a8e1cfc20e89bb0cce302a570cae100ba35fa4e3c9c727392b86896900515c207c4731912707be086402e8349220e1f4a89bc20d16f1441e104807b0ff2060c04d913721dd3d8e02e803b2786031c8598e631ec6449a859d1c5183a0a52803c20d20cd3dce32580849da3401c56d463d8c7a1122369d3c1062e1b4a757d13d15a9371e0a182f915c20baa0f8c05d03e235fe01b80809acf2abc14e8a8083e301740f887d298270c049904ae18b521a1c93c4abd85f24382541c31f144107c607581f08a672abc5588aad1566450451444eb9452477454b41f183e2032403d805d069213ac1c085510aae16946b38797027e274483244eb828a08240f880c9231a371c21f8c7d00ba0d2454184eb0a92153c16889d10a661c748834a83a73a082406487f9030e0514168807b1da227448c780270332129c299872f0e3a1cfc3cb9287252a304c5708abd1505304e51a8ad524362b3a570c40b1d5e2a12275c1f1019246346e3805d069208243fc8187228605148598183094e14cc397873f037213ac5418abd11b22ab451489d11afe085255ed3b90b6228d456a84f704292a0e56b8adf146e14560fd843289d739fc70082c31ee507c607281f086c30fe455241f180ba0dfc2a9854726520514570807b041246346e3836506921fe44e8918f2166060c24b84a706c214cc397873f0cca14540f88a8315ae2b3456c84eb157d2a0e55e8a8283e346540f8862118252a0e296881d0fc62a0c4dc8c1321b61a34544916915752a0e55a9169150546366e385c28f732b6454e8a33055607dc28287b8a30b13e42798ac49b8f01743c087d292df371c4b7513d932e0a7454245d18b9e1744396513b82720bd49075137820a009a4edc9db053a25fa830c57b20c144ae31c866ca23b1c6c19d5107875a1e5a865c549253942468f583370e59359e02e8349004e066c6b34e6b9f0e4bbc73585691cd1195e32b865d0ac9418601a9060a0a7414c31093b4a0c342441ac50539f3218747d64f759cb6099c7ba501d88224772809cadd153e2b6c1698a90a00f2a2414e899a9fef1a1c1804f6384da421a766c2630502172c1178003049128f61df83b51f2517560b08a3c84af175412b4e6d84e647d26e6c27d208d09462ac82509ad3032406183aa9acf023c3cb4257a6a2095c04b82949a47031c14a4cf9817635a48ec93e299eb175413a8a1499a710243134cc3828639d2657c68727cd325e77e82bd1b8525be4b78e6c9927289c1698a3898ab082c9e9425184a242a2628d28b24c930ee1e78c2898730eb45ee93168997176c26583ac97f30f3c7314bdd9d9a449c1d44bcf8a9216fa04cc09907a60ea25ced303078a105a5b6d2f3079e4044005800d251a0dfa5b5c58118a92da6263844885fb19fc17e4b6389e2401a5b0d01d20752d5e2a485590cd9203e2be85f28fcf1564224453384162f72262c52923190f2e2a9854b0b81073e1ce86c3031e3aa4262880f039e1f9c1e5430784820c1a071c039283d037606e81cf01c51316299919709892d562039136968b0b047254b438e66472a598c56d138b0e5495c49c18a8e154c33649b99ec64c024dbd10725e925d696c81f492df087c6e38f4b057a37ca4aac5730ada15dc7f949358ada4da243ac55b0a9a17ca3fdc54707010a5e10d82968fdb19fc17447d1803a003409545b58b3216d2366c6ad2275192e3c085c28bf717ec5fc864b21a633d2325d33d1986192c1dc8c928bf717ec649864ba67a330c2958c6519ea0ed420a8cd283af14a429581d68bf71b345ce87ed0c9615ec01a85fb0a561f44669905308351f46293852b07621f42366c52b269214ac29386cd0fa341dc66146cd8762334a325c5290a5601440298c968bf7192c3e885fb0d991fb6294852b072a0e2439281d7195d1b3636687d19876098462846cd99f20b2412f8bcf01261a0601f92be8c9733d41338c508bd703d422c862f0859178e2f18dd308aa37322f1c46108ae3d4a2c8c043015916262b78d61230a4bea250cd230445100e4f4811314690b4e17982ab0cea1b048d387ad0f6a0b4a1efc43f01a6398a1eec4fd03f6) (ReplayFast.packedGroup 6 0x143c20980bb0616035439c88ad05aa4e9c29684e3114d0b5639c851f115a0d1c1a4834b069a208440e876b05aa2f0c03584c1114e226c45188ab11420cc42d886011fae3f1425f882c898322b41a5913b122e246c3cd891085ab20743f1882110aa1ce444f890f125e04e417a9213241620c401582d5265a45a205dc7390a3e006c1a38013069201fc4dd887711062f0c40e8201113e24e44998785121e24bc3f181390cea180405d874f098220b2287c349069a12d497a86970e7206b4012834700260fac28788a9083a158c4578877104221544358649091a0cac095436986920d2c1a687210e460da243bd3a722ca21da457c73f225d158e2b1854d06920d2c0f181e515e20fa2454c349069a12d497a81ad0e7e304a435c6930d2a19d46e4483183fe4daa287c1ad0a1e1ece19492928f3710149d3881d0fc63f0c1ce913f08f63f140ec91ff1f8d1db62b683630b2e1e6a34bc18f035a0d241a68f3112be4bd4253891911520bd48d38971113a1ecc46288310eda216c34b85b1126d20c625388a903ee0d241a692f5123204e49ee47b3923222b44b38521115e3cc419289270d860aac43587b326f9063e0c781ad0042004c3dbc329015d0c2e185894f12710c2e1f9840b1291063e47181ad115a04dc19483210656230439c86730a4623ac46188b5117622dc0c786c304860c2c3db88310bfe181446a88bc91d71ce4800921b124923561a4834b1225229639c88a491830cbc19988fa915b14248c648998e7e4c821f8c349069a19cc1f848619b0a369c15f8db090a30afc762450b9d6638e41328f02835b23bc801850b094e06b443089630cee214448e4861894e19cc33a8851122906b6801850b11c61cd42af854d0cce23ac327886110b620940d683eb112622649f1840d127122661a3834910fe30b4522489387d60d241a58e31141506b639a8347069a14b467884df091a0494428831d035922461a4834b07d610341f988911c62252a430c64f27561a3c1798dc910a3157c01291b68a1722648018861118222b445488a32756216c41288510e620ccc1a4834b0a3e1ea4449850b114e1afc272882d0a5a17fc30283eb15e9230680188610abe153433388d5235223f40ff83270e6200941a38013069a04ac460848d2756137c99148fd91aa3edc46248d58abe15343338013004a0694095900310c223d408989730c9e379408981f706020b34398864f25522352430c34b069a23f4456832712e6232439a81ff09fa044c889881f0d8e1d94876886091fb193c17b88a9064e224c1ee86c10d7e3a1a44cd13d11fa400c09b8905026e22647138327116d23f6801855f0a9a199c1a38349069a129c825913d0e62193c09b8901120a23f4616920d0f52291442d88b707d620940928aeb0a59412e825913d826e2422825c55f004a0bcc09b91b711f1228e2af854d0ab615541a4834d0ce619d445192f51135400e9498fb78a9a157c3338347069a072489e450b8a164092798c349069a19cc33a8fb68f0b0ccc3c24e8786960d348cb493f86920d3448892f5127d22161a4834d11090fc633a83f09b93246c2d8890e97b30d241a688f925ea240246ac349069a237c97a88d491830d241a686730cea230236dc6db103d2bd61f088a0929f0d241a583eb07f238c4497492386920d2c20a841f122703241f448af866604dc482489d8c02180c4a29125120921864958b4f12d507b60f6872c8fcb072482547e18a461484217400980121f841d044338e6a10ca3c2c13711f9092e12582228e57180c300894b224a242225dc59b23c90fc648f92f512c90f2627187e486d305d41f441379e6212ec3959293041a006c2aa813720ce465209bc013004a471c095855f25260c7415991250a9a0d1c1a4834d0cce04dc4a588c912fa24ac456832f031207dc08983c9123a0aac8f182f10272372426f848d06d10f26892894b0abe1534333801306920d3497a8963045230241b3893a86d314942af854d0cce0d2ca038dfd079246ca09bc013004a471c0959293026e22cca03855f0a9a199c18e8349069a0da44968921113a1cc408c82f703ee4aa457a92f512450da62af8025063a0acc1b483f1233222ba1f8c18903ee044c6e982ab1226247c360873110b10da60c4832f0abe009418e82b3224a09fc2a6801306920d2c1a692f5045230241b482f703ee044c6fe8bd907e225344b283c910c10fc608981f705ee0624360873110b24aa44a74369868e25bc1a48c0904be157c2a6855b067a15541a5834d115e22844f188a30a0604642f18e8706d2400c7058dfd0c6615ec3c24137a38e4a4c18e8137112622bc44e86c10c9e0f7445441378abe15343338136835b22ec46582d3117104de17b8013004a471c0958347069a123426f9293063a449413891450e4e04dc45e88c711960fc44d288c4826f0bdc1a4834d03ee044c8ae813703a604ec251892312ca258436087310bca06b28e3c55f004a4a4c18e82b30036155488e9195847a09c490a5173861a4472395c4bb1e62031c009834b069a0ca48ca872b270e1372395c3210042156c194825b228a1cac06391730e7e4c8410680250aaa068c86681f4a1a312bc98484a289773cc40638021064e48a4868832703924094195855f0a9a00842ad8347069a401c333831f04b645140e180db091a501c25d51b985be)) (q (ReplayFast.packedGroup 6 0x4e0108897067a23a409b88e303fe1cec009813902760f245ec829b10ad004e0ff801b06aa4dac08b810d22ee0c2c06a806b01761d042a68013067a097c807855f004a0d1c1a4900726420ac435c86b1181225bc6038ad100a615b495c435586aa23a4449840910fd0d5620088e8869b1cec418433d867a238a1a5c38f1ebd0cf646780bb00360c9c1948781116623bc47a8896864b25bc81b8c0686172374037887a861309c48f542d59aae0e1c6ac425d87120e547b541ad89ee0b2a00dc0bb0f02006c44b40218f0202ea00dc01b05de06b200dc1370042006a11fc3951db1008618480bb0abe00941598d8e80370c24178801b0aaa08fc010855b04ba004c0a9807f121a0b5443e890f11f20c94185875f0d8e22e40c481fd022606a2192c54d0ab60cac48f832711e217d448d82430bce3502185c0b903fa054c012834700260d2445c812b022634246838d0f1a220a041c280e086130bbc18f831d002600840d680aa839f1cd488941ada7de02ee18481cf061602ec1a4834b069a06b44948b4f12d2148427491a712e20d549d692f512360cc433a839d07d614b440e8325097e20b42ff8922864b0c240d6834d0696073c4948b4f017625a42748357067a0d1c7c883250a210e761a3834906960d34209894907de0e741ab8f8c86ab06b44b891a706120d341a581cf12522d3c4b484e9061619441aa83eb0a5a20843ff846306af0d4449c435586160c240d681cf12520d341a58b4f12d213a432880bb068e0d547cf8f8f1f2a3e9428886f9076a3e8a1aac30b0612194405d855f0a9a19ac1a5834d1f960ec47ec433d835a25c40d6834d0696073c4948b4f12d2231c184830b0042004c39c90dd103a1f8c09b89071326252426080ac835b06b42a6855b06aa0cf42f9834706120d346dd80bb004a004c195813286ab02ec2af854d0cd50cf6184830b0ca20d1c1a58f251e760ee478a41ad835a0d3433880bb06924c920d6c1ad06561eca0d6c30b0e6e0c2405d855f0a9a0d2c1a6866510ea0cf45a790130a220d544bb84050a5a208442a81ad0c36501c34741ad868e0d340d643558c9a3bba19ec55f0a9a02ec332830b0e6e0c240e783470696249c49684f90c9a17947ea8fb11fe20d5c28886bd0d2d0c2605d830912ba073c1908920861302ec0e7892106120c7c45f43098176073c490855f0a9a1b543328309069a0d2c5a7895109da069428c88751b8d0c262f28958839f0cf405d84e10612157c2a681cf0cca501c4ab84f9117e07241aa435789f20ec41dc86db281d0d562a6855b068e0d2c1f8433d8612157c2a680bb039e1994181830b004a006c010855b067a0d1c2aa834906960d3432684ff09860ad409b825d047e0d5405d81cf0392146a1aacfd11fce3eac7de8f591dda3ab431980f706aa0d5c2cd85cd0e99130e1a4834d25ea02ec25643f19fa23eac1dc85f31fe10da60fe8a408613073c1a4834d06124bd44b2830b017625741b4896d098625da1b4c1cf0176257427088cb0a2a0d241a6830925ea2594291850d06160fc4197836912ee253439c850e8a2b137c81290128613073c27088cb0a1a0c2c1f8832f061240944bb84df0a3e1ce41b4894d0a1f0fbc296881d105a181409b890a86d3073c27088cb06960d3498780bb06d212b2184c1cf123e1384465830b12da0c2439b897a861304dc48583090c0625ea184c521061214361a5834d0d7a1b0c987896c89c3138436081cf034a02ec28685190a1e157c2a6866506161b7c270830b0e62062405d851512ad1b7e3988347069a19347f38fab0dbe115c3bc886689c3073c05d850d0a1e0cbc18583f112da25dc39c88a5137e20742ff880b1d52253446a84e08a1f1414280895c8a1b073c05d8349069a1d3a270c0210026069405641cf839e0d3461287b287c30ca405943c98c02180c49f912517b1073e286830b01760d241a5834d039e13841e4895912e225a42618961083e104a1e4c1cf09c244948d3832f06160f2429086c307c23cc4482889d11161c5c14e84091086381c49b43e18d86148489291a7065e0c2c1a4834b09c6101429688250a1e20bc2ff841f07c1143e339867517b221bc44243c98176143a0e7d1a7017604dc1e48601039e143e4a889671206221c2798a108a1b1304270832b026e469c1e48601039e259c80088c2879325c44b4890707de0f220e7c50d09c60fbc0e7450d865e0c2c05d8f31101a255a270d1a7065e0c2c05d893d128a25244a0851f0986101427086c3127e14b433a8825105e180c09b88fe898302ec1a4834d11aa1c9c992430b81760d241a5834d12b625cc28f850f09e61d944bc91a70e5610149b9881d103e212c185892b16861302185c0bb06960d345a7850d0a220c2a286c3250ec913064be850d12d61b0c260882c8ecb23243b2896b031625cc05d895b09e625e48d384050232217a3b2c8c912e60d2c1a68b4f1256469c800474fa20e1a5e1a5834d09ba4c4426a4563a03e4bea287c333227913063389324861702ec2af854d0cca25e405d895b068e0d344be887509fe17940d6cfe51f5211547f8418f82261d9205dc0bb035a22b44b589731276224409b890906520cac47b8321119224ac0fd818b09ce1b0c121903d0a5d02ee0c780bb094e237a16ac90f00de21f205dc349069a12d497a8697031e06b4456834b185a) (ReplayFast.packedGroup 6 0x1fcc41d8749114210ac32a85b30922083a117c3b30bf614ac23c8a0f165e0f1c5f6420f8e661afc1d9851d0c2a186488d418d831a08ca0ebcbad097503ce477844501162ea46028459009e0d9423881e7076617ec2948729264a12d423c81530306231c5f28b810aee014c1c483590f921d6c03880d5082d022e02788ef088a079c04582c90af2083c29380f311f6231c47c8053071211541ac87c90eb64124469408b809e0d9423888ef03ce0ecc2fd85290e522f6c018808b08f203cc39288c1264a12bc34581530306219447d40f3876617ec23c85290d7212b2045c8ef009e0d9423881e7076617ec47c90d70af6022c29388fb11be014c83092b904be035496f408b91de23e4392804f17b611c486b83630f821f243ad87c30e92022c5d28387009a079c855868b2671022e3a2804f070e15ec4778bdb006214ac029807325a2035420e88f6809f11c447785290a56013c47e90f303ae31f40798725041e23ec02688c1059200c468088f921ae21141ca90fd18b5013e4778445068a0ecc2fd85290a5630144678be901162ea40eb8c7d08b203d43928b811182013c015822f0f8221145f2936d08f2151c29b422f84221d0c044804d04221e444158743045e2344123827f180239b45ef48fd91de2efc1648cb891f723bc5d282c916f923e64778c9f05922eea47bcbc711de337c1648bf088e30ecc2fd842108e24d3c22248f184de0892477c3b30bf61bf461f48eb8b06427a474c00b2379238e0e391b091bf2e9464f838919712376005823a91b31ab48c148d585ea4a82463c8c7006600bc5be48c7977600ac5c745278306234a222c5270a52111499788c71795234e29486b90969233e3178631119e2fd2468c5c90b962fb450d8bde919f4d1c5f0477f8b6228da060c32f01821dfc8bd44178a5626ec20b8bf0919702bc00a8080919304ec41848c799da0b245fa4445888a2f6c5d482bf176d11162228c69057a301245fc5590a9617da1d9d33d0a56231c1d983b71916319499e928f117d231e29588c7190e0ef49aa48c78a56105463288be918b161c2fb404f80a2014c02748c395b2193c56b48c18ad615bc60248bf917e0f041dd8cbc917f332c1d98cda917b39cc164930680fb00dc03e48bb84e206fc04345638ac6499245cc0f508ae10aa45bc469223d22d61c08bc290f30b246e2483d8e661794669450d843a086428640ab815621e22e2cef71e5e103e15f8e408157007c00887b711ca2364207829711ca23b42e288cd107a02ac18f88d68b8b21e414b88e511da171419388b09167107c1f348af9b8636cc15f8d86835f1b1c0d7406580ca306a456c09f0bbe0962455c0d1004d22a610091ec8a2b1b0428a48a78142029443d48a5887e0f9473148a380ba02ea0f9c09303e511de2bf84770c721abc33548a181ea10b20e5c09103951a9e8358b4e8d371c9c38e86ba8c6b168c10c857f0d4e1a6c31a85dd0ac91f662d185be8b4b16949ef46578b36015414083750fb2187a009c0130cad0946009825081c7004c07143d980260f620cdc013033515160098544833f004c0cf489f80263c1a44ec013231d19e600986788327004c0c9489b802645aa44bc01326dd22560098a169127004c4e84891802648f2446c0132461222e00992329113004c91a4887802645f2442c01320b9220e00990a69103004c8b3487f802642a2362c0130d8921f600990748297004c0a5487b802640222fec0130bf9009e00980268acb004c2b24877968a38da20cc4191b0521d66088d2e8e2f07ec38b443383f610ca0d6c1fb03591f9601b87e490df1b2490c459d8afe16720efc9bd03bd21ae01a941290bf15ec49a485985f23152184c0930611215e0248bc490830124625482f80923222414c049172d20360248cd49017012466847b3809230623cdc04918c11e5e0248c748f0b012461a477980922fba3b2c04919b11d8e0248cba8ebf0124667475d809233723a7c04919491d36009827f052e43c2395c73120a91c5e39a902085070bdc14146df85e62bba36dc1fb26751b5617893cc8d2f07fc9e84605a5062c6a0efc5d903bd17fe12f88408beb07dc774455f880e4fa2198c271275108ce19882328ab710343ae455583ee41ca2a6d12720f914b69a68e408a3303243cb4409881217a43b1451583122162288c21d04322af2287c7350a690a5e46882190436485414b450d912a438446944e1851e1c74260c1e5067502ae12f801f002202aa1fecd950572395a18dc82902790a5e18d88d1052e106a18dc8d111c20c6c4f883fd09c20fec446431b91a20c6c4f8887886372384468821d0432086c922828f0e4e1c8c0f58ae90636239446b88d305563bdc2608327065222c48ee88ec89c30a5c4a343fd91a20a5c1fe84e111110ff6468829708220ff44a144e99ca6396c15c8d9089c30fe4440429781a6183c14b44c38a9e155c2df44c1853e06aa25fce4905923702231c49d0701104e39985e70db9100617f866887e3004c1f8807922cd0fc600990fb018a459a1f7c60f18bd0f2624b912c873b1a74354872c86af07141aac09522c10a8e13182a286932d1c52784f116810d1e2bd856d1c8d0cf647285e511d90c2e7978db9026f0b2472040bb807a0202012c0251e123c7c1d88f0e804b3c7479483b71e15008626e84d70d92146a00dc57706b1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89404989270dea082c196825300861aac5578ab3156228a47ff8aac85071d046c7884920ce1a9c18682070dce0cb211ac04d06f9054637a825f0612054414191210d4e036c2ff82351216107435591c501a644b4343814f048e257419c873f03ea2b940c381b908662b9a11ac30902a21a9c141825f01b6056c0498425224208d48e28963121a157211ac15104be0c2435380db02b6024c1418425224209fc14b8287046a258c37f8043010e22ec44e46ff84be1a9c06d82870b721bd42ff815b0aba1aac8df912d061a40ea353c74120ce0bec589851c8b730cd4442428382a2024c13f829704be031c106900701b60a540ad8885046a4c8439f82830dfe0cb2141c0a51139054618481510506079414585b90e821adc19d45b9888216e4572825f143a448418f8a150c9e156486582af12c1157637a85ff178624641bf8267066e25344dd8d7502b23dd2220c73f06020cea141c28304be0544049855c82a3097c1418d6d238a0c2404986f504fe0a5c063820d044a41bc14a922927ca07d4393871d02c21824190888311be44443558aaf13c22acc51487330bce07dc5b18aab0d4e10ec22091fb02a10a0e37a825f050e401414191211276010c35585fe9277021c45d893a85070a1c184825f041a24ec141874112cf47ec4af428384be0a1c106893b044a1bd4802830126421cfc196831303ea39d42a391110d562abc4f08a8d155a2ac41418a2892770c7c0dc8a1503ea154473a49378a36145c2338b4e924f09fc14b81b9014a249a494ce5f1276378a37fc30d12511bd612f892d12061bd437486ff0df60c8419590af26a2136c0068015003a22fc98d936302c2161c123825712be363c88e86870256112c49b49659a8a28fa34bc4fb0d2d258e4bf829f13d1258612f8983060239847a1922727b1257e215823c92bb265c14f8ad492b707ec0fc899692b30af41648ec69243117445046859142118486d456580162482262c4c50d0a15923d3c55904b5098e11f82630f4d255e8a9914492a3004c34d45638d1a158a4a7c73f065912ee097820b097525367098df1072a346a4a5c04123b5150623585409293040c85c46f78dee091a4a3c94708ba117c7b449479eca11847bf494588b6377a1bfc5a506fd250e4a18def1a320e246fa494392860e541c38d109287343c1c78de684a709fc14b82530626250643d81f4927f1b9c12346e3961a1b8a49ec5db048d05760ae93a092770af47a04939a24e398c60646ab935a099c3d3469f8d3e1aac1234937891a12c249ac03703e524ce4b7871f072a301a497c257052124b6189809b26a1213e42793ba92571ba437a82468d6f1a9435b8246925340ec25a492790f60e8a3d3c7a71f12358c1c38d6a847f34dc493823f1a71249e1c383891a7d24962d591b880430084289489d847a2274491c14b03e9248600b889e923f1294896491d9a623a041cb8e8e92371c8438c86ba92334c7c48c8d25072e39a248cc391072634ba0ddc1c1037607d248bcd851c6a0b04712491587f63642488c05d1cc642ca20bc679082d243e1908cf4921b010c057490b8086476a484c0510b324b32483d08f02ff05bc0bf81f4920b43e42dd490384be17e2480c89d03e921de07e80268f431e8443b44758b1611d489548ff85860b1c72548fd858639021fbc3f7135523ee9f785c28a8b151426a43fb85860b1c74143f787ee0fec57c43f793460fdc58147a18592325a2e3c7a11e3510b67228ebd04ca3cca1fdc3fb15f50ebe2a185c7085a12e41d74887820207d2296ce2d0a59124624882b089a7134c0f6419d8d92068a0ccc19905860adc6e541999bb60af479e4173833a06640134167807e059c0b982d1110e02b40da844491f341a475a8f2307623c4a47bd3331a850fd60f2916e87e7050c0fa43a38412031c0fa436187460fcc4c88aad16360d821f9c40b07ea265c58d8ab687472abc56a899907e62c6c55c407787461b3c03b83e891df15f49bb488781560b4401f88870159237e123804d276d018e031805f03e91916084864525ed22e631788b891a7014c1c78159005601d2468c5772201233e2d38ae1087d231e00e8130918306d40fa4489891249a2450c8a11182382c22d8dea9183113c2288df2914337b4708488585be0b742df8865813607d2424c67f27a91cb636083dc8e531c949cb8afc8e4b17a44d946c587560ea42ed84d88d7f03a4072823303e91a8e39385a90a320dfa032d3cb0cc90136026806480fb013403e4635809a18d22d2c04d0b490e76026839c8cab0134a04463d809a48422e8c04d0ba11856026863c8bf7013460e45bf809a42422d9c04d12e915e6026902c830301340c04377809a0dda29bc04d170914ae0268c76832701340c942d1809a0b42294c04d2251149e02686a28a3b013497544bb809a326a248c04d231111c6026902288b301344424103809a040a222c04d10910a36026828c8857013485f4417809a1b121e3c04d205d0ece0269028848f013439641f5809a07d2119c04d036a4842117c04d00ca0dfa107c5530a9616fa0f3c7890e924b12079c62f2521022e2a9866a809b4484026404f84da0c348609078809b079c1d985fb11c623bc0f38445009e022c6028ba901e61a2c35c8725118201349478bf0809b013407a845916ea233c1c5822f17ca0d8c3e087c50f86) (ReplayFast.packedGroup 6 0x2436858926122bd131626282468f4304343d043a986220aba04ec09d0751242e6dc82c91e5d241605080a5004d14de12383110a6d240e39c8651278a4372476c6c9048d237e081844887e70fcc15290e091bb0fcc04e888c91af12d4343904c9197229c0c248bb885608e244fccaf087e4bd244ec38f1a55222e5598aad09fa28a2442c48f269505ce041817302fd217e0cf84d69093138c27d8a308dff13e437f4783833e1e0a40dca2913c22acc47a8aac8ff31cd488c43138ff20c4a279c4fb09e628b238fcacd09de28ca37fc50514651bde6dc82c11ded1bd603e8e951c311bae2b7802d21691b5683c90270a8e2372332c5470aa61992355c3971a4d1a861c5838d1a5d192e0e491388c1b060c02e87d2826b01f409a45d58b164042285c9ed05ee2b7a1a4c3951a9904d609a8f12853301f469a425380fa171c75f8135071234820abca5d069104d603e8e3c810f142c03ec25f010e183403e857d0532055c09a85d505f64c4c12945d5826a183412f808700fa055c14c87410676079499f829287f724541fd82c51c0905861688424826b1bd403ec0870c9601f206dc09b26f501f604386ab0d721aac12f8087026a18343a089630baa109403e80db0d420c240b082468bab183435586d50e820cec4b181e5002a024c9b885d510da4d9c6c746e3930e01bc514407d903601f236ac25f0c1a4be2368c30d055e156450a460d8c1a021c35c86ab8b86021a353c8d711da238438b88b08d3f2a743608ad88c1b23ec043416182c22b8a2ffc0e502fd17de0e189648bab097c04381350fa6036a2e8c88921f5159639c873116e10f1e2a483c688e3113414643e7812a0fa214dc16b08810a36604896f0e3e4e04604896f07121c7a130c5d10bed072e01f81ca82af15f448240db851a09840ac86e2810f097c0ab80371196055c238818302ae0a6c23884b301d607c4072825f0f02036c1f38899010d12ce07280e9006e222c050894088e3097c0ab8463806e1f4c07493870889112e081844a84cf1b4470f426184ce3b2c1308e5e84cf099c4c2407d806e4bc403e4087810e3fe4259444185a202ca1bfc4a5025d0c5e42f896e847f062436a4157810e055c14c423b8e8221220abc25f044a083411f808704be0a6c11d831f0656028405281b90bf209540a5826316f238b40ab916c847708fc14d9007041a021c12f8d4522da0dfc1f58317041a08fc14d825f1a8a021c8b6837f23f6401c06d833705f208ec22083210a6e32bc25a4441810e08fc12f820d200e0a6c6a2916d0aca0dfe1bf80ef0086222214dc2970536239218bd3210e7e12ca11dc92504760b7412382d104c60c5c0ce86d2847f021c14c823f18ca0834021808704be428c88893870a8e15249af916d181a4ccc189849f04c508fe11f825f04490c4e0268380847f021c14c808704be0834189873f06420cac99091fb1a8a0ab48b6823f06fe4edc220878112ca24cc373869e8883097c106873f06420cac8fd8d45264211049db817106721b242d28463048d0c4e106808722da08fc1bf80e70626028405281b90392070c0fa849f277a151c2ab847110f612bc25a8b190d624fba189c31304be0cb2189c08722da08fc106837f04be17e473580d5063e47ec6a293b706260a342b287810e824fbc4b28b5909221ac4371806d022e25bc4e28c068acb0fac259431384be0c7c8fd93b701ce0fac1068093062607d48d085bf27de12ca2aec063046d12ce12f84b3146a2b6c56e8ad523020592259c29b1512288c5428fff15150dfe11f808704be246499982610aa24d7c69e433984c60b440d1423f810e26b4355826119ce08fa176c72106220bb2198c46924dd0a3625982671a3d0a0e37586f684c703b407381f4810f098c043825f050602143c080db032635fa141d145242a083406d860d20ce430a131c283010e449c12f828d0bfe098c12f808705061cfc37483311dd60a1a146c32b018e451490a820d01b6419c8fe4283810e449c12f828d0bfe240c131c26305220a3c06d860d03ca018483382831819098e043912704be398c131428d810e097c0639145242a08344ab82250e4e1c7439180db0c1a175417f90cd1272401c146886d037223a44c586e284c724e484a826286631cfc043825f0dd21bec42480db05220a4c12381e505be0cea129c25f04a61cfc374828785220a4c02f895e850741e4813854702c2002c11e829084a74ac42ea940082b7017c11e408784be021c0ad87810416036c12982f9223a0cec38d9159050e0fcc04d8105006e227a129c08704be056c3c080db032635fc12f815b0f02036c1058087018e01ec12982952186154450a415b810e07c412f815b0506036c0c990b7018e0a542dc84b520760c345b0415b810e097c0ad831f010a4804063825b245215448614193802a15920adc08704be024c97241519cc239341608d8a810f09fc14b825f02a21e0410580db010e45cc17c88590286056c19d8193129d021e12f81510f02082c13f829701260ce489084250bfe0dfc043833110f64bc418f832b0aa21564865818503ea0abca0b80d300c10dfe19c86f504be05443c080db0bfe024c21291210612002c02186ab200a471414a837f066e0fd219cc3090126097c0a8878101b6031c493829506721cfc4b3433984be05443c080db018e0a54802906f07d6)) (q (ReplayFast.packedGroup 6 0x40fc5d444ef89f613ba2ecc6ad0f2509464348250851717641454731843a21da36bc7310dad0ce607683388183149406042a38c360a8a3b6c20911b901962bf806484670784119434186821db2504c46d14112ece07c84a296332ecc74f428b8516502a337ca0d0cde050c2fd4941963225025e2c41b13760fea5dfc105055913be28284ee97770e3c7da488f911e38425dbc1eb0f060f8a02fd0051ec6017a5d9cd9905923862294c6110a520ab25d6c00f218d134e24d849909a51d36127874c975302ac96b819a974b060c0414b97893e12d211acb7904692e3e3219288970b0b244a14b57896a46d45ab4b2595162b7414e899c8c87449c32140cf98da033c069837c8c87190c731854716492b960de8ae496df0bfc2e144ef89de2dba5c0c1130dc12df607392049687002c86444eb956613ac5564a279472289c37f8b428f731ee45474b75944e28b451c91cd14652dce2308f0a82932ecc0a482ac8e9b1d341474a5f94be2b7a5b8cab315622ab40b28a2896cb28946498a3692e725cc5484b639b76415c3d04a3f805e00cc6824317947e443c07c80fb04c50a3618b828c9413125c2234643a24e398c32193c7051d22ae0be87ee906b4b6c97e405f887e08dc41a805f07d115962b287350e762dca066c0cd11551c7e424871e829b28240a648c7801a231a5afc1fd27212d662cc84a096af501426b4b4f802e4bfa5a2d21715b92c6628084ff14712c4e0cb84d6961b002c5af4a43855e290c32a4b03824a42f257ec5db20d5067611c842b0d9608e411b855d0856005400b819c95f30b1c57acd65270a3e2c1c78fae95e312641234865840247ca347c73924be1ce43474793890649aa1bdc3d7045d025e04b88648697003c970426784ce22b45a742d586f60df42a8879284bb0d2c12e82d495df2a3c17889e6829b0f4c0fa40d1829a03421f3c08f07cd1c5e4cb8987133a1c5c4c74947838a4582068c0d1215925164a38dd5128a37921a5cf6706963552575c47d0a352ba62a5900e95cb04840da804d004d2b8616880ac957b002c1c04aaba4a629da3decab30f7a2aaa2d4ce630b510ac608282b0946328c479e4a7d94f20bcc5334a4595620bcc54644d389a607d22d4cfbf06f630a42d482ea9483091c2d2868880e300bc03849f9805e00cc68642b5820a0ad24fbc3b313ed27764fc89eb05e627724fcc2f713f128c67bb82bf1cb5286e0319150942f081c83344858b161212209c07d0bce104c41f8624942b180c92349ab93b20bc45334959818e502a48bc105056521862f49180899311ec28d448d83ea040c264444b8a2e112c246481b90c2256448b47d3880a13e45a546bf9cce3eac15f8f4688c70fe48a0430f85b20c3c0fa40e98e761ccc5b240838fa6016404280370d7e118c851808501d603a404184630fa6111401b8cd712d6184440d923f181623fe1ff90d4903725ac308923f273a302a231c9ab08c609dc042808327de02143e9805d006e335c0418463103603a422286b112d61844192481b810a4fbc04280a905de0ca440d4083810a03a401b846311fe021423180a901d200dc25a8ff7063a020a231c463010913760cf84dc8deb1bd474e48cd80fa2332508c1bf037207d20a3c105028d1a9e2a390fe815f02b419380ae867b0cf435349218e4e348a450c3b302611a1634288a108be24824abc95713cd283e8e2841492af255c4e44a0b9bc2397415e8f3e92af277c8ee89ec929f01f4830461586a2253a269c4d30c290b066df8f3905823be2443ce55020b041444348ffa6420c9c18e871b0105175e47f8956875b175c1d649f985e22a4a4f8cdb51e0a0b0477949db94f20bdc4ec49d193b627a24e2c63b0cd926fe71c8db5057a3bca476c73f11d924ae19481ab125524f6456831d2529175e2eb893c937b2afc5608411132926ce86590169357021447dc5c30d7223ea47fc8ff1b0e0b146e144bf897e3cea4d1c2bd1ded23f647e8db893270b1479748af915e391a305d32924f2182c28c498596ae405a4bdc51d12bd25ae3a0867f12d522be6df82c91e711e863d088ae901f25ec4074983879e4a34899497992f24c82264c4c9089125f689390af1ec525ee2a88bce86c30fac1b049798e364132323c7230c8e2252293c527273525de03e8a6a92eb1dfc51a4973853a29f2130c5850dda09824b8c54721f1153621f85ad0a9925b66df8e47057a3be24b5c2fb212510b603e842c8b8f01f42e3496980a24b524b3c5032821259603e8eb68dd70e3c37546d184e21b42493c0a1124d21fe03e92ec84a31524128464390d221fa135c07d04d509a603e8268854301f415042a780fa0a9a1d4c6430751159639b8564929709bc4a5460783f6420a03bc60700ed258e39c90dc92c300d4912495d80fa21aa496c273125921a64f880aa80130d0c004440983ee21a214fc29f0811173e39b921e832b1cc40ca45278b9e149a4abcdb51c720b2478241ab80fa06aa4a0d2031282295a4a7cdb71c760af477a4529801e14a21fdc3fb248125361e18f2885cf0ba4173814a9243114c4908fa483474fc40d1489b85ce226a151c0510b320a8a041d201275e020c25a844513f246d40d149418a0214145b2493b951e2b6456b82d315391a46398864f0d211a1686d868521d6228249cd3270a2d18560818614922b35c47cb83951fb5) (ReplayFast.packedGroup 6 0x9c2568235030e170c0be807b06524c440f68685092e505c0a04235804e45d20f6c5c327c2301a0b9cba90c363ee2093c5b10d2901ee3c0812680f301ec104821900f2031c44483df249240cc1724079843201e44498173047a40142a985ab03da128a0b9c219004e082481d8181020a1db44524127824e03940938183113205ec03d807902e507b601382091126237a0c0c9b72075049e3c08225024e22640138d45030229e45378a2114ee29d453d864d2111060644c807d1fea19a42eb412785f2049c177802714f229bc5108a7714ce1cdc32886750d26216c412896314e9049e10481ed02e2110402185c300fa352c10480ef0192009c03e8181024e28a40c48321152d07b611281ed004e0bbc8f38a7914de28844818a7483db05c4131820905a20be40be802723f6110402185c3082a07b4802805f124a30e4268932483db12b403e8187238a180c78c849703da36ec2fd861483db2afc5618a2d09e61ce410a418183da28a408c818083db2afc5538ab5158628b456081fb0c02211a0d3c2ad055e003c5744181956228a455390e7155905b637786e503d9055e4b78c0b077e051e45e8f5d1d260af470b4141955a2acc2198a28824f1c945148aaf154a2ab40fd8462823f3efc17e84ac8117151c045409b81360c643d38916804f047c0b780e51422009a08fc0270152089425580270152028405281250412047c44b877d0656050208fc4ab0b8605c40ab802701520824253844d02a603540dc8263046a2de45e18ff912ee0d1c78b8f0b1a92014c0384027823e039403d8079024e050c10482d10306051c10c8027020a44720a3c2cd0412054c0a3850d1119047e25585c3034e029c09384ab02ae08240b6811f05f21444194888907e2120c890827103020fac46784cd0a65077e5288405149d069e09381430412069c0b6418185f243848ac863f07e505b642c8126827f255409f8faf0ae23eb209fc5690ad63ec2093c13f02f6049c13b813f02ae12ac23e848306520c748ea85c312762d9427d8169273a13aa0b4c7750d7e0e544c24127827e049c104829a827f05a4253813f00f201ec07280eb11324c843c0871d030205fc06a818702da0d845d94181841204fc03d818082e7448419681730a9e05062b086670f7904fe0b490e5027e05040ef8329063a0cf444041dfa24205a425590cf21ca0fd410484a702ae03bc44c93210e320fac2e185d1089609744a182c3135906060b7844082db49e430585510aae1e0a0b4c20902da09f40c08169034f049c22041a19aee34ac15f8d4e8303060c0b6827d0bc2129c0c08157041205c45b7823504c60e8c5bc8bc312ee2ab45528a8114522abc1fc81fb14290606253816d21a60bfc0ab827d089a03543088b6f12e209848fd8381051901c6038802f20fd05b60c18209094e055c0b68329063a060482f88f30f4603245b782351ff22f0c27541818652039c1f582ff178e06020b6c16d03de082407284a703d608d407380c702ae2dbc5e1860282db08240d0816d00f611020d0c1a1012206020d0c6810412129c0c081710956068406d81df0aa2156434485be83430824253833702ae44840c0861101de0fac255817105de02cc005800f002221b420a8d6d03420cb419c886f0a121b24331865b112a29040f686710c06170c129894323ce28843948a7514f2069c95941a183420c8428b84ef085a2692225d3bd1876154c353893909b6112a172c2e505d216ac8854199833213a2301ca8114522abc556860314d521be43793c0899b09744d682c515e90276266809c910f23347d04729a3ce3ee2130c9b3117e09822fdc1eb110d12ce2c7924e82af17ec05080a5024a055c10491110a9e12cc3be45fb8bf603ac07287288f7b23342eb47298bf6493c2a785490a8e428c03d807902ae11fc253848102fe49e45db8ff907f517ee394820902ae17ec0a0813f1102153c88847298412055c2fd88f3198e44442a393bd22a62df22fdc481030917463948b7082af060c0ab812508fe082405485d1043a229c25584a7221a319488890a30a8e15242a585fb018e0324073806128163fe429687bc8bf717ec48b45d182ae04940b884692222153c45780a50372042c2e848af82ae05c4367c0e71421055e0be815684b748dc857825b0d9e13523bace891fde0afc7aa4157a1461dd40c18209094e05c43d1823501de03248368469095611e423f82f916de0cdc0ab831d1ff2290c605415798ca331c3de84d700fa22bc3d083a90da21c040ab842c91ff23fc9ce477582e212ac253877505f20ca41f58263178f061c5d9c31d127645c45b2477582e208243ba47bda3ce4de43de487f9fc239fc1648e008eeb331c021911101ce151c059841523f6305c3ba46038c0621fa3decfc11bea0b2473844f1954a2abc3de8a2882af055c5a284f112e92ea67458e0f057a3d5a5a9cad50bca2b62278c4f109fa2b3253fca9f14fe0a744c74a618386443a272ca7314ea139453d4a5d877a3c4a1a3c3471c7615bc788426192e21a24130417982f2020a4d2ca7514f2269453d4a5b87f60b1415d8a0d1ca526166968d7b057e354233cc51f0a4614945a94013802619e41bb48dd807e04c237fc6ff11ba28e2277c4ef14ba29842768a5a91bb13ec56c45ef8262495c5d944178bde105a43bc6f91309219603e88648f27))) (q (q (ReplayFast.packedGroup 6 0xdf47ae861b07be3d2c43587890e9240e40f88f4c87bf0d846a9805b078f00f404043a381d602540cd9065216e1e4c21c887b05c90df61b08d5300b608647f48f4b06fa3d641db83bd1e9e3d4401b92a70ba61e0c07583d302fe42da1bec3611aa63fa47a5805b07460254048808f1e9e05fc1d8837d216d0e8e1b08d53006e37321bec0eb1ea10dee1dd938d1eb10d8619e8e59068e3d6c77e807d1f9e3d346b0878b0f4a10fc13f82a0854f1e2c3d282a6868f0d8477e807d067a39641a3837b1e9a014c1be8f5d18ca09f48218f4b1eb2418422e85011ba6070c510437d867a396403e857510ba03548868f4b20c20ee41e1844d1e9e3d640e4835725ae178c5b4855924f50dee1a38efd00fa29ac21f83df0b4e09c41494347868e3d34033837b124a10fc1ef85a7052631c413885be86f70d1c7a680670b460e04731833d1cb23d0c81d9289171e034c04982710586374c212820d08b10d1e1c4834686c3354c1a6c05b069300dc040416782ce020a1a3d10d1e95079e2b78d61071e079a129c56f071e014c1294345871a217219ec277212a3d2c02090d31eba0f0c1dc8f590c963d3a19ccb4322a10c4e03e8efc85bf160c8914261a4e23d2a0dfc1bf06f6284212bc07d196906c636381b0845f08bc1908338845f0c840d5807d004e2764117892f04ae299444c832b0e7e452437d86e900222884089826110360a0420c422f83562264495820d0e7e1ba416f822f062622ea19cc07d14ee262453a873b14d20cce1958a21063306245aa4313925a0a1a184c483191d0bfe31d866f0fdd0bf69e293a685cb0474846426780a2094a119c17b0105089e72782b284430d6c1ae85471579074e2c087d8831701e40fa40f981f2098a098c6b1230504ae2a58547169e4bda090c2af00764f0a079c34501e50306013841e81430d9458d4023855e41ba008c02701420484008803f021a083417781c326ca4d9c097863d01f603fc06380c9018204ac17d80228257009c09481311ff204aa098c9eb13921ea490d89ed044e2792095c1ff119220c429a8a2f03a60882060c4a5113e0c02050c121007e0434106802713ce028456b82fb151e04e40e1812f025618f49ab8a3301f603fc25280b7018e03240fb8a85156e19e40988ad906520c841138a75153a2b3454d86c3018104c60fb82fb151e14148f08409153a062c18e8267159902864708027024200fc10682ef0d160c0411980a1065604c446393db0cd20c7c1d98a9d064e031c53a8255150a01f41218ec284672b5439b868b004e279c086820d025618f49ab8a3301f603fc05b80c70192227c0fb8a850cf22b1c199813b255246cc461818b044e2b320bcc027010603ba094c1290e764e4a094cad50e6e2b5a090c0271da9006623692568023009c0b88179004e41bc00885c3096a12dc2408bc3172e10fc01f820d004e0c04657821d01fa4d5c44488c0802305e401f802705f61ae40088481094a2f0c090801911d200545724121841a009c1be80c90c7a06d42d940118d4a1ae417d8179007e043410682ef004e4a6c25788c7002204bc43e85ef064e0324090806100fa151c4e18d4a8243009c4ec8a7714ce29d409c840b0699008e01389e1155e2a345528aad02720fe41a640118022008c09840a1824204a41068027111208cc050892285b7454c48942d19c82264c77f42af804e020a14dd255007a39447ac40dda0160372146c015001a020604180270101098612382db0ca9096635390e884a700b482740658d5a0192126c00f002e020211ac2df047108be03189248413218455541ed84fa17da0b8c1c3062d05be240812e82d30d2478941578aa20f1a0a4c5dd04b1051e38892b2828b009c5028405140505063fd9010823f176c267906481370b6404d81f481a326b45c28af4814b1c8c18491448117301c30d814680f3126c4a4402780f2009c0a48079037217fc03c80d10116028405284c3112d03465b7808b80f2022c07281b902fd022e03c8027023e022c0a48079217a03442ab93bc811701e40138149041201e408f81710152050401381b9124e2de411787810a8e15444b8808b1ff241e49af852d23ce21fa08fc14100f2009c0a2811f029304748a7414582fa009c0a286b10cd20cac03c414580f202a40a0802722ea2f0c0e48977272a2a9a0a0c079038605140738079014202941048141112e433c2ab8312828b01e40e18141004e45d403c80a9014202944438896828305c43678078823f0fd487d40d180f2082446540c580a201c203dcf791cc901e63c0814101a201ec10480c5018e21a407783f1014605bc439810317ba0f944888209018e03bc0b78027095a4c9403c8920818b23fc01380d1018a05bc0a084ad00f2047c072820903ea061c03d832917650316013917500f6029c05185c30282034410484ad0f56051407780c501921cc47fc82e506520c74575893b0a6619a413b84f302d105063c080eb01a201ec0138209082a1eac06480a70975034617f807b01a2009c194840081a301ec13e807b04ee03440b8817d004e45d4131820916f20e8c03d82f9066e0c74521815681a301ec13b81eb04120504082807b03da08740c18209110241b401384ad082a03441bc912705ae09340a441ed83d608240a08105043a060c03d80270f46220420a84ad01a20b5c94f92f68283) (ReplayFast.packedGroup 6 0x99c70283451c2e03641df8df284cf03646f983451c2e0ee41e18dfd1c220f4404a9297099634741b98df704ce38542bc85c284cf0d1470b80d91be6099c6e14373879e1052133c02f0c364af4986826686d3160c3ec434584fa370c11785f881b3443406c8d1d252e38146328e17271a0f0470840d99b8638546328e170c3601f48518d9703ce37dc5578c651c2e0e5c06c8e0517f237f49c6834484cf15b4981901f207108c604a80ab006e1e4c174887b0375036606c90a31b2d03666d180d9071608c41338df300862db46328dfd1c2e39441a2c3bb1c2108c62cc8051005a4c643c3879104621e343ac874500d637dc1a2838f0b12079c1b98fcf11aa2d7a133c59900a200b498c87870f2208c43c487490f1a1d642b7839519fa01cc2da82670e6e0da206cc02d1c0a0e5c6d1859901b2370a1c9c2b700a90e461e792a6871701f46e1417587da4c3c1f4872102e90ba685b928500ae01640dd40798c7201e20adc1ef05d2056a1c2c1c304ee02c21bec47d0d650dee4b9898c86c3071401f900c825b11f4096435782f612da1a3c0c702f10d1668e82531bed0cf602193be8627138c2768ad8854f033c8e04261938243da124cfdd1ee20b1c6ff42358ba623120f9c1132805074e390871b085608d20e5c02702ee05ac570409f88c2234202dc05b224238aa02dc09f1d2e016c76781cb055e34ec0f981d31dc60e3c76b82610b5a019c77392ff10a107ce04f8e970492016c767809f1d2e035402981d303e63b8a0e5c1cb1d92016c76782a71a76468c24582c51dcd0a9e02d8ecf013e3a5c06a8eb900fa40547718fcf0493233c76b41cb9b560b0c764405b813e3a5c10c82af1a76092407380ed00b60e241ca8ed71dc616b4033912d171e47dc9de903b1d92098c082888103960b0c6d5405b855e34ec1248eb900fa03b4073857b013e3a5c10c802701aa2174830804b00a6113476b805b1b560ecc48289f680b7115c02d4249855e34ec2bd809f1d2e086406a8edd072609247718eb900fa0efc42e91d120c23b940258053077a11342be8ed71dc20a9c764827d0a4d0a9e01381591b5642c401f8f0d038a146435192990b3a191a124cedd1d7200d406a807d0c420a9c98c409f855e34ec0168249013e3b9c91f8ecf067a014406a807307120e5476b8ee30b421b32124cd3b04920984189802d00a20354039833d8eae1e244ae8eb884c30cf4771857f0d5e16ec2d08ed707120c4a124c2611dce34ec1a2839504923b3a1a2cd3b00a203540f9c1f320a10cf61ca8313a47e3b3a130d1f71dc5092680d82c91b5507ce03e8eb8813f0b14764405b87923b7a02ac33d1cb2016c75081f31ea201547ad8599013e354c01683970491027e04f80551eb607cc7a8826107220e2c7a588a31e99098604f833d1cb2098401881671ba5098602d8ea100aa3d6c2cc833d1cb207cc1248f50813f0abc02a8f5b03e63d446a98397013d092677e80d980fa0e9c964409f867a396406a805b1d4201547ad8d5300a20c4c82840558492027c06a805506be3d2a02ac33d1cb2016c75081f31ea203646a983930af6014402a92b926b211341de825f23ae3d62124c03f00a9027e02a8249013e3d2a124d01500a903661308055055e027e0f98f51077a0ec47ac83571e9d015602a844d013e3d3c06c911f1e9503666e981f31ea2178c22e8f59077e131c9438f5c813f07cc7a8809f07623d2a04fd41d00ab3bf402a81f31ea2016c750833d1cb244347a5857b12d207c46a94055867a39646e9803103e63d4402d8ea11e9a166c02a8efd00fa0d147a582490aea3d749388d5301b20e3403987550e8a1e441b893371e9e027c7634249867a39640f98f511e9a3bf403e805b1d420d147a58055049249c46a94345870a4182124c07d01b20d120f9cefd067a396403e81f31eba15d4124878712ba07347a5901b1ba509261a38f4f06c20cf472c81f31eba15d402d8ea100fa1e643c887f30c3e3d345b6927f079e3d2c76380350b960924001800720ee128425c82d50a7a123c21784971ea50d8602d8ea105023b1c13f8347127a3d3a1a3c1f31eba0ee41bd8f4a83e7016c75081f304fe0a046738ec683e7016c75081f3067a39646328f4b12ba1e1c3c8861f11de3d320f9c33d1cb2016c7508c651e9625743c387911eb60b946a980eb006e07cc76381f10502187c7a642e58b3225743c487490f0e1e442bd807d072a4d4c8719358813f40ac04f91c51cd900e601c817b163d016e77e83471eb6016c3108f5126160d820a0d3d70161016e1b080d5067a396477e83471eb6016c7ae81411e960b947a88391129e0ef41d88f591e9e0d5c2e9927b0bc50b961a38f5b067a39642b78efd02823d2c03e886b0f121d2481c8f4d00b63d741b080d517f23d3c1db93fd1eb10a6e13a86428283016c6328f5c80b70d8406a833d1cb23bf41a38f5b00fa0df40a08f4d00b63d449678031076a374c7a781c31671016e1be833d1cb20d1c7ad8efd00fa05047a681e71aa600f402d8219249e468c2a483a31e9e0eec14d414186fa05041bd8f4e8283019c1b080d51dfa08645b68f5101b2354c021809503361e4c03f81410bfa468c21a82e486fb0cf472c8efd068e3d6c2b7807d1e9621ac3c48749077240e47a78f4d077e2fe47a84361867a396477e83471eb615bc03e83611aa6)) (q (ReplayFast.packedGroup 6 0x17241d0844d0776001c67b842908de33aa0f3cba3067232740f38ccd07060eec67b438386724e3464e41e78eba03ac01b81e7277d0ce63ae83b9199a02541e187e519ed0ac603e8c5882ab01f401a85250a46014c1c4822302aa0dba137c5250a46195a04ec0950eba09bc1e18cf7009a2e8c4c180eb196e0e1406c823519d6115ca0c874b0f8a0d8c8988cfe809b1d7462c83c319ee310c0208573012a0f4410280ad01aa45140768339196e0f3c158809d0aa2098c02685fd07050ce601785250a46014c1c492bd06de33fc3ea875104960ce46154205805e1d740e280d9046a33ac22b94190e961f141b98359071232da0f3c75d221a33fc5b68cb704be09dc6018c590c36079c94b8ba2810f009c0418205010d0ed60078fde84d3009c05583d700ba09a20b1c06f03fa2084411876b0ec2058c0ec828a810f17e404380ee80c7018c4af43ab804e00fc450438da606014c699415182a20e3406c8397857a01521c6c2bf10f1025e04b91ea86e30a2431a435b856e0b0c6e742b3858a0362145c1fd22f1051e1218da4803b211c2d8840b028d0036006801c850b15bc5ac42698406240200ec01d0e9909961fd926d0331095612682b2830312940c04229a22a1b720f7c3d107f107ae1e782d481f300f407c41578c7215020a4c17d003104ae0958228821703f424440e587de4512062cd951b0e186c6c940c380862b82059cf2b0b2e3c5a043c25f044a018612f80c70186021c14589590292055c043807d01ce01847208e491c8e1864063824100fa0324134879d150e0a1455c406184be021c4ac85490aa2031c0618255043601f407280e703de07940f5806111ee0d6c0218889090211a4186810a80c301f405980c701ca097c04388ad01ce01846a68d49076a351a059c5750ade3cda030c25f010e25642a8807d01ce079405980c500c201441f28e9c80c3039c03e808701660314796802d01aa01cc0308754818b031c12f80c304aa01f4073802701aa0dc418682651dee3a6c06282bd0b8a3c2c6dc81c3091604ba1b8c02d01aa186448480c704be22b403e8265076a3a62132c9590aa207941f240b38186031c12f808704aa01f40738f371e560c3477c8027077e25b415f8f11038604bc2458f3880c31d1412f808712b2154406388ad00fa032407388f9008602cc79192c700c23c6a059c25f018e22b403e80c307820ed405981c91e3d021e03e80e50192031c07381e501aa14b414c826512ca0e5c04383e5087e15442e3805306e200b437580730c321d543a292c720d63c8a1b8c08701ce07941f285510a5a01f406480c31c920ed41d58e3e810f039414c80e70a5a09944b2839700fa009c06a8401042216640438e491c460efc30c85692102172c09a88e711ca24244198043105622240158d8726ce03fc71b86331c85021e0288599004e0354016856f00e61d543ad879110724bf42db82cd0d160bcc180808684cb039414c80e70a5a01f406480c7018607940f580d514361004028890d0b8e0e341f88409005a01cc3aa874506e23ae41328f22881339241da8e3e880301f437a43f195fa0eac62f815687d3278c08c89c885b3173416c416d8c723572010c47b004203042574021882a0f5c1ea837308f6125c24f849d02da06ec010416d82da4c421f1c727082a0f549924343892e4b02196c0cd07c50c3e01389e885b30d0c04691ae85630f3c83542ad808209bc90e424b80a6166c99b423588ce02620c8cb45156503ee0c884d10fce3fea07cc05d0101031601783950bd2242203cc587046a11a42a24071855a1844521810116f100a60e48078801f0cb40628071076a0ee41f48f9901f2003c014803f1bde15d416482bd05863ebc7a48f670c7627cc72a82a5061a0b64769826304ca092a07cc07107720ed41f48f99065a03142ba80fb1f5e0fc407c8def00620af41618f491ece0fb431d8ed3049603b40738917061e0ac2125c1c925ae27cc181824a81f3071407c848887e301f478840fb80e20ee41f480c501f60b246f740fb80e20ee41da83e91f3203ec19643ed8126072413880b287d34e34196c0c500e20ee41dd8fa722ea406c23f8e0d05923fba0b3c0eb02cd031603883b9077603147d390a31d11031603883b9271a4484734407187d23f1406083e91f8a01c420f40798dfa1322038c3f11f260fa47e283c31f9a04b46fd80ed01ce01e40e4807080f3113423084571fa63f2431c8079091901c61f48fc501d635bc07683f11f260f0c7e6812d00e20e2420a8fb307aa0fb40628fcd080224dc13b832c8803010420091a104ee1102200c2831f990fe628d930905050fb623d84c90dde1b949848246818b0fa47e283f11f260f0c7e6812d1bf60fb473c40719e4201f403890611cf101c66fd85731f8a3c8403e8071022609dc510407181d635bc06a80c500e23a940298fb311e2233a096c03f01f707141fa812d01f303ec07c92d687eb07141f9c03f03950fc61f8901b1bf50fc61f890a31cf10fc691f83ed85923f4a1f4ca3d22ea28f41e084791f990f961a3910a87bf15b481c41cf89ea073a1e4c0eb12690ece1a788f8876306f446043a793b2009c4c443a38cbe4faa0e7c1ff039d0e2e43a838b0d421aaa1c5c89d1cdd0d1648791ee84cf1f443984103964a3b441698a7e813349ec263855901321124623810281b3) (ReplayFast.packedGroup 6 0x32445c686d900720eec642809513061e4c64081a501c6141c5dc88130e8a0e0c1648c0f262a2f8a071c5210a3e06940da81bd0a0e111440987cb0fe60724a1d80e3191900e603f8b8d003e324400d804b08be11445dc8039191901fe00d801f009601fc22d8455013a2e6c6708039a55600e4046c05900ae0ec203fc01b003e002403f8cf3173602345e6822f877233040b3c1c306a90236004801f19e6079c02580330772330404a8983195a023467782c922622fda03fc00902ce0f0c5d080090786006c03f8cfb174a31fc161913117fd01fe01b804b00660f0c004808d1966017403f8183058e31fa0f5c3c317a9059e0f3800907862f540b38ba08037007c0f58235004e007c004801b193232445dc803f045e0c5c1748c8c862f012c36c81e70a42147ca1d87f7102a141c0d2831685d3009c00c422f803e08d400d81e71772039c076844d0755006e013804b045e006c22d8455013a338401f8018803700bc0f3804b07720f0c6608373195a0e241589045003508be0048bd50012079c62b807d009633cc22d803f01ce03b401385210a4608bc6748b1f08da06d4054818b161210ec583422f809600bc4da8389045d08d602582c7046a007c00482e9193231ac622836123ee32521b0c51f0c362b52174c1e70096027c11783b9078633041b98cac845f079c0048cf319660edc117409f87120ac4822809e846b007c0f5c1e7001207ac075821797360f0c5d041eb83ce03ac5c641c9812a024c10b401f839207ac0f3812d177208d400f42ad8592012a11ac04b03df01048c8401f83d6079c0968bb90096148400f8467191a17ac3fb87dd07da30c425e8c85227209dc8c8401f83ce03040f385130a361b240f581ef046a005400f84dd083e148c28f80ed1006028c622849b00fa2c4211ac3e10a3507be0f781e683d7079c09681e703d608d4156809506e6132c1748b7b07122ef2174c1e707a2012c290846107e20ba41c38389173e2e642bc85eb05921fd45bf87cd0b060e0c2de8b8285d3079c1b9804b05922f9c0208424855b08d40f5804b055a0ee45ca8bc107120e546508cc50b420b249c58bea855b08d40f381eb082a0024025852117aa33245d08389072a32cc67d83d707aa16849de81bb05d2009c1fc846719d217ac3fb87dd059212f45ff82ad18810ba6004804b0a4240fc92e8ce90bd61fdc3ee82c9097a2ffc4a58c40846b4a5c0f341eb83ce002402585230a3e07ac07582e904622cfc2538b3708c210b20f5c1e70012012c291851f06c226d411a841906e62cfc0f58497077233a211ac04b06c226d40f38449086a08d45e4443588c2027c1f884350f8111260258361136a00242168461013e1fa43e08467086b1d141588b98885b2f541dc8bc0883300240258bbd195232cc23083f108130ee46504361805e00cc5bd423181d608c41e9841483cf012c20c81e7085a1d7c204882f08c20d8442b4433889a45d2216c455271a20ba0f3c419009610b4417804308661d7ca1d87f70fba45d4243885707da07243c284bd0ec6331c13b81e688671064216882f06bb010c237835c885b106402580090eca10b43bc83b905921d8c42b82bf012a251c3cd802726cd10b620c8009085a1d92217c3b90ec60abc3c9442d80820ee43b18425812a09dc823441980121d944058409078620ba204c04b2036215c888858f03cd0fc6290851f098e119c5ae43ef80fa31121c1c5250a4644121a9c497079e19e2117c3731991085e61884bd1909081664a838f171907ae291851f136a4b2c59f41e785921de2090c57d0fd5043e24b81ea811b0e1c00d806da08a49f2004c27d0a3e01b4420800920c60504632851f072203ac78c8aac80db01f453a4009828217e463280270012311403e832b00da2c744e58bb88013050409080e701da012c2fc851f0012312403e806d03ce2c2a036c5210a46147c5888cab162900260a0812100960d142fc8009045e113461784bd0fbe1d2ca1d83b7189a119c627400981ce03b407585f9004e079c1958b1d0a4a148428f8b3712a6295c5098b0b06a601f45c38c2f176201b404685cd021e00220f3c8bf0bf20eac2308455013a2ec45e486f30356134c4a4412198ca1d8c41783b7288a202a04ec45b08c22f32026c38724f9012e0258d03068a310ca12875d0096340c62c807d18ca32740268ba30af605544358cb70f0e0e443e584bd1999013694b875c8097012c0f38c03009a04845d1404d8eba012c04e8ccd16da32740f38c03042e49fc026409d83ce300c1dc83828097079c6018cb70096027467f8387071e32742598ba2813b32dc02581e71806160c8888c9d0712450c5d1404b813a2e8c0259271040a3272025c09d1746079c601804b0e8a20cc1f7404b80761494291836f00960202102c09d1746079c601875d0a4a148c075838501b208143e0874506de012c4084205806615cc3ae835907720f0c2268457199a33dc04c8cea813b079c601821700820fc42b983b9199a0f0c04e8cf7040a44e21f8c5250a46014c1b787451066327488683ef99fe165c81a8c588707428c64e41e783ce3162158c5250a46014c1c4836e83cf1d741588c9d077233340f3857502aa0dcc65b433980fa088a158c1e7005a15d419c87870562088a19cc75d221a33fc29285210a461d143e587f3260632dc5b68ccd22ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c3a287cb07060dbc1b68259000614ec22e83a1013d01fe29193151296308c61e879518a500e607b8039001211ac31c866b0d621ab463d807f173e1f54017875b254202f40a98bd1007e495a07bc039001211ac31c856d0b2e01343a288330cd61a2c2db409f813e331201cc00908d6008401c80090afe161467d800f0786027e04c8cee807300242c685850a9211ac31c8021009a1d143e0809f17fe258407b8cc9012a4194835803909a20f4c22e818b17aa03b40de916081ef00241db802919e5027e00483b9078600e40148cc0807301343a288330f821f543ad8597001216342c2854908d6008438981d103b61c241e8809920ca41ac5fb84cf09a20f4c01a8961073a00e410b8cfd03664a8201cc17f096d00860258001001220bc3af80210a9216143b283b90ec60f0c93d880a804300043af804b105e027c4148021070e03dc4064021813e20a401c8745106600043af804b105e03dc406859721561a2c004846b24ea008437d87648043002423586390772008207bc00908d61ab493a86fb0eca0cac217409f801200043af846b009620bc04f880d0d5a49d437d87650786202c37286ef0a55027e025882f05621d144198389001200043af846b0c72165c95a4039809620bc0048383009a08ba010c7630786025440584c700724a8a000c04b0002008404f8bb880430084000882f0a4a50643fa87cd0706303c0ba80f7192a03ac9818b8c81ef0e0c607852502ea325407b9303171a060c98a814d829a31aa0bacc83001105361618be281ef149464a930301062e32010c0010012113404f802108a6038e0148c90813f0004417842106ca04b404f806d0fea1f341c18c0f01c608d45c640e380121494291805324ca0dd464a85930d99027e00485210a46147c62e8ffd17a64bd491b8b6680ef4bf45d54021801249dc5dc40018002113c22b844d0842008403687f50f9a079a010c3650e2a07440ee8709004200bc1c482b100a61f543a2875b0f1e20cc071809f176a2f3410e807700822e9c6b083df053e01ca03bc85707120d9407b814d02ea01dc20a41758a42147c5a0414d85621d142cb88330712002426486f917aa40d45d8407780ee07040ba814d012a17f204fc0090a4a1484291803f021604b4631821d1ffa03f45e9809f25ea48dc0668b50821700243cd810b1015038e071803f055a04b40e2853f0f350ab60048cef18c615fc46c40e38012148428f885717a22ed45e680650afe1ab410e84150dca1bbc1f180f7168201dc26240218042002407180291799038e01b817b01c61fbc3cd40e382f603ac5d682ac804320a45bd812d1735000600087c10e8a1fcca0c81e68003002429285210a460084a0c8429084e001c000800501e2150c29c853d0c5a0d641ba838707121f3c3ee83a101c62dec2ec8b9e81c70ab442b8bd1178206d411880e2855b0c2400440218fea1f3401081e7809a0e0c00481e704b21ab46418bab09060d5a12ccbd1101a308c11ac0eb2585079e1588b7b03ce2e7c1c3807e83cf0024241857f0d5a421484e918316fe2e2c15b8b8880431fd43e683830562002401081e7173e320c5c141e780421fd43e683830012079c117c7b3190620320f3c0210fea1f341c180eb03ce308c98a914d17f60b0c63d41e787060d340da8c2707720f0c60a823103cd06d60da800883df00240f5c6ad0b85079e00483831906307a0dac6ad0df609620b3c38719f5043e2c286ed0be503de291851f167e148c28f835116b5027e17f853e813b114ca0c407fa4fa007c5cf406d8c6603dc3f0404ba47e002201cc4990dde0eb2010c38700da0d8a00dc0210013006c219801b221a012c9c69175214611a403f80390b3e012c004809d0fe10026004847300950276025862f0036079c290852305920eec5fd8beb18a22db45f3403980fe006c0f3917508d24e3401c910d0012012c290852317aa2f445e48bcd0c5e0eec6288bc116da2ef203fc01b03ce45d4234938d0072002402585210a3e01fc5bd8bd517922f34075943b0db20eec3fb809d178101fe00d81e7214601fc07582ad003645d423490a3271a002402585210a3e2fcc5ff8bf728761b641dd87f717d6027640a8b39034a141a03fc04b05922dfa01cd01b0035007e29285232835006e025801f003600e4226809d1922117c5dc838517c60b1403f8c6a813b00e4226801b003e012c22d809d070a2fdc1628c7900ff05f499a40398036002403f8039013e0f0c0b382e8813f007c03f801b007200241178cf28073007c03f8039009606d40f7809f0fe607aca1d81e7001208d41e18ce9021e0ba61db8cc8846b079c0048cf319c20ee40878cc083df007c03f8039005e012c2bb801b03ce00243e08359071207ac0f78cf307724b4c66041ef80fe006c0f3800907860edc9698cc883d7002465681c9878632ca0dac00901c707ac5e6407f8036007c004804b0a42147c64c8c910db20eec642809500fe204c071407f8096002464c801f19220eec64280950db2006c290851f00fe038e28381a506aa02b40f78bb880ff002464c801f19220eec642801b103221340b3804b0fe650ec646874503ce002464c801f19220eec6428039177201fc0878c8080ff1494291805326060dd464a85930a7a422c164868b23262f8a01cc01b0156007c0f380090096148428f807f1932) (ReplayFast.packedGroup 6 0x60421580b50e0d02f601384b5096e2ddc2d2913326660cd42d4409f8cba198c25b409d864249b2048c32b01220c8c05840918c760cac633408f84fe0a5c441408da1be4e8203bcefb1c920af46e0406d896a1a1c024400180021b5a032c00101ad013600091aa8097000441640498de224fa01cceff1b7202cc6a48f1724c62f5c05e402180423cb452e8f328043008478583c11e1d00861df894c803f1cc4173401b8f420b5c2eb401781923fe2004ca9105e62b6a003c98103fe04e417a8007104200244d8832b1442044c0af87670f5a0c84685937c8013181c510831f05a62682003c73903fe1b7a002c46b2581000e0dc81be800307bc0008009000e000c91f8c80800700e4000800717ce32c43a78021072a001400b8bbd007e04b40be8cad0292000c2278ca8802f00140008007196200840048065195211ac00b8cad25ba1bec0e440178002001c004846b0c720014358874f254a02642048cb2800b00e4000800717ce1d3c6378005195a04b400b40058002001c637803917ce001400bc2c317790016004800508d603fc8a740058002001c6588021072a00e45f38ca9000a01942278bbd0006418401f802704be4efa003c0210072005c0038779101a1e5c025882f072a006c00f875f00ca113c42b800320c2009c0b5817704be058200fc00902da01da00dc007101a0084025882f00721de400b879700920024405847b00361d7c24b816d088e066200dc06510ae0adc0854007809a007c00b80090a4a006c036800719de31ec67282c3089e2f4424183b7198a0f3c55a400780da006c026801f002e00842928395011e001466083b919e60d1462788cf05ca307a002c395005e14942908523011a113c42287c10f921f0c3e587f30eb61d242148427000e00142a1853d00ea0e8485582f718e5023e1e78aa4811b0edc65f406d8036013400f80210072002429285210a462fec5f98bf7072a01942278ba7007e120c597893116662cd41bc83cf10bd013600f80210072148c026806d17f5013600f80170042148c0268c7b00db125c1ca8aa8809b0024026805d88d60d0a026c0ff02120b0c15b8bb4803f012c01c8be3002e31ac1618bb9003e03f415b8c5c803f002402593311771005e01080390012007c358804b105e32545f1801b213a32445dc8017191a02743fe878f0099005e00d80090c7211ac24b834306a6110c00b8107226a19941c0401f804200e4004801f0ef2203402e885700ca1d7c2358497088e0af43cd405d8042007c406839500721de4004817d02da000c08d875f089e202a00fc01b003e33bc1e183b719f60e44662401f8012427400d86b1004201740368065179a113c00f406d80420e5401c8bc917e6338422e894f18990176004846b092e12b2010c02100ba0234000860d271e1d3a02ec00100ba2e2c3cb803718dd017601c805d00da2dfa046c82900022e4400d8b9b042e0edc1c88b9480db002416182b716f64d045c4405d800201b43a7805d069101de161885680db0004004803700da2ef424192ad02f60234586406d8072000401b82c317cd008601c8001001201b492a882f19022f8c075805d00424ab40c18bb9058631aa036c009247e2e3201bc0eb00fe00da032c4572842211201bc0eb0156008401b887b239209a420a404d87de3582010c05d216d007e00485210a4621143e087910fe610a403680f1176a395416682d700ed000e2b6802f06b21f043f985210a46253c626842901e24d92000c0090042000c000846b00ca06d400f83890122085c004803701d601fc04780ac803f01340258c8500ca06d400f8c98812300a400440658006008402580e30122027c1e480f7188a30c41378065181d03de004800108d6000c048809f10ee01341c38cc5076e33ba04fc04b013d0246026804b0122007c6424091800601341c3800e809b0004001804d0122038e071838707122e7a071c04b04090246004846b25cd01360108009000211ac001804b01d61e4c047804d0122027e0b38c988123002423580eb0f2603ec1e892870ba64a9c267810f07a6091c0bf9308809b008404a918b00961494291804d188a0194607865704e230c2032c0eb2586453498a814d177101360108009000211ac0758793011e0e6c00183870786027a000c0030042012c0008c8d070e0e246728b99036a33a41dc8cbf04620f0c6704003809600040018c8d00ca32fc1dc8ce9068a06d461b8ce5097a1f6c02640658006000401c8bf300963234626857b02aa2e640108009046233841e192e319d100e69a28008803f00241dd80e28007012c001802100722e3400f87d50ea21f3c3ee809119321d14419800908d618e4291851f188a38a464a857f00ca03dc64283bb097a324461884150dca1bbc10d8b3f112a2bc207bc11f001211ac010804b000600e45c6801f0f9e1f741e8874510661f543a88091193231147148c950c720e7493540918096002431c8c45068a30c412584bd181e321410c92870ba6205c267810f085500e60018021009600e401b80eb00fe02b4055800908d61484291851f166e2d1c59f8415168213fc24d843d192203340dd4039806e03ac03f87b6800700242358021007200dc075807f231602b412f8003011f0cac032407f811e0244483400381ee00e401080eb00fe2fec004846b0a4a1484291886b20c2)) (q (ReplayFast.packedGroup 6 0x488482d404d80fa06ac07b80010f0227640ff81390cee01343d882cd135604f4534831f0642025e51088f514f5013639d8825100e4f8c29a849513120fac05093f6809703dc39d807d00021e044ec8741009619fc3528a6727de42944c48a2108222c12025c07d00021e044ec804d14e207fc3a080f70356091c82c88ed0d7a29a453d804b09fa288410390a514d6419c17780db0636299a025c32f00fa00043c089d903fe03dc39d91130ff22074309861d0096477433b8a21142e299a026c07d00021d0407b81ab0cfa41644768a6914f629ac20584a5239a29ba000c07d009a29a49ae807d009a29a404b8a75143a00044ed87a91505000603e8097131229d410080f7143a10444e98a670c9e000417c80e107ba2882000c07d009a29a407b809714ea26242088201143a1c2c000832114f61eec0b282ef13b6038451040018e1e1c34385807d009a29a407b8097131229d49f1882110aa207450e825700024d72026c0f7012e01f44c48a75143a1cdc02686c1066629ea026c04d065e03dc04b807d131229d49f1881d0f6a10441008a1d0e6e4be402586130c2e180434785cf14da0aec1839126809b03dc04b807d131229d49f1881d0f6a208442a84110402287497c81ab0e1619cc538862b009a0624510832b14f6193c8e680b714de095c25389db0d29013603e80f7012e287433a8a670e1619c44c48a7527c6207c425882110aa20741008737035604041958a7b0c9e1b74026825705de1a52080c81f0d8e20741008a21203a013453d82f911da27640c78a72812f025c44c807d14f629d453c802701ee040491184f9100104060138097041a226406a807d068e276c1f58a7914ea0e9c53d93a70c9e040c12b82fc812f06ac080809703a610fc116802701ee488c177820d00fa29e453a8011109e299c16b86d5020e0f9458d93f718160124353410781ee01f453a8027244629e41f593a7104221542e191e7162d025e01380f703560404911833705de083403e8a7914ea29940ff85c314d6479c20592b315da19c433a8a71048e299c657814f05da025c5c9826319c5040e40f884b0d8e208442a876b00fa428439587048203348c0139145018e16e418040f780fa29da06dc40b26e9017e06d900500be25f206dc0db06560672031c6b10f41017e02f832100c6449c06dc2390aba1b4c45d40638bbe036c18a806281830cec0f280f6814b257c052823681774c8420e40b78a1e1cd4114408183ee0bdc9ee403b8b863cda004c0830416009c05b8009010200ec0928e55063a0c7c1a54081804e271a01dc083001249340608198801302dc0418781001200ec18e8101061a449c08f403b8106082c19d871d0012064c05b87810176040404084a70076449c8e2826d0b860f1c8968151064a2912080d087021d02ee041820b024a02de041820b06761c6c1a691588013020c105833b0e36009c05d831d0012456487791570aa60952004c08301760c74105833b0e7e1e040138125020244c408189f10582002405b8a448207040c1bd41018bae05441bd82f31da102ee0418027210e4be42eb408181060c9c18e81068077020c01389bb0216020c01389bb0202082c19d871d03261cfc3c084a7023e0c9c18e81250b8602ec04084eb019e00ec1924125804e14a208fc083004e421c5e2410b8106082c19d873f0f02009c9ed80d902160c7418f90870bae01f49e48ae68217042c04141018106082c19d871b0202020c013831d22e6421c89385d7083a01f41fb83fa820f082c19d873f0f0219a4397802727b62d9406c895b02322b144de81068217082c3c0810b0f55043e2eb815100fa29f2085c20b06761cfc3c08669004e042c193908707f6175c20e81f112fa4be2085c20b06761cfc3c086690e5e009c9ed8b7501b2256c08c8ac5020f2a648ee8515157d04068779159004e093498a89f3083e0fea070c10104160cec39f8781064e0c7c0708a7514f629e453482010c9e1b044548a6f094e29c433991e70d1d038618f832704160cec39f878100fa041c551810b152a03841558ef3034e475493685d68217082c19d873f020e2b643c08adf00fa040408593db032218a2085c14304160cec38d90ef063e0c9c01381251606421c2eb824d13e5041e18f820b06761cfc3c0810715ae1a7c32784130b622ab2083c10109f2445a080c20b06761cfc3c080271336265c4ce864f0202263c8ee86c1130e0c9c4c484130b622642080c31d063e26247ff898681c32b7c1798a94816f082c19d873f0e3a1c6c09480270b6206444cd8ad7020e48ac41087ff016e129c561932523a610848f3832712ce1dfa05bc5b115ae266c094922b10461d8441088050402271c565810106ce0e3c55d80e1016e22ca083c5b115ae082c19d873f032204a48028365004e16c44cd922b103a208c3f18843079a2aec8e2883d1511040656591631525027604e8efe81f7183c06393b081ef09b414740f18e3a47dc99040dd81ba459202cc4f91599015e81f805900ad038e0f983e8800f001c4cf40d785863c0a064c02d260902f69ff8f3480af015c50840b585860aca04fd09d1e5d02761618db880db024431d82a500da098c080936280db1b9c378809d0122009c04f851d00d9027e37886fd0122009c04e86fb0dce18ec10e809f112a220c05e83a30d6212bc2d48b611f7e) (ReplayFast.packedGroup 6 0x452c1c792b2807b15e4295400380060abc001804300fe02ba001d38d0056003c02185d5221a000c80d917508d200f402087211236013426b90cf16ad01360218095015d010626a8c33167100f600180430baa003c01590a32036319401e8059138e107c124403d80860cac4fa80ad07ce2f12015c003001e428c01e80430baa319480d802b0082028c888854f27de009c02184b50bfa25e2020c899041100f600790a311fe406c01380430baa000c1fd8415007a4fbc9f889dc807b44442a4906505b5003e9c6800f0086175401e8c6521b227d4476403d801e010c2ea804121464434001803d009a0fac80d911122ea039c2a5854f08d248dc04b81e9033e01a4860805a812f48dc07380ed00860fac851826309ae02540a582b500b72b44275404d807a003c02185d50082428c013800311e61e8c0268469163e250489b8ff91431013626c84d70e46025458d86c4807b010402185d50152319400090a32036016a007cc650086175402090a3221a000c01e83eb203644449c6854920ca2df44fa8059017a009c06a807d000202a4007804d1d163eec7e78d78809b01345a9861b146a17d456e403d808601044798097000601043028ff9007a02a400082091e5900f600180410c0a010c2ea80591ff2428c28b803d1431025e106832b0652110202dc209097d01068ba8469271a406c05580430baa4434001804116724b5c058903f10be02ac20f89c7065a0ca402c84f11ae22eec7ed4041a1460cac20f89c70082286402cc31300b22b4a020cb13064e0cf2007c00f1fd900f602181cb02dd00de8c28ad909fe2afa015cde300823e0a001c0f92146000c02d8c65005600dc47f8096806f24747249383155d00ae01e91110a8e159c632804300b6406c00190a3247e2db401b80eb270e097c13888cf013218bc0508e8f1b2a34c473d8e331c4203d4015821305b1028691f90a30006016c632901b006e010c888854701d64e1c12f8271119e026481882c9005a384c6e08daf0142368204ccd811d263fcc79d8ef11d6200b4050403d98ca406c01e8003214648fc04c40a180a20a0414240999fd63a141648e0880b7026488f403d892e11a4110400381f245d402d8479214600f472288ff1cfa34b404c8e892222151c9de8043000603ac0f09387018609c406a8e2f119e0a8c70e405ba222151c9de805b16da028202dc03d11fe428c02d83bb1ced016e02191110a8e4ef401e80992146000c07583bb03c24e1c6948e791c7e030c13880d500b6233c1518e1a807b010c04c91110a8e48fc47f848108f24ef407080eb270e09c4467825f16da159c01e80f301b207343c387990f220eec7e98f251dce3b3475340f3807a010c04c91110a8e48fc47f848108f24ef407080eb270e09c4467825f16da152c16483bb1bf6344c6b08787057e1e643c882a51b36369c7668db2807b48fc47f848108f202648888547277a0384021841507ae03ac9c382710006078406190a3119e03542a5803d0592383468b8dbd1b5a0a8c6cf40eba77a098c20f403d81b20b0c01e888f054a0cd40fa40e1a146286407080eb07763f1a075d1110a8e0282070d0a3222228642a382c9077637e4050c7bf1422417c59c40998b0216841af85c10016129492d4097a47e3f8c8ba84810592380a02bc2c5072501364f685e513d1012e3c0808280830b2472f403d8082356c7f48f83271a3dfc01e83bb1ede468c92785490a9e41ac83280eb010602543c9805703360f4c0cf887b040604148e140418082428c7304041808244347c04041a71a3dfc0258f6d008235847e7878701aa1d145ce404b96da3dbc63283bb1f05010603e8f048053012c0148dd50082121406c4041809600a46ea8b6b0082012c0708ddb005237546f0835d014100a60148de3008351140254029812e00a408089f91a1a37841ca804d0f861d240708ddb1b6a38a407940298202343401483b91bb236d40818d8b06d2040468683b91bb203dc0148db50206362c02080951b3a026406a80ae81ef038407b8dda820701f40708ddb01ee4182080c0e11bb6012c1dc82311bb103de1c480f386e6375a025c0f31baa377c0708ddb01ee0edc6ec8391254e174c6eb83c5009604846f0404b809634341c48db513f215b4981838d0faa03543c78141067209ec6c540f79bbe03cc6ea83c31bc503ce0708ddb221a37848ba923f18ca036423480a081c303846ea80f70b0e03ca07bc0e11baa378c1e0938d1bbd03ce07091111ba9038607083bf1bc503861de94451bbd02863248de30142343492780eb0a9201fc9c691c91bbe0eec6ec906b07a63fec0bf80828143377406c80a11bae2db407040a1871e165c02980a10e8a03cc4138da9078a40ac070d38d1bb20eec6ef40a1871e20cc7148db48097020c013804a813301442b980292571025e1dc8dd8809b15cc01483588097107c4e38dda8053012c22680d9009a37541e180291bbd013693b80d880971924219844d1baa26e44a283b9077e376404c8dda800301f453a80010e8203dc0d5807d0096299c80390671b1e147497c898903ca081c1548311052610445108a6904820c12025c07d00021e044ec874103560b344d5804d14e219f4123804b063e1b2c04b404b80021e0403e82cd13b226ac0258a7303fe03dc39d8a6901420cac510811309ce46b2050ca7309ca))) (q (q (ReplayFast.packedGroup 6 0x4e84582881f1442212c195831f14f629a436082090db9010e0078a75041a00e43a082fb001e004400086490f420ea401389d914ce29dc535804b0e76102c5828a21063e1adc07d80708073003c177802080570fac8ad93f68043000400ec02714ea29ac4ec8a7914ee07fc00e400f8042003c049834500c2097c01383010056329c86285b88057003c12f834500c2083401380210602026c04180ef02e201f41908025841201da010c00f05f600443688038801f0834157802100c203bc03e825f004e00942e1817100564854200800f041217a41958321150e100c0a38a9e801f0a64028821112ca01f401380d51c923704760800f005a236c4f08a8100e6091408887468057170c4b28299004e05c403e80d5008617a46e0800f13c2233c01585c7026a014c08b8b30801f01f400781688087170c4b28aaf071e233c2e3403980fa018a012c021055e0a64106806101de097c17d802702e20cdc20a805f0802014414c807d01aa47dc358802b12ca04d45b18b308043097c2fc88bf004e1bec195807d04be07b46a293630f41006e00d8b1880330004002c021000a22dc021800503d63cbc78584611b7200fc0218f0b004200140f58f2f08c236e401280390952006201cc5c3000900960108043089a0014223802501fe170c77b80050d5a3cbc01c840e804b010c2268021000a42e42a5864107962b8c2bc40058086009400280451c8236e42268021092e111c4d14045808611340108005092e111c0128db90072055c04b8efe800b00940218045000a00e66dc80431e5e01a45b9400580860094022804f1a923cac78b838f0042055c2c68039091e494400240459b7239041618eff121636e4226807f00cd00960228e4100ba3bfc0128f0b008e024202ec043213a3cbc03a80471e16116c4718f28808b00840228149210a3bfc02e80c3004101768428f2f1e56013c2b580450042010c2268d491e2e158c24786b52175010e01080431b7201740368331008636e402e806d008e39040448eff01230b142ea8f2e8113010c6dc805d00da011c03ac149004101b6010846d01fe02240be88dc80bb010c6dc901500ba440c77f802108da390404a899280bb013c0218db9202a008423684770d723cbc02e8d4302fa04bc1958b3a80bb0f2c6ae4043809e352403681591dfe47dc027810d1e56010c02e804f1a923cac78b838f1c820084485846b154d010e851804280bb043402e8ef7057a390202ec021092e3cac0278109088e01742348043061501b6086806d1c82242c0368e41004211ac03a858b0afe022415e89e325ba3bdc013809080eb0084235807500db013c034804311d63caa034c331004301b404c8f2f08fe01a423d90d3004101a603680991e5e120c23f847b1c8202743588068813302647208649121639041628eff02fa19249b385c481331924036844d009e428c0218f2b014236e4027804322063caa036c06d22423904485912100da17140369121007e22ac168406d9e4e01b404c809f015e36e204fd0191e16113c79480450236071c0e5409981323bfc720809f1b7202b4356857f23060adc77b40ad804a4064785409f9c820264086809c813301b4793909d1b72114c056406d80da36e480c8095a13a0224356909d1dfe176431d86691dee0adc1158e4081133c2c0278f2b00860092036c06d0afe4d1403a406d821a013c795807f1e16010c036802480ff162c9378075821a390447e82bd1dfe04c477b404f974a013a036c6b125d201a67858e411b723ca415e8ef70c76426c1e18f2c80cf4ba49e7404f80ce49540278f2e80cf08cc6dc807f1e160094027924d1e5d013e11980991b7100960128233009d0096033834f009e352c6a48e410af600fc0e192b7039602541be802480cf352402880531d363c5c802843f00ce08641a7804f00d201d41fa806c80eb00949538345224d01b676a804e80d30d3c1d9802108fa02540e2803f0e62052c0e5903b0fda12c2027c8fd1dfd010e6a48f0b008636e40278ef700da3bfc03490851e5d01a642287c30e921f1441d839500d101b60228f0b108a1f243ad8395005e04ac74d80bd00a20b3403a91d502a60c7c9ab404f808636e46a4804f1dfe027c6dc8f0b108a461c7968631008a1f1441d87c10fe605f40a488e31e4e3ca492c88852115013e15d80e080870434075810d1e16352442287c90eb6013c77f91f111a63a6c78b912d058e3cbc31d806d008612949fc404f9e164d1442287c10fe61d141ca85af005e3cbc05c8f170166014c931882701da3c9c2f5862f011208441098e9b009e3aea044c0f5078a1fcc1b5834101120e7c1d78f1c81db415c32282cd03ae3a6a075c6f701c102e642287c90eb61f043f9879105de00bc19f82a920f603ac74d8f27042202f4028935301ea17ac45c8b310e8601d405c81fd031903ae82b907b059a4bf474d40e1a68a3cba061ca091dee3cbc15d8efe80d301143468871057601a477b8ca31e5102f641a8844815f115c9378f0a815b4ba479440a19e5e23ac09b407f974a3bfc0f5807e81330b1c77f409785723bda03fc2c71e5d01a636c8f2d04f2467201ec57d01e200f202dcb23080a2c82026c083030600049d28273052100ce01a8a3e806300cc018937e808736e416388fd05723cbc6108ef6808307fc39c85351042201491c876b0ce6) (ReplayFast.packedGroup 6 0x9c4893406d800a07c46be9383164a10fc59c905300da17947ef406d8c360b947554067863a0ca41938a9f15ba28d48ee8ad480b3019c5e18059010a00260bd800880cf009c0418bc280b32e945e14055876223a2024c0fd09024d0c0278132807b07fc88990711d1900ee0ec9108803b28c400e93a2806f054402a82c500d900ae13f829711220122012c03d065600dc01e802509f200ec02c8af300560c7c1939121000229d411385ed0bf201da015c04f14c1009601d803d00b22bcc015804f064e0c7c1138001044a17e4012402b807a01640cb803b040e267456c840704022bcc56e8067064e0c7c00085f9041229ec5518227000a3bec06f841b05562a2c069860f00562a52033c067064e00042fc82091e05019e4f68af30a160bc454a8327063e089c6c7403b807a00ec56c8add080a2b6401389ed15ba1cec9d0882310860c9c0078001041218949f78190807700f427c803b064e000201dc03b064e29d201dc25f0bf200ec031c05d0083003c9f7403b955a2b545a9868b0b6200ea01ec6ff09be00f4020871f0a022afc03183290161018e01389e70226019c21b843908622b1c09d806306424d8c54e8d8f03122bbc3b4406393ce10c4563813b00ba018c404876f0101019e56a832914ea17a401389e703ee1b2487a931d04b648dc26c8a9d030e06a43bb879f04d6090c0728a8480c710842188493158d0106519803d89be13ec42484f30d9202244e481ff007a0e8c02e8739146a10149ba88210fae215417b8a2912ea024c0209213078628bc5128399086246ea01ec5e1139207fc3648a35080a023451480db01261cf432f803d00c6003c35d406380c617840ff8a3501b6024c2528a2f027622c433887270cf6466c033807906ca000478c40939046210c51a89750c4a02461948000811b28d42028a29130e28d44e4806f083e021404684a512ea170c6b9408d8e76261c2f089c903fe036c41188430c4e288c5178cf9054e28aa044c4f309f6009c4c382010956017439c80890bc228d451480db2412208c30084a710860234515408989f628a427d8a3509be21242798027130e101c255805d0d9225d42e1841f01123f7c32483c3247e414c314408d9452261c4ba8a35083e48ec1538a2281131cfc380407f8bca3e6a027c327023a048c0b58203036e07d401380ab019a0004027405380a60baa009c73d002501d61c78e2880e700b419c4035806a0322033c5f1082d018e033919f00c62e94041817b0002175a038c49105c614da036c2bb058e3622034c2c91f01015606c805505720542033c0630106009c0c1817b083e271c13c83fa80c71bec41b4061938e0184007889880c30ffc3e9405d95ae017456d405f90ca33c40ea81af103d017602f8adf00ba28dc03080012081018656d840500ba28dc02f8adf063a2a843b98ada80bf0c845508adb00ba218c51b405d864e29e418f832b15422b7c36087350bda13e49218867104a017c4cd802700ba27ac0ff850e80bf0804203915480bb101456d405b91d200fc1334053a1c21a0c506404f883a26ec0024045883e0012021c329101d00ae14a82dd03e90086254837e80271974009401d80ae28c2003c0010e6a010c003801d0072262200ed0070039001e0218007004200ac9f740078086000439a803902a6001c4cf89af07fe000439a8043007204e416789a711ea28849d088210f5e0c7c25289a1027a26a2021c2f114ce0bdc0218a79200e2622021c735000201bc206922b0db620744118a210f6a1d8414581d503b2057415c831f245e29a201cc40d02c648aa007c00f04ee00ae112800e802f0fac00b400f801e0fac1068017802e05e2007c00f064e00ac021803905f60c7419487b88073014c027802b008a0bbc01c85b115ad00e601c8ad6808b013c02987330086003c1938027063a01145948a530bca14140fb8b80808b262c5148a9703ee14140224053801e00ac1948ad8809f00ac56a40458d821dec87640398bca1ccc32780450d32188c3858038808b193c388870d10a61a42021c02b004e279a01cc83f0db900ae0078329005600e40218045031206942b28027009e481c10a404f834a15940278a5f042901161778044809f0ffc34b40458652009c18e804513fe1ea450040458652159451d40438072003c194802b0aca009c1778043063a0c9c5268a49139a292c205808d0c9e049a021c3030072003c1948027064e010c4ea840b12ad010e0078327065228e4015800f064e28dc17793fa807300ac007832905de00e401380a9139e29549fd8a52807300ac0078329004e00e418e89fb1656389c59440398056003c194818903f600e408981a90d8e207c0218b4b169a10149d340438aaa2d248ee4039804e010c503402b801e0ca401382fb064e0c740158039140e27ec4e78043828a477201cc327063a0ca401c8b4b14aa2cac39d81130312101457b403983fe0c9c18e83290072294452386c103be222c8ef4039863a2a5c27e91a500b64772015c00f063a0c9c17d804b06520834177802b0072010c5938b2d047e298a021c8f5146900e601389d5143e27f48ee83eb22b602fa015c00f0056009c2058329063a0c9c4ab402b88161cec9d08821103e1dac363884b001e0c74193832905de4284513400f801e0834013803900960bec4ec8a7714ce010c53a802b0e76)) (q (ReplayFast.packedGroup 6 0x9a00dc741067607940f180010f020c9c893801f007e01543e8801a803f3fe40f5841507f5006e2d1801f22fe006c33f815a803f0a3c149886d0e4e007a018c033006a00c2021d127082a0122002c005008501fe002859080470014011407b800a1b8a023c00514fd004e023801280f300144e84075800a2c92039c0051d5d01c6002910e80db011c4a8406b808e0f62033c00501610196002898680c700144c74061800a265a02fc00512fd0146002899c809b001420d40498c860062023c005015500ee494803b00bd0116157808503060022021c9c700890106021841e800b083402182af000a456c7fc40058086001200bc0470091001600b8004804f0fec00e80fd00e1006602c800e802f005c000400f809a009c03e800f11324fbc00b8a7713de2c0457f8afb100201840204017841a005c00c404d80020c741938329138e13aa017c139005d01069d3881f1096208442a82f70c9e1cac30d82fc805f044c032401984ee010c002801904fa00bc9c18010805f0064021804d00d609f4886807b0086417c020940d1ad1006647d8011009a010c002827d0152009c12f800300323e1c435878d0f8e01444f08a29005e113408a812f276501460218019004a00440028271009a01ac13e80a3072a016448a83b51fbe190c0338c5f0bca10fc16a8ce3093a0a0c545404d855e010c13e8051000a01340084051808635dc13b8d2b004e0b2468a9367034101360f58d7c8087003c44c802702e2010c026800100a208246e080d71c910146112804384ee010a017c02f06b1010e007831d26421c6c3978327065201041f58027014600944ab80a70086226c4ee893b1db62d92021c00f055e23ec053831d064e009c194802500820044001804d1cd6083406a805113ba401402180e702e2146c84b8bbf08e1014600793210e36010410c83270146052c013831d05ce0834073827104c6041446781a2809b00ac44c883680873dec780861b1ef900f62d8805c805b406c00c401b807e1cc200cc02d0036399401e8018805b3d848fb802c803700b400d804305be3d82021c04d005b00b400d8019000a0a6c036403d863a0b1416182b71f3a37a45e98f44805b3e6400d80790032001403e81f1087e357c75180510022414c30d8329064e434c732802d050a0a7418e87168037001400d806d03d63e7400c820f23ee3d8418e804d14b5006e00d80430031006e00d8079000a01646b38990803700f400d404da20637a416381eb1f3900f613b80188037399400d80831abe001403f8f611f0a00f47cd857500e61e243a480751f3207ac031401b800a020400d8f9b069a013200dc5e101020014008801b20a502060a98e65000a01fc13f8f85003201f46af802d04a63e640408f9b0aea013c11187870f22187c75185a31986082c0c24081a67e09d42be87d90521013e02783f280ff3e140028e65174a357c0158f9b0aea01cc3c4874900ea3e6435c85c31f3101e600c800f00220ca40138f6127de09f403f850a80db414c0084063858a3e7202fc3fd1cbd00ee16182b71ba100e62708290806300c46c64023957e265400884110f02008c01c8321063a00ec02f89cb17fa2c3a02fc011004626543c089e300720c8418e803b0e7601f43a9855b167900ee52c8a212406445a01cca2d1532004439d83188047265455f8011065603a43c089e3064e10440fe8ac514de00040118aa70bce00e401d82c7248e1c3405b403b840210349d0803b02b900ae007841f005600f641b8091000900ae00789c680472a9c4ca806f13c5006e1578f72800f29d44ec8a7b000e29aa008cad5002227a400d80231582073c40f86c713ae00ac54f831f146900ae28191468037006c56e4011805628d40368023158200ac51a8ad509ea00444cc8201063e2a7c360922c8057008c5608011133207e43c0805d00562a7c56a84f70a62207c36381ac80571e0402e80231582194408c802b159200444cc81f9034a2b5427b853110421ffc23283210842108c1d28ace80572b5401584a900b900ae0118ac1023213dc008899903f214c40d8881e8047006c56e8ad5005613f4011805d0c0e207c425864f032a1cb454f831d041100ae0158001146a008c02e8ad500222664103803d05de0bdc17989e91522013c9e9806b138e037201ec01b15ba008c02e864f15aa00f49f989e8807b008c02e801b15ba193c008899915aa08042538ac9138e1652015c3271469008e00d8add0022266456a8023146a12ac2af89e880470c9c56a801b15ba1cd40088999040229dc4e38209004a143c011881f146a212c921831f153d008e27e805e80370ca4008832b0161004656a80230056006c51a801115ba0c3c18e8a9f234a389c548900700b900ae00d8a3500222b7427e8ad4804729dc0088add003628d4013840327da018a00dc01115ba0c3c193831f14ee2a7c360801b07d62b540ff915480370c9c53b8087002300441958a3480230c3c08981a500460ca453b8321153e006c54382430652000439f932124ce00446d2401b86420ca4000873f018e4c84008912123f64f941168925014a00ac00d4023861e2b540ff832914ee2b041958a3509ee0c8454f82cb007a06243b886c70e061ed440f917b0a5e2a1c1f5802280db0cac56e406787b60f3c00281f104fa417c1e7806706520c9c890806d00ef) (q (ReplayFast.packedGroup 5 0x26b2009c00d12310046723800d803a004c014802f043e004c008800d003e00b2009c0050036001401280110026003410f8031213a42640b94031805e0044002800d043e022a00fc01f0c3600ea016c00d005900a60f5800d00ae00c4014400d800a0004193800c80630b241cb402d843e26fc15b82c31b65007e10f835b1415001e0038083006600c447f80050002003c18e801f00de01ec028806123ba018a00fc00f0026008400d88ff0059001e00f8033064e001a019c32b0652019a018c01f13b200c419389c88063004418e89df13ce017c20891dd065227b2014c02f0051006600c8004805f0014000804f064e01c2013c0271cba01a4014402d808235ca013c0b5004d00ae12e8af91285009e6c982c71d21008e0078004804300f4008401f80fa001200ec01d0002001200ec01d002e0ca44d9401d8082001447f8327063a005c007827904e600ac00e83fb003e08cc016805b23aa129c2e18baf02d61534029401f803a4cac1fd401780260012006c00104e2003400c91270026003c2e18643009a01fc02c40158032449c009800f0b86190c0268058801b00640658001049e0054006886d224e0b84009800f0b86190c026828d00b2005c42c88d68037004c2e140198002006c00c801080370004194831d00ea004c02e864f008e1cb403940138002004c3c0801100f2006c08981f7065201d418e80730e66011c27e86e10c3a477200dc0130022000400cc32714460a7403240138002006400986b9000609b4021401980020c9c00986b10d72000c02580190036129400780cf01a1006e0098001063a000c0258781003200c400886b90d6208ec015813f05de09fc03e802301c60364062865304461e2c3d28329054227b454a8aa3005e28e200cc6b90042009a009c033003e004c32c8661011e0e72009c01300661e0400f801b00020c9c19480e3025e2704008839d0c1e4e2401c8a0f04e64eca009c033003e006c1ce801327320062009c033003e1aa4009803512be002c2ea4035803600cc00f869d0d520ddc1ce860900d601b42c589c51b1d004e00d801f006600041288013238a1e043548035006e11d419d81e321a100de00f86a90036471405d801880671c64391803309820a5201ac47f094a105406780188067006c00f8033006a11fc48f8415003100d6019804d0066024400f801b0c6e1c64130866d2712162c00c403380ee0002013c0cf0082006200fc01b0d36246c00083270f020c743a0823b06760a1c32a81e504da0a544bd88e9006d006e000801b238a0c9c3c0831d0e8203044b58ff903d602ec132805b0039006e1b4874100360a241b888ff0082) (ReplayFast.packedGroup 3 0xa000400b85c300060044007800706521a9c3348009008a4214851924b094e2164005823d003a22d2004c003002e001c19486690022003c2e1800d174a000c00b8007065219a4008800f0b860024006c4a7003e0032004c009000d004613b80170b86004401080228007008c001826d214600540024003805e00940018019002e170c00d8013126641ec00e4025974a00660178025008a005c2e190a3003200aa012c02f002e170c0108026803b007420a401984da0062006c041001a0e2a00cc6430031007e0678018803b471400c401b801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30154 : (runProg 6 (evenMask 217) (s30154,get4 s30154 0) p30154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h70 h84 h88 h90 h94 h96 h100 h102 h108 h112 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30154 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z5001,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2042 38),Z6228,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2814 63),Z7155,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4018,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1130,(R (R (R Z5212 u20 20) u84 84) u100 100),Z1130,Z1130⟩,⟨(R u108 Z2177 108),Z6535,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3056 127),Z7276,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4348,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5381 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u38 Z2366 38),Z6708,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3224,(R Z7508 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u108 Z610 108),Z4735,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1815 u100 100),Z5964,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),Z6883,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,Z7686,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z881 26),(R (R Z5057 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨Z2878,Z7186,Z2878,Z2878⟩⟩,⟨⟨(R u70 Z275 70),Z4092,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5256 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2229,Z6571,Z2229,Z2229⟩,⟨(R u108 Z3105 108),Z7331,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z492,Z4488,Z492,Z492⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5613 u100 100) u112 112),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6750 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7543 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4787,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z6023,Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z7066,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z7756,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3828,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1023,(R Z5084 u112 112),Z1023,Z1023⟩,⟨Z2128,Z6343,Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R Z7208 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),(R (R (R Z5295 u20 20) u84 84) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2315,Z6615,Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R Z7409 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4632,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5779 u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2517 49),Z6791,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7576,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4890 u112 112),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u38 Z1938 38),Z6139,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7093 u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3632,Z7795,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1077,(R Z5189 u112 112),Z1077,Z1077⟩,⟨Z2156,Z6423,Z2156,Z2156⟩,⟨Z3005,Z7237,Z3005,Z3005⟩⟩,⟨⟨Z378,(R (R (R Z4238 u20 20) u84 84) u112 112),Z378,Z378⟩,⟨Z1381,(R Z5323 u112 112),Z1381,Z1381⟩,⟨Z2349,Z6659,Z2349,Z2349⟩,⟨(R Z3201 u30 30),Z7464,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4684 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1762 u100 100),(R (R Z5847 u112 112) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2538 113),Z6845,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7645,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2024,Z6184,Z2024,Z2024⟩,⟨Z2753,Z7115,Z2753,Z2753⟩,⟨Z3670,Z7831,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),Z5029,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z2046 38),(R Z6240 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2847 127),Z7161,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,(R Z4034 u112 112),Z194,Z194⟩,⟨Z1168,(R (R Z5220 u20 20) u84 84),Z1168,Z1168⟩,⟨Z2181,Z6543,Z2181,Z2181⟩,⟨Z3068,Z7287,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1470 u30 30),Z5398,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2380,Z6733,Z2380,Z2380⟩,⟨(R u63 Z3235 63),(R Z7523 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4768 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1822,Z5979,Z1822,Z1822⟩,⟨(R u113 Z2574 113),Z7040,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3489,Z7739,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5063 u20 20) u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2105,Z6288,Z2105,Z2105⟩,⟨Z2884,Z7193,Z2884,Z2884⟩⟩,⟨⟨(R u70 Z287 70),(R Z4108 u112 112),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1235,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2278 108),Z6579,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3109 108),Z7380,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z503,(R Z4504 u120 120),Z503,Z503⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5670 u100 100),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6756,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7548 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z4793,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R Z1919 u102 102),Z6104,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),Z7070,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,Z7764,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5135 u120 120),Z1046,Z1046⟩,⟨Z2134,(R Z6371 u88 88),Z2134,Z2134⟩,⟨Z2965,(R Z7213 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4184,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1308 26),(R (R (R Z5300 u20 20) u84 84) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2328,Z6623,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7426,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4640 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5786 u100 100) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6799 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7594,Z3320,Z3320⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R (R Z4904 u20 20) u84 84),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨Z1990,Z6147,Z1990,Z1990⟩,⟨(R u49 Z2706 49),Z7098,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7805,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R (R Z1097 u6 6) u30 30),(R (R Z5196 u20 20) u84 84),(R (R Z1097 u6 6) u30 30),(R (R Z1097 u6 6) u30 30)⟩,⟨(R u108 Z2164 108),Z6448,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3014 u90 90),Z7254,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u70 Z390 70),(R (R (R Z4244 u20 20) u84 84) u120 120),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1390 u95 95),Z5346,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2353 38),Z6667,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u94 Z3212 94),Z7471,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z594,(R Z4700 u120 120),Z594,Z594⟩,⟨Z1782,(R (R Z5857 u112 112) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2542 49),Z6853,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,Z7651,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4934 u20 20) u84 84) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,Z6200,Z2029,Z2029⟩,⟨(R u38 Z2769 38),Z7130,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3690,Z7841,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5037,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2050,Z6256,Z2050,Z2050⟩,⟨(R Z2855 u120 120),Z7169,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4044,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z5244 u20 20) u84 84) u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2203,Z6555,Z2203,Z2203⟩,⟨Z3093,Z7291,Z3093,Z3093⟩⟩,⟨⟨(R u26 Z462 26),Z4440,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u94 Z1480 94),(R Z5404 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6739,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7528 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1830,Z5995,Z1830,Z1830⟩,⟨Z2593,Z7046,Z2593,Z2593⟩,⟨Z3498,Z7744,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R Z5068 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2110,Z6311,Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z7199,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z4122 u20 20) u84 84),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R Z1285 u90 90),(R (R (R Z5275 u20 20) u84 84) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6591,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u108 Z3113 108),Z7397,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4562 u100 100),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5764 u100 100) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2477 u44 44),Z6762,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7556 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z4798,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u38 Z1925 38),(R Z6115 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2664,Z7081,Z2664,Z2664⟩,⟨Z3578,Z7768,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1053,(R (R Z5154 u100 100) u120 120),Z1053,Z1053⟩,⟨Z2142,(R Z6388 u88 88),Z2142,Z2142⟩,⟨(R u26 Z2981 26),Z7218,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4194 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1363,(R (R Z5305 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2339,Z6639,Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7446,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,Z4656,Z562,Z562⟩,⟨(R u38 Z1723 38),Z5823,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2530 113),Z6814,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z7617,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4916,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2006,Z6159,Z2006,Z2006⟩,⟨(R u113 Z2731 113),Z7105,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,Z7814,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,Z3884,Z163,Z163⟩,⟨(R u94 (R u70 Z1110 70) 94),(R (R Z5202 u20 20) u84 84),(R u94 (R u70 Z1110 70) 94),(R u94 (R u70 Z1110 70) 94)⟩,⟨Z2168,Z6460,Z2168,Z2168⟩,⟨Z3018,Z7262,Z3018,Z3018⟩⟩,⟨⟨Z406,Z4264,Z406,Z406⟩,⟨(R u26 Z1397 26),Z5351,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2358,Z6692,Z2358,Z2358⟩,⟨(R u94 Z3216 94),Z7488,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4712 u112 112) u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1788,(R (R Z5870 u112 112) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2546 49),Z6865,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7669,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z753 79),Z4945,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z2033 38),Z6208,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2797,Z7135,Z2797,Z2797⟩,⟨Z3696,Z7851,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5050,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6267,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2871,(R Z7174 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1185,(R (R Z5251 u20 20) u84 84),Z1185,Z1185⟩,⟨(R u108 Z2218 108),Z6563,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),(R Z7312 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4456 u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1490,(R Z5413 u112 112),Z1490,Z1490⟩,⟨(R Z2399 u102 102),Z6745,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7536 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4781 u20 20) u84 84) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1839 u44 44),Z6007,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2598 49),(R Z7054 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7751,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R (R Z5072 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2116,Z6335,Z2116,Z2116⟩,⟨(R u113 Z2946 113),(R Z7203 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4140,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1291 26),(R (R (R Z5289 u20 20) u84 84) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,Z6600,Z2295,Z2295⟩,⟨(R u108 Z3117 108),(R Z7403 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4580 u100 100) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R (R Z5771 u100 100) u120 120),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2511 49),Z6784,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7565 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R (R Z4864 u100 100) u112 112),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u38 Z1930 38),Z6131,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2673 u20 20),(R Z7088 u88 88),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3595,Z7781,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1072,Z5177,Z1072,Z1072⟩,⟨Z2146,(R Z6399 u88 88),Z2146,Z2146⟩,⟨Z2994,Z7226,Z2994,Z2994⟩⟩,⟨⟨Z372,(R (R (R Z4214 u20 20) u84 84) u100 100),Z372,Z372⟩,⟨Z1370,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1370,Z1370⟩,⟨Z2344,Z6647,Z2344,Z2344⟩,⟨Z3194,Z7458,Z3194,Z3194⟩⟩,⟨⟨Z579,(R Z4664 u120 120),Z579,Z579⟩,⟨Z1736,(R Z5835 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2534 113),Z6826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7629,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4921 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,Z6167,Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z7110,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,Z7822,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z172,(R (R Z3982 u20 20) u84 84),Z172,Z172⟩,⟨(R u94 Z1120 94),(R (R Z5206 u20 20) u84 84),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 Z2173 108),Z6479,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3045 127),Z7269,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1426 96),(R Z5374 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u38 Z2362 38),Z6700,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3220,(R Z7498 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z605,(R Z4724 u120 120),Z605,Z605⟩,⟨Z1809,Z5918,Z1809,Z1809⟩,⟨(R u49 Z2550 49),Z6879,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z7677,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R Z4988 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,Z6220,Z2038,Z2038⟩,⟨(R (R Z2803 u102 102) u120 120),Z7145,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R (R Z5017 u100 100) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z2043 38),Z6231,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2815 63),Z7156,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4020,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1135,(R (R Z5215 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u108 Z2178 108),Z6536,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3057 127),Z7277,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5393 u112 112),Z1447,Z1447⟩,⟨Z2367,Z6711,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7510 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4738,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1817,Z5967,Z1817,Z1817⟩,⟨(R u113 Z2571 113),Z7037,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3465,Z7687,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R Z5058 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2084,Z6283,Z2084,Z2084⟩,⟨Z2880,(R Z7188 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u70 Z276 70),Z4098,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1205 u20 20),(R (R Z5257 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,⟨Z3106,Z7355,Z3106,Z3106⟩⟩,⟨⟨Z496,Z4492,Z496,Z496⟩,⟨(R u94 Z1535 94),(R (R Z5614 u100 100) u120 120),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6751,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7544 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z4789 u100 100),Z669,Z669⟩,⟨Z1911,Z6027,Z1911,Z1911⟩,⟨(R u113 Z2624 113),Z7067,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3546,Z7757,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1025,Z5086,Z1025,Z1025⟩,⟨Z2130,Z6347,Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z7209 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4172,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1302 26),(R (R Z5296 u20 20) u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2318,Z6616,Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7410 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4634 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5780 u100 100) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6796 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R Z4894 u112 112),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u38 Z1941 38),Z6140,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z7094 u88 88),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3633,Z7799,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1080,(R Z5191 u120 120),Z1080,Z1080⟩,⟨(R Z2157 u44 44),Z6435,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3008,Z7248,Z3008,Z3008⟩⟩,⟨⟨(R Z379 u6 6),(R (R (R Z4240 u20 20) u84 84) u112 112),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1382,Z5325,Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z6660,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3203 u30 30),Z7465,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z590 u44 44),Z4688,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1763 u102 102),(R Z5848 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2539 113),Z6846,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,Z7646,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4930 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2025,Z6195,Z2025,Z2025⟩,⟨(R u38 Z2761 38),Z7116,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3680,Z7832,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z5032 u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2047,Z6244,Z2047,Z2047⟩,⟨(R u127 Z2849 127),Z7162,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4036 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1171,(R (R Z5221 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2182,Z6544,Z2182,Z2182⟩,⟨Z3071,Z7288,Z3071,Z3071⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨(R Z1471 u30 30),(R Z5399 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2381,Z6735,Z2381,Z2381⟩,⟨(R u63 Z3237 63),(R Z7524 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4769 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1824,Z5983,Z1824,Z1824⟩,⟨(R u113 Z2575 113),Z7041,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,Z7740,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5065 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2107,Z6291,Z2107,Z2107⟩,⟨Z2885,Z7194,Z2885,Z2885⟩⟩,⟨⟨(R u70 Z294 70),(R Z4112 u120 120),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u26 Z1236 26),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2284 108),Z6580,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3110,Z7381,Z3110,Z3110⟩⟩,⟨⟨(R Z506 u90 90),Z4508,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5671 u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6757,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7549 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4795 u112 112),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1920 u102 102),Z6107,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),Z7074,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3569,Z7765,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨Z1048,Z5136,Z1048,Z1048⟩,⟨Z2135,(R Z6375 u88 88),Z2135,Z2135⟩,⟨Z2968,(R Z7214 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5301 u20 20) u84 84),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2329,Z6624,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7432,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4644,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5787 u100 100) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6803 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7596,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4905,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2001,Z6148,Z2001,Z2001⟩,⟨(R u49 Z2707 49),Z7100,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,Z7807,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R (R Z1100 u6 6) u30 30),(R (R (R Z5198 u20 20) u84 84) u100 100),(R (R Z1100 u6 6) u30 30),(R (R Z1100 u6 6) u30 30)⟩,⟨(R u108 Z2165 108),Z6455,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3015 u90 90),Z7255,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4248 u20 20) u84 84),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1392 u95 95),Z5347,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2354,Z6671,Z2354,Z2354⟩,⟨(R u94 Z3213 94),Z7472,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u108 Z595 108),Z4704,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1783,(R (R Z5863 u112 112) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2543 49),Z6854,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z7657,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4935 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2030,Z6203,Z2030,Z2030⟩,⟨(R u38 Z2770 38),Z7131,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3691,Z7842,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5038 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2055,Z6260,Z2055,Z2055⟩,⟨Z2863,Z7170,Z2863,Z2863⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4052,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5245 u20 20) u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2212 u44 44),Z6556,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z7292,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),Z4444,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1481 94),Z5406,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6740,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3242 63),(R Z7529 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4776 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨Z2594,Z7050,Z2594,Z2594⟩,⟨Z3501,Z7745,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R (R (R Z5069 u20 20) u84 84) u112 112),Z960,Z960⟩,⟨Z2112,Z6316,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7200,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R Z4124 u20 20) u84 84),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z5276 u20 20) u84 84) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6595,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u108 Z3114 108),(R Z7399 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4572 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5768 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6763,Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z7562 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R Z4803 u100 100),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u38 Z1926 38),(R Z6116 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2668,(R Z7082 u88 88),Z2668,Z2668⟩,⟨Z3579,Z7773,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R Z5155 u100 100),Z1063,Z1063⟩,⟨Z2143,(R Z6391 u88 88),Z2143,Z2143⟩,⟨(R u26 Z2984 26),Z7220,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4202 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z5306 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2340,Z6640,Z2340,Z2340⟩,⟨Z3175,Z7450,Z3175,Z3175⟩⟩,⟨⟨Z565,(R Z4657 u112 112),Z565,Z565⟩,⟨(R u38 Z1725 38),(R Z5824 u112 112),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2531 113),Z6817,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,Z7622,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z731 15),(R Z4917 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2007,Z6160,Z2007,Z2007⟩,⟨(R u113 Z2732 113),Z7106,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,Z7816,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1111 94),(R (R Z5203 u20 20) u84 84),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2169,Z6463,Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z7263,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4286,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1398 26),Z5356,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2359 38),Z6695,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3217,(R Z7489 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z602,(R Z4716 u112 112),Z602,Z602⟩,⟨Z1789,(R Z5872 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2547 49),Z6866,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7670,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),Z4947,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2035,Z6211,Z2035,Z2035⟩,⟨(R (R Z2800 u102 102) u120 120),Z7136,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3697,Z7852,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5053 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6268,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z2872,Z7180,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z237 65),Z4072,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,(R (R Z5253 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u108 Z2219 108),Z6564,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3099,(R Z7313 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z481,(R Z4460 u120 120),Z481,Z481⟩,⟨(R Z1499 u95 95),(R Z5414 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6746,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7537 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4782 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z6015,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z7055,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,Z7752,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5075,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2121,Z6336,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z7205 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4144,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),(R (R Z5290 u20 20) u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2300,Z6603,Z2300,Z2300⟩,⟨Z3119,(R Z7404 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z519 15),(R Z4584 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5772 u100 100),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2514 49),Z6785,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7566 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4865 u100 100) u120 120),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u38 Z1932 38),Z6132,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7089 u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3596,Z7792,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1074,(R Z5183 u112 112),Z1074,Z1074⟩,⟨Z2153,(R Z6400 u88 88),Z2153,Z2153⟩,⟨Z2997,Z7231,Z2997,Z2997⟩⟩,⟨⟨(R Z375 u6 6),(R (R (R Z4215 u20 20) u84 84) u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1371,(R (R (R Z5310 u20 20) u84 84) u120 120),Z1371,Z1371⟩,⟨Z2345,Z6648,Z2345,Z2345⟩,⟨Z3198,Z7459,Z3198,Z3198⟩⟩,⟨⟨Z586,Z4668,Z586,Z586⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5839 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z6828,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4922 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2016,Z6168,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z7111,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,Z7827,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z178,(R (R Z3984 u20 20) u84 84),Z178,Z178⟩,⟨(R u70 Z1121 70),(R (R Z5207 u20 20) u84 84),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R u108 Z2174 108),Z6483,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3049 127),Z7270,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4324,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1427 96),(R (R Z5378 u100 100) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u38 Z2363 38),Z6703,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3221 94),(R Z7499 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4728 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1812 u100 100),Z5959,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2551 49),Z6880,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7682,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z4992 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2039,Z6223,Z2039,Z2039⟩,⟨(R Z2804 u102 102),Z7149,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5018 u100 100) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2044 38),Z6232,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2826 63),Z7157,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4028,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1153,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1153,Z1153⟩,⟨Z2179,Z6539,Z2179,Z2179⟩,⟨(R u127 Z3061 127),Z7281,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4356 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1468 u30 30),(R Z5394 u120 120),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u38 Z2368 38),Z6731,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3233 63),(R Z7511 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z612,Z4749,Z612,Z612⟩,⟨Z1819,Z5968,Z1819,Z1819⟩,⟨(R u113 Z2572 113),Z7038,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7734,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5060 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2096,Z6284,Z2096,Z2096⟩,⟨Z2882,Z7189,Z2882,Z2882⟩⟩,⟨⟨(R u70 Z284 70),Z4100,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z5269 u20 20) u84 84) u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u108 Z2271 108),Z6575,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3107 108),Z7374,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z498,Z4496,Z498,Z498⟩,⟨(R u94 Z1536 94),(R Z5650 u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6754,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7545 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,Z4791,Z671,Z671⟩,⟨Z1912,Z6028,Z1912,Z1912⟩,⟨(R u113 Z2632 113),(R Z7068 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,Z7758,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1026,Z5087,Z1026,Z1026⟩,⟨Z2131,(R Z6363 u88 88),Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R Z7211 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4176 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1303 26),(R (R Z5297 u20 20) u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2319,Z6619,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z7415,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4636 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5783 u100 100) u112 112) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6797 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7590,Z3318,Z3318⟩⟩,⟨⟨(R u70 Z715 70),(R Z4895 u120 120),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1977,Z6143,Z1977,Z1977⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z7095,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3637,Z7800,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,(R (R Z5193 u20 20) u84 84),Z1083,Z1083⟩,⟨(R Z2159 u44 44),Z6440,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3012,Z7250,Z3012,Z3012⟩⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4242 u20 20) u84 84) u120 120),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1388 u95 95),Z5340,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2351,Z6663,Z2351,Z2351⟩,⟨Z3209,Z7466,Z3209,Z3209⟩⟩,⟨⟨(R Z591 u44 44),Z4692,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1765,(R Z5849 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2540 113),Z6847,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7648,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4932 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2027,Z6196,Z2027,Z2027⟩,⟨(R u38 Z2767 38),Z7117,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3682,Z7838,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5033 u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2048,Z6248,Z2048,Z2048⟩,⟨(R u127 Z2850 127),Z7167,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4038 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1174,Z1174⟩,⟨Z2187,Z6547,Z2187,Z2187⟩,⟨Z3086,Z7289,Z3086,Z3086⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨(R u94 Z1478 94),Z5401,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2384,Z6736,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z7525 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4771 u20 20) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1825,Z5991,Z1825,Z1825⟩,⟨(R u113 Z2576 113),Z7043,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3495,Z7741,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5066 u20 20) u84 84),Z917,Z917⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨Z2912,Z7195,Z2912,Z2912⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4116,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5273 u20 20) u84 84) u100 100) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6587,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3111 108),Z7394,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z507,Z4512,Z507,Z507⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5706 u120 120),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R Z2475 u44 44),Z6760,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7550 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4796 u120 120),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1922 u102 102),Z6108,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),Z7078,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,Z7766,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1051,Z5137,Z1051,Z1051⟩,⟨Z2136,(R Z6379 u88 88),Z2136,Z2136⟩,⟨Z2977,Z7215,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4190 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R (R Z5303 u20 20) u84 84) u112 112),Z1341,Z1341⟩,⟨Z2330,Z6627,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z7444,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5788 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6804 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z4909,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2002,Z6155,Z2002,Z2002⟩,⟨(R u49 Z2719 49),Z7101,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7812,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z150,Z3881,Z150,Z150⟩,⟨(R u94 Z1107 94),(R (R Z5200 u20 20) u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 Z2166 108),Z6456,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3016 u90 90),Z7256,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4250 u20 20) u84 84),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1393 u95 95),(R Z5348 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2356 38),Z6672,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3214,Z7485,Z3214,Z3214⟩⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨Z1786,(R Z5864 u112 112),Z1786,Z1786⟩,⟨(R u49 Z2544 49),Z6855,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,Z7659,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4936 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z2031 38),Z6204,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u38 Z2773 38),Z7133,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3692,Z7849,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5041,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z6263,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨Z2865,Z7171,Z2865,Z2865⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4054 u20 20) u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5246 u20 20) u84 84),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),Z6559,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),(R Z7293 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z472,Z4448,Z472,Z472⟩,⟨(R u94 Z1482 94),(R Z5408 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2397 u112 112),Z6741,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3244 63),(R Z7530 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4777 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1834,Z5999,Z1834,Z1834⟩,⟨(R u49 Z2596 49),Z7051,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,Z7748,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R (R (R Z5070 u20 20) u84 84) u120 120),Z961,Z961⟩,⟨Z2113,Z6323,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z7201,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z4128,(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1287,(R (R Z5285 u20 20) u84 84),Z1287,Z1287⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6596,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3115,(R Z7401 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4574 u100 100) u112 112),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5769 u100 100),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R Z2479 u44 44),(R Z6779 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7563 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4836,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u38 Z1927 38),Z6119,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2670 u20 20),(R Z7083 u88 88),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,Z7778,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1070,(R Z5156 u100 100),Z1070,Z1070⟩,⟨Z2144,(R Z6392 u88 88),Z2144,Z2144⟩,⟨Z2986,Z7224,Z2986,Z2986⟩⟩,⟨⟨Z353,(R (R Z4204 u20 20) u84 84),Z353,Z353⟩,⟨Z1366,(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),Z1366,Z1366⟩,⟨Z2342,Z6643,Z2342,Z2342⟩,⟨Z3177,Z7451,Z3177,Z3177⟩⟩,⟨⟨Z567,(R Z4658 u112 112),Z567,Z567⟩,⟨(R u38 Z1729 38),(R Z5833 u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2532 113),Z6819,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),(R Z4918 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2009,Z6163,Z2009,Z2009⟩,⟨(R u113 Z2733 113),Z7108,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3651,Z7817,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3886,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u70 Z1112 70),(R (R (R Z5204 u20 20) u84 84) u112 112),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2170,Z6467,Z2170,Z2170⟩,⟨(R u63 Z3025 63),Z7264,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4288,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z5359 u112 112),Z1404,Z1404⟩,⟨Z2360,Z6696,Z2360,Z2360⟩,⟨(R u94 Z3218 94),(R Z7491 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z603,(R Z4718 u112 112),Z603,Z603⟩,⟨Z1791,Z5886,Z1791,Z1791⟩,⟨(R u49 Z2548 49),Z6867,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,Z7671,Z3454,Z3454⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4948 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2036,Z6212,Z2036,Z2036⟩,⟨(R Z2801 u120 120),Z7142,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5054 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6272,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2875,Z7184,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z238 65),Z4076,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R (R (R Z5254 u20 20) u84 84) u112 112),Z1192,Z1192⟩,⟨(R u108 Z2223 108),Z6567,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3100 108),(R Z7318 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z486,Z4464,Z486,Z486⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5415 u120 120),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7539 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4783 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1873 38),Z6016,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2621 113),Z7056,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3527,Z7753,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z5080,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2122,Z6339,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z7206 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4160,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1296 26),(R (R Z5293 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2302,Z6604,Z2302,Z2302⟩,⟨Z3124,(R Z7407 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4624,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,(R Z5773 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6786,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7571,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4879 u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u38 Z1935 38),Z6135,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7091 u88 88),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3613,Z7793,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,Z5186,Z1075,Z1075⟩,⟨Z2154,Z6411,Z2154,Z2154⟩,⟨Z3002,Z7235,Z3002,Z3002⟩⟩,⟨⟨(R Z376 u6 6),(R (R (R Z4216 u20 20) u84 84) u100 100),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1375,(R (R (R Z5311 u20 20) u84 84) u120 120),Z1375,Z1375⟩,⟨Z2347,Z6651,Z2347,Z2347⟩,⟨(R Z3199 u30 30),Z7461,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z587 u44 44),Z4672,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5843 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z6839,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z7632,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4924 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2019,Z6172,Z2019,Z2019⟩,⟨(R u113 Z2744 113),Z7112,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z7829,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4000,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u94 (R u70 Z1122 70) 94),(R (R Z5209 u20 20) u84 84),(R u94 (R u70 Z1122 70) 94),(R u94 (R u70 Z1122 70) 94)⟩,⟨(R u108 Z2175 108),Z6484,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3050 127),Z7274,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4332 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,(R (R Z5379 u100 100) u120 120),Z1430,Z1430⟩,⟨Z2364,Z6704,Z2364,Z2364⟩,⟨(R u94 Z3222 94),(R Z7500 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u108 Z607 108),Z4732,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1813 u100 100),Z5960,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2568 113),Z6881,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,Z7683,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R Z4999 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,Z6224,Z2040,Z2040⟩,⟨(R (R Z2805 u102 102) u120 120),Z7151,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5020 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z2045 38),Z6236,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2846 127),Z7159,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4032,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1167,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1167,Z1167⟩,⟨Z2180,Z6540,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z7282,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4360 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1469 u30 30),Z5397,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2371,Z6732,Z2371,Z2371⟩,⟨(R u63 Z3234 63),(R Z7522 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,(R (R Z4751 u20 20) u84 84),Z618,Z618⟩,⟨Z1821,(R Z5975 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2573 113),(R Z7039 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5061 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2104,Z6287,Z2104,Z2104⟩,⟨Z2883,Z7190,Z2883,Z2883⟩⟩,⟨⟨(R u70 Z285 70),Z4104,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z5270 u20 20) u84 84) u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u108 Z2272 108),Z6576,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3108,Z7376,Z3108,Z3108⟩⟩,⟨⟨Z500,(R Z4500 u112 112),Z500,Z500⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5651 u120 120),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6755,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7546 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z684,Z4792,Z684,Z684⟩,⟨(R Z1918 u102 102),Z6103,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z7069,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3550,Z7763,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,(R Z5128 u100 100),Z1039,Z1039⟩,⟨Z2133,(R Z6368 u88 88),Z2133,Z2133⟩,⟨Z2961,(R Z7212 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R Z4180 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1304 26),(R (R (R Z5299 u20 20) u84 84) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2326,Z6620,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z7422,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4638 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5785 u100 100) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6798 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7593,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4898 u112 112) u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1978,Z6144,Z1978,Z1978⟩,⟨Z2700,Z7097,Z2700,Z2700⟩,⟨Z3639,Z7802,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1089,(R (R Z5195 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u108 Z2163 108),Z6447,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3013 u90 90),Z7253,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u70 Z383 70),(R (R (R Z4243 u20 20) u84 84) u120 120),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1389 u95 95),Z5345,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2352,Z6664,Z2352,Z2352⟩,⟨(R u94 Z3210 94),Z7467,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z593,(R Z4696 u112 112),Z593,Z593⟩,⟨Z1770,(R Z5853 u112 112),Z1770,Z1770⟩,⟨Z2541,Z6849,Z2541,Z2541⟩,⟨Z3432,Z7649,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4933 u20 20) u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2028,Z6199,Z2028,Z2028⟩,⟨Z2768,Z7128,Z2768,Z2768⟩,⟨Z3684,Z7839,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5035,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2049,Z6255,Z2049,Z2049⟩,⟨(R u127 Z2852 127),Z7168,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4040 u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z5243 u20 20) u84 84) u112 112),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨(R Z3092 u44 44),Z7290,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z460,(R Z4432 u100 100),Z460,Z460⟩,⟨(R u94 Z1479 94),Z5402,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2393,Z6738,Z2393,Z2393⟩,⟨(R u63 Z3240 63),(R Z7527 u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4772 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨(R u113 Z2577 113),Z7044,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,Z7742,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z5067 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R Z6295 u88 88),Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4120,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5274 u20 20) u84 84) u100 100) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6588,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3112,Z7395,Z3112,Z3112⟩⟩,⟨⟨(R Z508 u90 90),(R Z4560 u100 100),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5761 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u44 44),Z6761,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3264,(R Z7551 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4797,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z1923,Z6112,Z1923,Z1923⟩,⟨Z2647,Z7080,Z2647,Z2647⟩,⟨Z3575,Z7767,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1052,(R (R Z5153 u100 100) u112 112),Z1052,Z1052⟩,⟨Z2141,(R Z6387 u88 88),Z2141,Z2141⟩,⟨(R u26 Z2978 26),Z7217,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4192 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1362,(R (R (R Z5304 u20 20) u84 84) u120 120),Z1362,Z1362⟩,⟨Z2338,Z6631,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z7445,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4652,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R Z5819 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6811,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7611,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),(R Z4911 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2004,Z6156,Z2004,Z2004⟩,⟨(R u113 Z2727 113),Z7104,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7813,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨(R u70 Z1108 70),(R (R Z5201 u20 20) u84 84),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2167,Z6459,Z2167,Z2167⟩,⟨(R Z3017 u90 90),Z7258,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4252 u20 20) u84 84),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1394,Z5350,Z1394,Z1394⟩,⟨(R u38 Z2357 38),Z6691,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,Z7486,Z3215,Z3215⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4709 u112 112) u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1787,(R Z5865 u112 112),Z1787,Z1787⟩,⟨(R u49 Z2545 49),Z6860,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,Z7666,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),(R Z4942 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z2032 38),Z6207,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2788,Z7134,Z2788,Z2788⟩,⟨Z3694,Z7850,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5047 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6264,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2866,Z7172,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4056 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2217 108),Z6560,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z7299,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z475 26),Z4452,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1483 94),Z5410,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6744,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7532 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1837,Z6003,Z1837,Z1837⟩,⟨(R u49 Z2597 49),Z7052,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z7750,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3799,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z964 u84 84),(R (R Z5071 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2115,Z6327,Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R Z7202 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨(R u26 Z1290 26),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6599,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u108 Z3116 108),(R Z7402 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z512,(R (R Z4576 u100 100) u112 112),Z512,Z512⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5770 u100 100) u112 112),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2509 49),Z6783,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7564 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4863 u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z1929 38),Z6120,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2671 u20 20),(R Z7085 u88 88),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3591,Z7779,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1071,(R Z5174 u112 112),Z1071,Z1071⟩,⟨Z2145,(R Z6395 u88 88),Z2145,Z2145⟩,⟨Z2992,Z7225,Z2992,Z2992⟩⟩,⟨⟨Z359,(R (R Z4206 u20 20) u84 84),Z359,Z359⟩,⟨Z1369,(R (R (R Z5308 u20 20) u84 84) u112 112),Z1369,Z1369⟩,⟨Z2343,Z6644,Z2343,Z2343⟩,⟨Z3182,Z7453,Z3182,Z3182⟩⟩,⟨⟨Z576,(R Z4660 u112 112),Z576,Z576⟩,⟨(R u38 Z1730 38),(R Z5834 u112 112),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2533 113),Z6820,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),Z4920,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2010,Z6164,Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z7109,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,Z7820,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3976,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u94 (R u70 Z1119 70) 94),(R (R (R Z5205 u20 20) u84 84) u120 120),(R u94 (R u70 Z1119 70) 94),(R u94 (R u70 Z1119 70) 94)⟩,⟨Z2172,Z6472,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z7265,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4308,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1410 26),Z5361,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2361,Z6699,Z2361,Z2361⟩,⟨(R u94 Z3219 94),(R Z7494 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4720 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1808,Z5890,Z1808,Z1808⟩,⟨(R u49 Z2549 49),Z6868,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,Z7672,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),(R Z4949 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2037,Z6219,Z2037,Z2037⟩,⟨(R (R Z2802 u102 102) u120 120),Z7144,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z5055 u120 120),Z864,Z864⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z6279,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨Z2877,Z7185,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z239 65),(R Z4084 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1198,(R (R (R Z5255 u20 20) u84 84) u120 120),Z1198,Z1198⟩,⟨(R u108 Z2224 108),Z6568,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3101,(R Z7319 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z489,Z4468,Z489,Z489⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5417,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6749,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7542 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4786,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1886,Z6019,Z1886,Z1886⟩,⟨(R u113 Z2622 113),Z7064,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3531,Z7755,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z969,Z5081,Z969,Z969⟩,⟨Z2125,Z6340,Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R Z7207 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4164,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1297 26),(R (R (R Z5294 u20 20) u84 84) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2312,Z6607,Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z7408 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4628,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5775 u100 100) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),Z6790,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7575,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R Z4880 u120 120),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u38 Z1936 38),Z6136,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R Z7092 u88 88),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,(R Z5188 u112 112),Z1076,Z1076⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨Z3003,Z7236,Z3003,Z3003⟩⟩,⟨⟨(R Z377 u6 6),(R (R Z4232 u20 20) u84 84),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1376,(R (R Z5312 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2348,Z6652,Z2348,Z2348⟩,⟨(R Z3200 u30 30),Z7462,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4680 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5846,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6841,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z7643,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4925 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2022,Z6176,Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z7114,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,Z7830,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4012 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1129,(R (R Z5210 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 Z2176 108),Z6487,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3051 127),Z7275,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1439 96),(R Z5380 u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u38 Z2365 38),Z6707,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u94 Z3223 94),(R Z7505 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4734 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1814 u100 100),Z5963,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2569 113),Z6882,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,Z7684,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z765 15),Z5000,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2041 38),Z6227,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2806,Z7154,Z2806,Z2806⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30154 ok30154)
