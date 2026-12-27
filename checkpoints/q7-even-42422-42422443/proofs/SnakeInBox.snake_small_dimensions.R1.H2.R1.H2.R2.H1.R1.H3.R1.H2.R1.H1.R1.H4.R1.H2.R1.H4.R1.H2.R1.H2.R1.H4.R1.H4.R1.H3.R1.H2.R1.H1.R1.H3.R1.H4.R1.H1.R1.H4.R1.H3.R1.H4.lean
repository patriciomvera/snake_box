import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s37160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 1098955282677366796) (lf 57349)) (node (lf 1269903) (lf 1080966176089964602) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 927833887450136616) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 134155384815652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40134926016521) (lf 3490139) (lf 9002902902068126203924) (lf 40134926016521)) (node (lf 26940786663433) (lf 981863889643962384) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 1008908577555415098) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 891817741928415288) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 819744752043212816) (lf 8560181054193896308774) (lf 3288473613)) (node (lf 3288719401) (lf 8855401004873196158992) (lf 3288719401) (lf 3288719401)) (node (lf 16443482261) (lf 115461539487826) (lf 16443482261) (lf 16443482261)) (node (lf 13872528070710259515448) (lf 1098993770618060882) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 8117513249515194957880) (lf 1269787)) (node (lf 66524279136297) (lf 6862945485923151052828) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 7231952413996934955016) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3162419) (lf 7453376395475658784780) (lf 1204363)) (node (lf 6509830169) (lf 131954482479176) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865442498) (lf 8855446054063609479208) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 990883183862710310) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885804043) (lf 3211625) (lf 97859890708516) (lf 2885804043)) (node (lf 128105521160359) (lf 6862945479326081286160) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510206993) (lf 1117005965339246664) (lf 6510206993) (lf 6510206993)) (node (lf 16846332147) (lf 945860937725395004) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 1080953530431176720) (lf 8560280135584721895466) (lf 5570256915)) (node (lf 16308953267) (lf 85766739034136) (lf 16308953267) (lf 16308953267)) (node (lf 2040023) (lf 105012487651336) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 8117197971152999383048) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 1008898686447255592) (lf 9002902928456405270596) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 6863008536317934354460) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 860285395295158292) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 7453376393276635529224) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 9002758786880050085908) (lf 4630814725)) (node (lf 1315106069458231330) (lf 981902379597906006) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6107553867) (lf 963865983540854830) (lf 6107553867) (lf 6107553867)) (node (lf 2056427) (lf 103360468844592) (lf 2056427) (lf 2056427))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 909834881834975268) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 9150368766067990708240) (lf 15772016811) (lf 15772016811)) (node (lf 63227757748243) (lf 1135043453861691464) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549875) (lf 990899676537126980) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243006692703223812) (lf 13086818328) (lf 909834881834975280) (lf 1243006692703223812)) (node (lf 16443187349) (lf 927837185984806936) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029675210) (lf 945830694914506760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 846751500763168776) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 1008913530592428078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1044940126843371540) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 7453313349478921994260) (lf 10134560903)) (node (lf 127005875314855) (lf 1135030262339436640) (lf 127005875314855) (lf 127005875314855)) (node (lf 614413) (lf 9298276001523035996206) (lf 614413) (lf 614413)) (node (lf 7584211023) (lf 860290894866645042) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3539327) (lf 891803990382477350) (lf 5301985295)) (node (lf 25841409253391) (lf 9297996761853464100880) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728709) (lf 9298167937122211463254) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 1098987173548294214) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 783715955829489692) (lf 8117513246216660074546) (lf 14429642899)) (node (lf 101717107957927) (lf 117653516124184) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 105012756086796) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598973) (lf 7231889363602151653384) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414157133615890572) (lf 1008906383028650038) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8657543217) (lf 7895990182247599030312) (lf 8657543217) (lf 8657543217)) (node (lf 7449944167) (lf 122608700391460) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 1098955282677268492) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 6936804511016068513804) (lf 155655)) (node (lf 1564823) (lf 1135009371618508858) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1116985074618269736) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 860288695038050342) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 8560280123490093989908) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 1134986279256260624) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 8855364999165921312826) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 1004418177973239864) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 837748700024881168) (lf 8560235097389424853030) (lf 79724190736521)) (node (lf 62125695688721) (lf 8855419019271705673744) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426781003847) (lf 630578720997998600) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 1098999268176199772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644171) (lf 1135014318951071772) (lf 8117450201319434911804) (lf 3959644171)) (node (lf 8120639513) (lf 8043537106642709839900) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 1044957718492545036) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 8560117987306438590472) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3309875) (lf 8560235083095773691916) (lf 1597587)) (node (lf 10805813393) (lf 138551552344136) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9298239969427482083368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 105014769352746) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3457393) (lf 111055640854564) (lf 10403029131)) (node (lf 127555698237606) (lf 8043537100045640073232) (lf 127555698237606) (lf 127555698237606)) (node (lf 598033) (lf 1080981565829988424) (lf 598033) (lf 598033)) (node (lf 16846315731) (lf 1098983325056270396) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 1098976173398310960) (lf 12013707411)) (node (lf 133603213631667) (lf 1134992876326060056) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 860288693024784392) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 6272559592575707807752) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237069845) (lf 1116999921246863400) (lf 8117477228414757322822) (lf 51129237069845)) (node (lf 138001394393267) (lf 837755297430192156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 860290892853379092) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 7748542312855034740744) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 9002776801278559600660) (lf 10000375941)) (node (lf 1368103) (lf 1135024764781297750) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1116988373153153070) (lf 6107521035) (lf 6107521035)) (node (lf 16040943787) (lf 108864469516336) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3219847) (lf 990902974870536228) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 7600878292670588829712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 8265123242996786741326) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 1044957722250641476) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 117660831105048) (lf 1098986069003108400) (lf 10537312403)) (node (lf 1098981675520901268) (lf 1135002771930857496) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9224371956382669815962) (lf 1044909887320743944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 990866690986508296) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 8265123215508996046876) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 1099000914557960212) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 8559955859918876213260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 7231970434992514236436) (lf 13355835527)) (node (lf 127005875298439) (lf 1135039058432458864) (lf 127005875298439) (lf 127005875298439)) (node (lf 761925) (lf 1080963973643829302) (lf 761925) (lf 761925)) (node (lf 7449927727) (lf 1004411580500721714) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892722831) (lf 13086818339) (lf 1098969576328527910) (lf 13892722831)) (node (lf 11142328842871013457934) (lf 1008885487811231760) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443482323) (lf 9150666044325327929434) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 990902981514461258) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 878304192388087836) (lf 7305757431078695960632) (lf 963870385950048390)) (node (lf 100617327796375) (lf 138546787188760) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 860290892316508172) (lf 16980353243) (lf 16980353243)) (node (lf 17249050813) (lf 828737101985349640) (lf 17249050813) (lf 17249050813))) (node (node (lf 221207) (lf 1116992774085738550) (lf 221207) (lf 221207)) (node (lf 1441222253529727008) (lf 9297942731852075089960) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7449927751) (lf 111063492804644) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 7453232280287582666764) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 8117396131735627300876) (lf 1138821)) (node (lf 8191210140627507527822) (lf 117658683621448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 8855364989270316662824) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129453998121) (lf 882810541465698342) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79174032212100) (lf 3514795) (lf 828753594659684388) (lf 79174032212100)) (node (lf 31338833158153) (lf 702640711539064848) (lf 31338833158153) (lf 31338833158153)) (node (lf 647241) (lf 9150593969139103825978) (lf 647241) (lf 647241)) (node (lf 7852679251) (lf 1098983324787834936) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 927831143100301328) (lf 846770192460939306) (lf 79724123619464)) (node (lf 11216124826914795094032) (lf 9150593946049359642640) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134471) (lf 105012487553032) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 5460866824533992112136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 878301994170105896) (lf 8560199080687033729084) (lf 10537361547)) (node (lf 136901614297257) (lf 9297915703657241051164) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101304993) (lf 81370236092436) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 7748479262460251439112) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 9003056020057410568204) (lf 1409359877)) (node (lf 303139) (lf 1008919577168183374) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 8264961095818015064110) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465768) (lf 990896932791222314) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624270987) (lf 3195253) (lf 1098976173398310948) (lf 13624270987)) (node (lf 127555698237576) (lf 9297915697060171284496) (lf 127555698237576) (lf 127555698237576)) (node (lf 7584096329) (lf 1080983764853276744) (lf 7584096329) (lf 7584096329)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 107213658325016) (lf 909828284765110320) (lf 12013756563)) (node (lf 12685090995) (lf 927833887449874456) (lf 12685090995) (lf 12685090995)) (node (lf 121510733439179) (lf 882780300131205128) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 7305577260705321746440) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537050976269) (lf 878301994572759086) (lf 9003056054142271029322) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 9150422815860589019164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 891817739512496148) (lf 1925351) (lf 1925351)) (node (lf 1056865) (lf 8117513223126915891208) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1105927) (lf 3293509) (lf 891794094777827348) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1080983770423492698) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509461643) (lf 8855364992568851546158) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517099) (lf 115461539381296) (lf 16980517099) (lf 16980517099))) (node (node (lf 702640716170477700) (lf 3441021) (lf 1044956066809085988) (lf 702640716170477700)) (node (lf 1548429) (lf 9150404794865009737744) (lf 1548429) (lf 1548429)) (node (lf 14430134419) (lf 9150666037728258162766) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 909835989198389318) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220741) (lf 131952334995480) (lf 1098989367538040880) (lf 1220741)) (node (lf 1499191) (lf 1008906378532012056) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 860268902083624972) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 6789149491433807593480) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 103914386137229) (lf 100066497462326) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 9150593952646429409308) (lf 1548445) (lf 1548445)) (node (lf 6778560549) (lf 12818186276) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 828739301008506892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 8117414150532183326740) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 702640708586242064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 8265069186607118663734) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 990889780932476978) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 89619861536784) (lf 7231952430489609371686) (lf 13892706439)) (node (lf 131403384971431) (lf 7896134284241535614992) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810629) (lf 9298276029010826690656) (lf 1810629) (lf 1810629)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 927848736091652124) (lf 7453367412465659838520) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 1008926169741606936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 891817738975625228) (lf 15101304989) (lf 15101304989)) (node (lf 16980353213) (lf 909801896485978120) (lf 16980353213) (lf 16980353213))) (node (node (lf 778263) (lf 102265520717882) (lf 778263) (lf 778263)) (node (lf 565315) (lf 8264961092519480180776) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 115455096930340) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 7305676342096147333132) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 7305793435686459179020) (lf 1138823)) (node (lf 270365) (lf 123158389325896) (lf 270365) (lf 270365)) (node (lf 98531217821732469624815622) (lf 9298122875837170237480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 909832139229970470) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92368641532036) (lf 3260771) (lf 990883183660941348) (lf 92368641532036)) (node (lf 57728186064937) (lf 8855139796094808195088) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510207049) (lf 963883575726948424) (lf 6510207049) (lf 6510207049)) (node (lf 8255332435) (lf 882808887433527356) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 981891930814890000) (lf 6936804527508742930474) (lf 1204243)) (node (lf 11289920813158002606098) (lf 9298275985030361579536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430036119) (lf 747672311309844488) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 6789032397843495747592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 927848736896958504) (lf 9003056046445689634876) (lf 14698111123)) (node (lf 33539064487979) (lf 7895990175650529263644) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 860280997248581652) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7305793433487435923464) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 990873288056274964) (lf 2483134469)) (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 7896044228741662457902) (lf 4899512329) (lf 4899512329)) (node (lf 7449960491) (lf 1098971775352168490) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1044936275599491108) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 7600842263873569800208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473472877395984) (lf 1117015860944044104) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1675407238955417700) (lf 945863686705791044) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1220629) (lf 107214597963800) (lf 891816085010481200) (lf 1220629)) (node (lf 16443220147) (lf 1134999473395925016) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139035) (lf 1004411577682149384) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 747672307484622856) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 927837191689322542) (lf 9003056064037875679324) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 1008892084880998428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 945860935041040404) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 666609713080860684) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 8117369114535909539860) (lf 2617368583)) (node (lf 100617059377319) (lf 1080987066810892384) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 8855446057362144362542) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2072817) (lf 127550328922160) (lf 2072817) (lf 2072817))) (node (node (lf 3154255887) (lf 3383707) (lf 801731996492890150) (lf 3154255887)) (node (lf 26941189349391) (lf 7896044212248988041232) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605361377491) (lf 8855419057754612645974) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 990900782491205702) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 138549404860440) (lf 9002857882564526833714) (lf 5838675991)) (node (lf 65424633258023) (lf 102259413696536) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 76972189581324) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 7453232278088559411208) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117288054694580748428) (lf 963870386754863158) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 2007269) (lf 105015708942372) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 909804095509135372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852209159) (lf 3539287) (lf 8117450179329202356244) (lf 40133852209159)) (node (lf 31338833174565) (lf 837748699420622864) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435743043599) (lf 9150593966940080570422) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 860290895269298232) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854089) (lf 756694357259911184) (lf 8560136018197622521894) (lf 26939175854089)) (node (lf 1071961176664260774) (lf 9150512881256066826256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1613973) (lf 12818571300) (lf 1613973) (lf 1613973)) (node (lf 66528440393833) (lf 990907379560972370) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598996) (lf 981891931620196380) (lf 9002893914660080746552) (lf 10330428900450345598996)) (node (lf 3825655849) (lf 1117024657037197336) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 1004413776973873164) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 1098953083654111240) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 963877535123947578) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 837761894499958824) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 127556167467044) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 882782497342357516) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 6789203536828359393292) (lf 155653)) (node (lf 1564827) (lf 1080971125435793466) (lf 1564827) (lf 1564827)) (node (lf 6778593349) (lf 981877083783888936) (lf 6778593349) (lf 6778593349)) (node (lf 1908841) (lf 105014500917286) (lf 1908841) (lf 1908841))) (node (node (lf 40134926082057) (lf 3539291) (lf 8117477200926966628372) (lf 40134926082057)) (node (lf 57727649128487) (lf 1008885487810838544) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717199) (lf 1080966172667084858) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913457) (lf 1004411580903374904) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 878301992559493136) (lf 7748542329347709157414) (lf 3288473609)) (node (lf 26941189333009) (lf 9150548910053085855760) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443285653) (lf 127556167467103) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259417144) (lf 1098993765584724050) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 1116982328255512604) (lf 8560280143281303289912) (lf 1946378259)) (node (lf 66524279136281) (lf 756690504137375772) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 7305739390291907379208) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3195187) (lf 8117477196528920117260) (lf 1335435)) (node (lf 270353) (lf 136350381572168) (lf 270353) (lf 270353)) (node (lf 963883583311200390) (lf 9150593959243499175976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 1098983323579875366) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033287691) (lf 3309929) (lf 101158828245028) (lf 5033287691)) (node (lf 128104447402121) (lf 756683907067609104) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583948817) (lf 1135020364117164104) (lf 7583948817) (lf 7583948817)) (node (lf 16443662515) (lf 990896933999181884) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 846774590507466800) (lf 5570453523)) (node (lf 12550824083) (lf 1008892084880637976) (lf 12550824083) (lf 12550824083)) (node (lf 16711950551) (lf 74773166424072) (lf 16711950551) (lf 16711950551)) (node (lf 16712016057) (lf 8559919828922833928200) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 1008913530189774888) (lf 8117477227315245695044) (lf 1286173)) (node (lf 11585104750433446281258) (lf 819740898920677404) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 942187) (lf 1004400583371014164) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 8117459179931387346952) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 7305676346494193844244) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 1008923975214694486) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181295691) (lf 981880382318772270) (lf 7181295691) (lf 7181295691)) (node (lf 1925323) (lf 107764957872176) (lf 1925323) (lf 1925323))) (node (node (lf 86321394720907) (lf 3506553) (lf 1044942872669356068) (lf 86321394720907)) (node (lf 12550758539) (lf 9297942718657935556624) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 8043744299713359953998) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 1004423676336767044) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891726479364) (lf 113260637044760) (lf 945863679390810160) (lf 1243008891726479364)) (node (lf 16443220117) (lf 1008901980485435416) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 882780298319003656) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 1080959579020197934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 8855364982673246896156) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 1044916484390510612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 8117396136133673811988) (lf 11208302727)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738821) (lf 9150422830154240180278) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 107212852977692) (lf 909818389160394790) (lf 9731956875)) (node (lf 61026049810471) (lf 927820693310603280) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007251) (lf 8855446081551400173658) (lf 2007251) (lf 2007251)) (node (lf 16712130803) (lf 1098987168514957382) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 9003001997752602951730) (lf 12282159239)) (node (lf 101717107957911) (lf 123151745351704) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 76972189679628) (lf 15101305051) (lf 15101305051)) (node (lf 139105067049149) (lf 8117333079141820743688) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 1008913531129298998) (lf 270363) (lf 270363)) (node (lf 8657510449) (lf 8264925063722461151272) (lf 8657510449) (lf 8657510449)) (node (lf 7986815079) (lf 108864469516324) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 747674507178983436) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 7231952416195958210572) (lf 155659)) (node (lf 1826967) (lf 1135014320964337722) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 1134999473396187176) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1004403883113906214) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 92918464454791) (lf 3408225) (lf 9003001981259928535060) (lf 92918464454791)) (node (lf 31339370061861) (lf 6198808649475800924176) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998050958) (lf 8265123232001670463546) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 990896933730746424) (lf 17248952553) (lf 17248952553))) (node (node (lf 88520417976457) (lf 878304191582781456) (lf 9002956955159259398182) (lf 88520417976457)) (node (lf 3288670225) (lf 9150566924451595370512) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 1004379691844468744) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 1098999263142862940) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127819) (lf 783718705078321192) (lf 8560172059089269456956) (lf 6107127819)) (node (lf 66524279021593) (lf 8264898035527627112476) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 1098983321835044876) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 9002956940865608237068) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 963883580894396494) (lf 15100813469) (lf 15100813469)) (node (lf 4899528773) (lf 9298275998224501112872) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465828) (lf 860290894329774122) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476770955) (lf 3482023) (lf 120952453464100) (lf 11476770955)) (node (lf 127554691580040) (lf 8264898028930557345808) (lf 127554691580040) (lf 127554691580040)) (node (lf 925793) (lf 1117010363385823304) (lf 925793) (lf 925793)) (node (lf 16846315699) (lf 1098981670956818492) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 846777889042399280) (lf 14161191059)) (node (lf 133602945163411) (lf 783718697226534936) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 1004403881100640264) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 666607514862911496) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569883) (lf 1134999476013858856) (lf 8560199086184591867974) (lf 51131384569883)) (node (lf 102816351084699) (lf 8043618171436002656284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 882810540257738772) (lf 1990885) (lf 1990885)) (node (lf 1056889) (lf 8117477194329896861704) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 828743699055116308) (lf 13221601413)) (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607051) (lf 1135002771931070510) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 122608834625584) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3375485) (lf 1044946171204288548) (lf 9731940485)) (node (lf 12684976269) (lf 7896026197850478526480) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222074355730) (lf 8855446074954330406990) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 1098986074036666436) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220755) (lf 119859854393368) (lf 990900775847247920) (lf 1220755)) (node (lf 134152768077972) (lf 100060390408216) (lf 134152768077972) (lf 134152768077972)) (node (lf 1810525) (lf 1098983321566609416) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 1044909887320260616) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 88521223348365) (lf 1135002774548742190) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 8855419025868775440412) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 105014500835364) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 9002677717688710758412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 7305757411287486660628) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 1135039060579942512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565261) (lf 1116992771199664182) (lf 565261) (lf 565261)) (node (lf 7449731119) (lf 1004413779524010034) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 113262784528419) (lf 6936777503711955402790) (lf 11745222795)) (node (lf 11142328842871013425166) (lf 1080943082922901520) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14832787605) (lf 9298276025712291807322) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 1004423676739420234) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 89620667236380) (lf 7453331383668640809016) (lf 13745439023113)) (node (lf 135801968418983) (lf 1008919572671741976) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 882810539720867852) (lf 14832853149) (lf 14832853149)) (node (lf 141304224522429) (lf 846751500763267080) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221199) (lf 1116999922186387510) (lf 221199) (lf 221199)) (node (lf 1441222253529661472) (lf 819747495990444072) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7986798663) (lf 111057050353700) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 8560036924712169029644) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 7748479264659274694668) (lf 1204357)) (node (lf 1318945) (lf 117660831105096) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 9150512894450206359592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 882796792805621798) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 756683911430455428) (lf 3539297) (lf 846767993437601828) (lf 756683911430455428)) (node (lf 57728185999397) (lf 7600761199080276983824) (lf 57728185999397) (lf 57728185999397)) (node (lf 794703) (lf 9298167921729048674362) (lf 794703) (lf 794703)) (node (lf 7852679219) (lf 1098979471933562936) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 927848735286345744) (lf 909820588183650346) (lf 87970662170764)) (node (lf 1466419) (lf 9298167898639304491024) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 74773166325768) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 630578717038575624) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 837761900606865448) (lf 8117513251714218213436) (lf 12550643867)) (node (lf 16711622825) (lf 6862972507520915324956) (lf 16711622825) (lf 16711622825)) (node (lf 17248821409) (lf 122605478903828) (lf 17248821409) (lf 17248821409)) (node (lf 2023647) (lf 8117414143935113560072) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 81367081975828) (lf 2483101701)) (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 8855256906177794457646) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449384) (lf 990885382885965866) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476885643) (lf 3277173) (lf 846777889042399268) (lf 11476885643)) (node (lf 1400875) (lf 6715398548333900709904) (lf 1400875) (lf 1400875)) (node (lf 6510157841) (lf 1117012562409111624) (lf 6510157841) (lf 6510157841)) (node (lf 68727597867123) (lf 909834889686761540) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 95668450738200) (lf 990893079265738800) (lf 14161240211)) (node (lf 12416606357) (lf 1008898681950502936) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139091) (lf 1004410478170505224) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 7453151213295266594824) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 8560280157574954451026) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 927827290380369948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 8560280116893024223240) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 990873288056373268) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 1117012567442522202) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053962173398212802) (lf 9150512897748741242926) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974507) (lf 120959097602096) (lf 1974507) (lf 1974507))) (node (node (lf 1171471) (lf 3506557) (lf 1098999263142838308) (lf 1171471)) (node (lf 12617859212) (lf 9297978747454954586128) (lf 12617859212) (lf 12617859212)) (node (lf 16309248211) (lf 9298239990318203011150) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 1004413780866187334) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 131954482479128) (lf 1044956066809086000) (lf 1237015)) (node (lf 31339772796967) (lf 1080963973643681816) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 666609717040283660) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619388) (lf 6936723444023752441864) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572181645) (lf 107214598111286) (lf 121506572181645) (lf 121506572181645)) (node (lf 2072765) (lf 9298167905236374257692) (lf 2072765) (lf 2072765)) (node (lf 1908965) (lf 6375735332) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 846753699786424332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3408215) (lf 8560136008302017871892) (lf 1122313)) (node (lf 8486322024707295297670) (lf 756683904919994384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 9150512902146787754038) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 1044940128856637490) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 107212047581200) (lf 7305739406784581795878) (lf 13892968591)) (node (lf 131403384971407) (lf 8043708236831480463376) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007261) (lf 105012488036360) (lf 2007261) (lf 2007261)) (node (lf 16577650871) (lf 1098989372571549770) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188937) (lf 963859940924637212) (lf 7748515317645549535288) (lf 31338296188937)) (node (lf 9076653869361651826838) (lf 1080987063388209176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 891789698409218060) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 945830694041813000) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960966120767406094) (lf 107214866546746) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 581699) (lf 8855256902879259574312) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 122609640030244) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8560054939110678544396) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 7453367388276404027404) (lf 1204359)) (node (lf 6509830173) (lf 131948912115747) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 8265123222106065813544) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 945860936248999974) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3309923) (lf 1044926379994693668) (lf 1138699)) (node (lf 57727649128457) (lf 9297861653864642740240) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583948873) (lf 981897974504865864) (lf 7583948873) (lf 7583948873)) (node (lf 8255332403) (lf 1004410481660166204) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 1008895936393117712) (lf 8560172049193664806954) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 756690501989793816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 1004393985495842824) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 6936606350433440595976) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627467) (lf 963877533915988008) (lf 7453376426261984362564) (lf 12550627467)) (node (lf 33539064422427) (lf 8855220867485170778140) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7453367386077380771848) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1044916484390027284) (lf 4630618117)) (node (lf 1400995) (lf 1135020366734786638) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8855274920576303972398) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266859) (lf 105015306240048) (lf 8255266859) (lf 8255266859))) (node (node (lf 1155085) (lf 3375481) (lf 990895278289027108) (lf 1155085)) (node (lf 10994736881380117200906) (lf 7895990169053459496976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 1135030259721961544) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 945863680263340100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496403) (lf 102265520603160) (lf 909830483788398640) (lf 15944596496403)) (node (lf 16443138197) (lf 819750793317302296) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 909832137216704520) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 765686706262540296) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 927848737299611694) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 1080949679992668188) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1004418175557320724) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 666609713886167052) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 9002812830075578630164) (lf 4764852231)) (node (lf 96218610196615) (lf 1080987068958376032) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 9150593962542034059310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072805) (lf 134153237332016) (lf 2072805) (lf 2072805))) (node (node (lf 5301739535) (lf 3408255) (lf 828753594659766310) (lf 5301739535)) (node (lf 61026184060971) (lf 8264979093723850162192) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605092909203) (lf 9150566962934502342742) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 990900776048754758) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659591) (lf 138551552344088) (lf 9002893911361545863218) (lf 5838659591)) (node (lf 65424633258007) (lf 1008908577555300376) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321693) (lf 860278797688422412) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025498824769596) (lf 8117315064743311228936) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615939732) (lf 963877534855512118) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 6715398561528040243240) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 105015977410596) (lf 1876165) (lf 1876165)) (node (lf 3178773) (lf 945832893064970252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 9002893894868871446548) (lf 22541666164741)) (node (lf 22542605918217) (lf 79169669234704) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197523471) (lf 9298239977124063477814) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911023) (lf 882810542673657912) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 878294295977984016) (lf 7453367402570055188518) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 9298086833846011674640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007189) (lf 12818571312) (lf 2007189) (lf 2007189)) (node (lf 70926621122665) (lf 990907373118521426) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428896601853558792) (lf 1008895937198424092) (lf 8560181064089500958776) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 1135039055815114776) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 945860934504169484) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 8117369107938839773192) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 981891933633462330) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 8264979106917989695528) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 127550328922148) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 909804095509233676) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 7748434228663000907788) (lf 286725)) (node (lf 1826971) (lf 1116994973108994106) (lf 1826971) (lf 1826971)) (node (lf 11953940559313576148996) (lf 1008898681950765096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 860285396503117862) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 79790579942186610048679940) (lf 3342685) (lf 9002920916466635718676) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 1080943082922508304) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 1116994970222919738) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161841) (lf 909832140437930040) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288604689) (lf 837748699420712976) (lf 8560199068592405823526) (lf 3288604689)) (node (lf 3288719377) (lf 9298122862643030704144) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269451923604) (lf 134153237332063) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775554793) (lf 1044956066809110620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 1116999920441557020) (lf 7305793462074738245692) (lf 3959660571)) (node (lf 3825541145) (lf 7600815248872875294748) (lf 3825541145) (lf 3825541145)) (node (lf 1827035) (lf 1044940126306500620) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 7453313342881852227592) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3227955) (lf 8560199054298754662412) (lf 1597579)) (node (lf 6509830161) (lf 136352529055816) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 9298167911833444024360) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 1098969576328912934) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033517067) (lf 3342697) (lf 103358119936036) (lf 5033517067)) (node (lf 128105521160329) (lf 7600815242275805528080) (lf 128105521160329) (lf 128105521160329)) (node (lf 794697) (lf 981902372551442504) (lf 794697) (lf 794697)) (node (lf 16577880275) (lf 990895278490615868) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 1116982327450206224) (lf 882803388063301680) (lf 10134659219)) (node (lf 16308986035) (lf 1080949679992307736) (lf 16308986035) (lf 16308986035)) (node (lf 2040033) (lf 122604673695752) (lf 2040033) (lf 2040033)) (node (lf 9445854497302812360888) (lf 9002641686692668473352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944730714125) (lf 1080956280485314600) (lf 8560199085085080240196) (lf 15944730714125)) (node (lf 11585104750433446281242) (lf 8855256896282189807644) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 106994141370981130044981282) (lf 860288693830090772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056893) (lf 8560181037701221892104) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 8117333085738890510356) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302214667) (lf 1008901980485648430) (lf 5302214667) (lf 5302214667)) (node (lf 1925291) (lf 107758515421232) (lf 1925291) (lf 1925291))) (node (node (lf 9731940491) (lf 3539321) (lf 990900775847247908) (lf 9731940491)) (node (lf 15772115115) (lf 6863008529720864587792) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 8265105228598277226574) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007283) (lf 1044942878508122180) (lf 2007283) (lf 2007283))) (node (node (lf 1243008891927830532) (lf 113262784528408) (lf 990899676335603760) (lf 1243008891927830532)) (node (lf 103366442500244) (lf 1080959575597105176) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029675162) (lf 990866691188293640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 891787497707962376) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1080971124630487086) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548475) (lf 9150512887853136592924) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 1098983322371915796) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7748299120674179547148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3293521) (lf 8560117993903508357140) (lf 13355786375)) (node (lf 127005875364007) (lf 1117024659922944112) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730061) (lf 963870381587365942) (lf 5033730061) (lf 5033730061)) (node (lf 7449960527) (lf 882803389875388466) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 107214597963811) (lf 990883183661023270) (lf 9731956871)) (node (lf 61026049777679) (lf 963849490866438160) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728661) (lf 9150593986731289870426) (lf 1728661) (lf 1728661)) (node (lf 16712130791) (lf 1099000917913403462) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 9003056040948131495986) (lf 14429642887)) (node (lf 135802102669491) (lf 131948912115736) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 860285394758287372) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050869) (lf 8560054936911655288840) (lf 17249050869) (lf 17249050869))) (node (node (lf 270359) (lf 1080963977066709046) (lf 270359) (lf 270359)) (node (lf 1441184869865881632) (lf 8855220874082240544808) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7047274567) (lf 108858027065380) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 6789149493632830849036) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 7453313345080875483148) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 113260637044808) (lf 1564815) (lf 1564815)) (node (lf 56630687899719) (lf 7896134297435675148328) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 860290894061338662) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92918464454789) (lf 3440993) (lf 9003056024455457079316) (lf 92918464454789)) (node (lf 26940786647049) (lf 6420169578360718196752) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998018190) (lf 8855419042361449857082) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 990893079467360312) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 720655664502898824) (lf 89619861930000) (lf 8560280133385698639910) (lf 720655664502898824)) (node (lf 7583703081) (lf 9298140877041540218896) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856248672278) (lf 860268901815189512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 1099005865245966440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 878297596123529256) (lf 8560181066288524214332) (lf 6107389979)) (node (lf 12416639145) (lf 8855193845887406506012) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 1098955282677751820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 7305757404690416893960) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8560280119092047478796) (lf 1089541)) (node (lf 15100813457) (lf 963883583041880142) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 6863008546213539004462) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461608) (lf 882810541734133802) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3539313) (lf 127550328537124) (lf 13624254603)) (node (lf 1044936279962468488) (lf 8855193839290336739344) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 794641) (lf 1135024762163740744) (lf 794641) (lf 794641)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 89620666875928) (lf 882806686598234160) (lf 12013723795)) (node (lf 133603213598867) (lf 819747494782369816) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 860290892048072712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 6789068426640514777096) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888187405) (lf 1135014319756378152) (lf 9003056051943247773766) (lf 18143888187405)) (node (lf 138001260109995) (lf 8264979100320919928860) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 882786897200971796) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 8560199052099731406856) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 846758097833033748) (lf 13221666949)) (node (lf 30239724199943) (lf 1008926174237950042) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 7896134300734210031662) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 111063492804656) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279629) (lf 3391869) (lf 990907372917112868) (lf 10537279629)) (node (lf 1548459) (lf 8264961079325340647440) (lf 1548459) (lf 1548459)) (node (lf 14698602707) (lf 9150593980134220103758) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 1098986069003329604) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 123156241842200) (lf 1044943972181000240) (lf 10537312389)) (node (lf 134153036513428) (lf 927841584031383576) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321755) (lf 1098953083654496264) (lf 6510321755) (lf 6510321755)) (node (lf 68727732084797) (lf 1098953083654012936) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 122606686879780) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 747674506507878412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 7453331363877431509012) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 1135043456478969976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 761869) (lf 1135007169977581622) (lf 761869) (lf 761869)) (node (lf 16175194347) (lf 945860937054306354) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 123158389325859) (lf 9002812839971183280166) (lf 13892706443)) (node (lf 11142328842320922066958) (lf 1116971880478736400) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443400389) (lf 9150666047623862812768) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 1044946177043005514) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 107212853280796) (lf 8560136028093227171896) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 1080977167783411736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 882782499154460684) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 882780298319101960) (lf 16980549853) (lf 16980549853))) (node (node (lf 778267) (lf 1135007172595253302) (lf 778267) (lf 778267)) (node (lf 1441222253261226016) (lf 7600878305864728363048) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 6912794663) (lf 122609103093796) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 9002758782482003574796) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 8560136003903971360780) (lf 1335429)) (node (lf 2214830105) (lf 119859854393416) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 8265105207707556298792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 1004410480183771174) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 92368171745412) (lf 3162467) (lf 882796790993436708) (lf 92368171745412)) (node (lf 57727112224777) (lf 7895909104260166680592) (lf 57727112224777) (lf 57727112224777)) (node (lf 925775) (lf 9298239979323086733370) (lf 925775) (lf 925775)) (node (lf 7986896979) (lf 1099000916973879352) (lf 7986896979) (lf 7986896979))) (node (node (lf 87970662170760) (lf 963859940119330832) (lf 990885382684278826) (lf 87970662170760)) (node (lf 32439284424723) (lf 9150666003643397701648) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430134423) (lf 122604673597448) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283577) (lf 6124949611188743929864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 878304193193394216) (lf 8560280145480326545468) (lf 14698127515)) (node (lf 136351858475176) (lf 783712101901647900) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564941984) (lf 860278798225293332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 8560136001704948105224) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 828743699055018004) (lf 4630585349)) (node (lf 352291) (lf 1080977171206242382) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 9150404811357684154414) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1044940128319766570) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3309941) (lf 882806686598234148) (lf 13624369291)) (node (lf 10994520702000933650442) (lf 6862972500923845558288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583899665) (lf 1135026961187029064) (lf 7583899665) (lf 7583899665)) (node (lf 68727597867109) (lf 909834883244310596) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 107214061027352) (lf 1044936275599491120) (lf 14161436819)) (node (lf 16443187379) (lf 1080956277062172696) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139083) (lf 891817738707189768) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 8117233999950018412552) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 95668450951214) (lf 9003002015344788996178) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 963856087936204828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 909832138022010900) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 9003001974662858768392) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1044916484390125588) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 1135026963804553306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 9298086850338686091310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2072811) (lf 120952655151152) (lf 2072811) (lf 2072811))) (node (node (lf 1140973579) (lf 3539325) (lf 1099005860212703268) (lf 1140973579)) (node (lf 1433647) (lf 837748700360425488) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9298276019115222040654) (lf 14698569875) (lf 14698569875)) (node (lf 2072821) (lf 945864779774967878) (lf 2072821) (lf 2072821))) (node (node (lf 1677910035) (lf 136350381572120) (lf 1099005860212703280) (lf 1677910035)) (node (lf 31339772796951) (lf 1116992771199516696) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241869853) (lf 1004384090159480844) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 7231871349203642138632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 927841589735833654) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 9150666010240467468316) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 105015306240036) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 882782497342259212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 9002857866071852417044) (lf 13745036271623)) (node (lf 1384489) (lf 783705503086870544) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 8265123229802647207990) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 734172510832263184) (lf 8560118003799113007142) (lf 1187857)) (node (lf 131403384938639) (lf 8265069165716397735952) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810581) (lf 105012756471820) (lf 1810581) (lf 1810581)) (node (lf 9150697582724241866934) (lf 1098989367538212938) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 963877533110681628) (lf 8117450199120411656248) (lf 84626873552489231146975240)) (node (lf 9076653868811560468630) (lf 1117015860944044056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 1004411577950584844) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 990866690986606600) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 927848738104918074) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 9150404808059149271080) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 120959097602084) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 9002776796880513089548) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 8117450174931155845132) (lf 1335431)) (node (lf 2214797329) (lf 131952334995528) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 8855419032465845207080) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 1004418176765280294) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3342691) (lf 891806189405683748) (lf 2885787659)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198289) (lf 1008919572671742024) (lf 5302198289) (lf 5302198289)) (node (lf 7718199347) (lf 891817742196850748) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1008885487811190800) (lf 8117459198623085019178) (lf 3422724115)) (node (lf 12550856883) (lf 783712100156669976) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 860280996443275272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 7231754255613330292744) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111115) (lf 981877088682983464) (lf 7748524331441874059332) (lf 14698111115)) (node (lf 67624059232299) (lf 9150368772665060474908) (lf 67624059232299) (lf 67624059232299)) (node (lf 827459) (lf 105013292957716) (lf 827459) (lf 827459)) (node (lf 2105473) (lf 8117450172732132589576) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1098959680723779604) (lf 2483200005)) (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 7047028745) (lf 9297996778346138517550) (lf 7047028745) (lf 7047028745)) (node (lf 7181262891) (lf 105015708942384) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946263563) (lf 3408249) (lf 1044938474622779428) (lf 1946263563)) (node (lf 12550791339) (lf 8264925050528321617936) (lf 12550791339) (lf 12550791339)) (node (lf 63228026216531) (lf 1117024657037197384) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 1004418178778546244) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944596496389) (lf 107214866432024) (lf 1044938474622779440) (lf 15944596496389)) (node (lf 12685090965) (lf 837765192095219736) (lf 12685090965) (lf 12685090965)) (node (lf 120410684874907) (lf 1004413776705437704) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 74770012209160) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 981880387217866798) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 1116978477548503068) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 990873288258060308) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 6789068428839538032652) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 127005338443943) (lf 1117015863829921888) (lf 127005338443943) (lf 127005338443943)) (node (lf 614469) (lf 9150666020136072118318) (lf 614469) (lf 614469)) (node (lf 138554573144292) (lf 134148203995184) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3154239499) (lf 3441023) (lf 846767993437683750) (lf 3154239499)) (node (lf 26941189316623) (lf 8855274904083629555728) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206034056095482002) (lf 8855446079352376918102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1044943978019749958) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 9002902918560800620594) (lf 5838921751)) (node (lf 11437512781245968695318) (lf 1080966172666970136) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057693) (lf 1004393985764278284) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 8560036922513145774088) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414157133615939724) (lf 981884785264377910) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 6862972514117985091624) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 107764957872164) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 990868890009763852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 7748524305053594992660) (lf 22541666230281)) (node (lf 57727112241189) (lf 927820693310210064) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 927843783054786618) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 882806688410271800) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140957193) (lf 783715955024183312) (lf 8560172046994641551398) (lf 1140957193)) (node (lf 1071961176664227982) (lf 8043744265628499492880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482309) (lf 105015709261880) (lf 16443482309) (lf 16443482309)) (node (lf 66528306077753) (lf 1044950575089516626) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 1008913529384468508) (lf 8117477220718175928376) (lf 10330428900450345598984)) (node (lf 8120639543) (lf 6420223628153316507676) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 945832893937762316) (lf 778331) (lf 778331)) (node (lf 974943) (lf 9002812823478508863496) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 1008908582051905594) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 8855274917277769089064) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 134153237332004) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 990868890009862156) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 9002812825677532119052) (lf 548869)) (node (lf 1237135) (lf 1116999922454822970) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 1080956277062434856) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500754985) (lf 1004400584578973734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 8117513229723985657876) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 1116971880478343184) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 1135009369000837178) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323209264) (lf 945860937456959544) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 82208726765350394861289480) (lf 837759150552727568) (lf 9002920926362240368678) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 8265123208911926280208) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 860264503768612872) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 1044957723861254236) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 1134996726765027356) (lf 7453367414664683094076) (lf 6107144219)) (node (lf 8120639529) (lf 7895963154052764991516) (lf 8120639529) (lf 8120639529)) (node (lf 1827031) (lf 1044912086343999500) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 8117396129536604045320) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3277107) (lf 8117513225325939146764) (lf 1335443)) (node (lf 794657) (lf 138549404860488) (lf 794657) (lf 794657)) (node (lf 1035945575395639430) (lf 9150666016837537234984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 1099000915765919782) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3285391) (lf 107756703318052) (lf 9597722763)) (node (lf 101166412513416) (lf 7895963147455695224848) (lf 101166412513416) (lf 101166412513416)) (node (lf 925769) (lf 1008923970718318664) (lf 925769) (lf 925769)) (node (lf 16577880243) (lf 1044940129527726140) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 1116999919636250640) (lf 1044932977064558640) (lf 10403094675)) (node (lf 16308920467) (lf 1116978477548142616) (lf 16308920467) (lf 16308920467)) (node (lf 16644833494) (lf 860285394489851912) (lf 16644833494) (lf 16644833494)) (node (lf 2056315) (lf 666607514057605128) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 1080971124227833896) (lf 9003056050843736145988) (lf 33537051025429)) (node (lf 11585104750433446215706) (lf 9150404801462079504412) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892581) (lf 1004403881905946644) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 9002902895471056437256) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 8560054943508725055508) (lf 13221568645)) (node (lf 1315106069256880132) (lf 1080981571400237142) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7181393995) (lf 1080959575597318190) (lf 7181393995) (lf 7181393995)) (node (lf 16040943819) (lf 122608700391472) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3187075) (lf 1044943972181000228) (lf 10537246859)) (node (lf 102816082649227) (lf 819734301850910736) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512451469747699730) (lf 8855401038958056620110) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 1044942872669577284) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 117658683621400) (lf 1044942872669356080) (lf 10537312403)) (node (lf 134153036562610) (lf 1116988373152940056) (lf 134153036562610) (lf 134153036562610)) (node (lf 9224371956933029609626) (lf 1044940126038065160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 909801896485879816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 1116988376039227438) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 8265105201110486532124) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1098959680724262932) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 8117234002149041668108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 9002839851673342902292) (lf 11208351879)) (node (lf 127005338427527) (lf 1117024662070427760) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241738765) (lf 1008906378532159542) (lf 6241738765) (lf 6241738765)) (node (lf 7449960495) (lf 1004410480989077554) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 102265520676922) (lf 1044926379994775590) (lf 11745239183)) (node (lf 11142049619144025096206) (lf 981863889644355600) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14832787653) (lf 9298167939321234718810) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 837759151358033948) (lf 7231970454783723536440) (lf 14429905047)) (node (lf 101717107859607) (lf 136347495497752) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 860288693293219852) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050845) (lf 9002776794681489833992) (lf 17249050845) (lf 17249050845))) (node (node (lf 778273) (lf 1080971125167358006) (lf 778273) (lf 778273)) (node (lf 1441222253529727024) (lf 9150368779262130241576) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047274535) (lf 122608834625572) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 7231871351402665394188) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 7748461250260765179916) (lf 1106053)) (node (lf 1826959) (lf 113262784528456) (lf 1826959) (lf 1826959)) (node (lf 47833655336967) (lf 8265069178910537269288) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642281) (lf 1004406082137194534) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 3490145) (lf 91262686642212) (lf 756683911430455428)) (node (lf 57727649128485) (lf 6862891436130552741904) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 8855446063959214129210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1044940129259290680) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 107212047974416) (lf 9003056034351061729318) (lf 720655664502898824)) (node (lf 7583703057) (lf 8855446040869469945872) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856248573974) (lf 1004384089891045384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 1099005860212703327) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 819747502097350696) (lf 8117477222917199183932) (lf 10537361555)) (node (lf 16711622839) (lf 9150341751067296202780) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 105013292859412) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 7453331357280361742344) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3424567) (lf 9003001976861882023948) (lf 872488965)) (node (lf 123156108116112) (lf 981897981551394894) (lf 123156108116112) (lf 123156108116112)) (node (lf 40136939708425) (lf 819750794525327406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425576) (lf 1004411579963850794) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476787339) (lf 3178869) (lf 134148203610148) (lf 11476787339)) (node (lf 1044936279962468488) (lf 9150341744470226436112) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 925713) (lf 1008926169741606984) (lf 925713) (lf 925713)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 107212852920344) (lf 891813885987192880) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 92363808899096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 882810539452432392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 6936642379230459625480) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477269) (lf 819750800632234030) (lf 8560280153176907939914) (lf 33537319477269)) (node (lf 138001260109979) (lf 8855274910680699322396) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 1004410478975811604) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 9002920909869565952008) (lf 1056881) (lf 1056881)))) (node (node (node (lf 882786900221427845) (lf 3260741) (lf 882786895388868628) (lf 882786900221427845)) (node (lf 56628540203047) (lf 1008926176385433690) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 8265069182209072152622) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 122609103093808) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 3416479) (lf 1044950569250865188) (lf 10537246853)) (node (lf 1400973) (lf 8855256889685120040976) (lf 1400973) (lf 1400973)) (node (lf 16309215443) (lf 9298167932724164952142) (lf 16309215443) (lf 16309215443)) (node (lf 2040053) (lf 1099000917779185732) (lf 2040053) (lf 2040053))) (node (node (lf 1286293) (lf 123158389325848) (lf 990902974870536240) (lf 1286293)) (node (lf 134153036562580) (lf 981884780365135896) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 747672308155727880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719763613) (lf 837769597188259894) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021021) (lf 8855446047466539712540) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 105014769303588) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 76969035464716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 7748479269057321205780) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 7896134305132256542774) (lf 6241689613) (lf 6241689613)) (node (lf 16175194343) (lf 990896933328093234) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 131954482479139) (lf 6936804525309719674918) (lf 11745222791)) (node (lf 96218744414351) (lf 1134986279256653840) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443400341) (lf 9298240000213807661152) (lf 16443400341) (lf 16443400341)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 927831143905607708) (lf 7305793459875714990136) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 981902372551442456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1004410478438940684) (lf 16980386013) (lf 16980386013)) (node (lf 16980549821) (lf 891787497708060680) (lf 16980549821) (lf 16980549821))) (node (node (lf 188431) (lf 1135014320695902262) (lf 188431) (lf 188431)) (node (lf 1597507) (lf 7896026211044618059816) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 115461539381284) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 765688905688498188) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 9002857861673805905932) (lf 1597573)) (node (lf 2214830097) (lf 123156241842248) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 8855401018067335692328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 1004411579695415334) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 92368641532038) (lf 3195235) (lf 909818389160312868) (lf 92368641532038)) (node (lf 31339370061833) (lf 8264843985735028801552) (lf 31339370061833) (lf 31339370061833)) (node (lf 647185) (lf 9298276008120105762874) (lf 647185) (lf 647185)) (node (lf 7986896947) (lf 882810542942093372) (lf 7986896947) (lf 7986896947))) (node (node (lf 87970662154376) (lf 963877532305375248) (lf 6936777505910978658346) (lf 87970662154376)) (node (lf 11289668611578869858322) (lf 9298239956233342550032) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577650887) (lf 860278797419986952) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 6272523563778688778248) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627475) (lf 107213658587176) (lf 9003002003250161090620) (lf 12550627475)) (node (lf 1531963) (lf 7600842270470639566876) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1004393986301149204) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 9002857859474782650376) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 846758097832935444) (lf 1409392645)) (node (lf 417827) (lf 1080977173353726030) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 7600896323561772761134) (lf 7047028805) (lf 7047028805)) (node (lf 7449960523) (lf 1098983323848310826) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 3342709) (lf 990893079265738788) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 783705504831881232) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7584096273) (lf 1080987063388209224) (lf 7584096273) (lf 7584096273)) (node (lf 1675405039932162148) (lf 1004413780731969604) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7748434236364146507923) (lf 100066497314840) (lf 882808885621522480) (lf 7748434236364146507923)) (node (lf 12685041813) (lf 1116985074618007576) (lf 12685041813) (lf 12685041813)) (node (lf 121510733373595) (lf 891787499385962504) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 9002677715489687502856) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 107214061240366) (lf 9003056058540317540434) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 981870486714122268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 9003056017858387312648) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1098959680723877908) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 1135026965952036954) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 8855401021365870575662) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974501) (lf 127556167467056) (lf 1974501) (lf 1974501))) (node (node (lf 1140973575) (lf 3359103) (lf 765703199339659302) (lf 1140973575)) (node (lf 26941189349415) (lf 7600896307069098344464) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309182611) (lf 8265123247394833252438) (lf 16309182611) (lf 16309182611)) (node (lf 2007269) (lf 1004418178912763974) (lf 2007269) (lf 2007269))) (node (node (lf 3691192343) (lf 136352529055768) (lf 9002839868166017318962) (lf 3691192343)) (node (lf 30239992635415) (lf 1135007169977434136) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 105012755988492) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227422780) (lf 7305658325498614562824) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6936696433977169445004) (lf 927848737836482614) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 9298239962830412316700) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 122607492284452) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 891789696731217932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541666164743) (lf 3490135) (lf 7748515297854340235284) (lf 22541666164743)) (node (lf 26940786663461) (lf 819734300642705424) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 8855446061760190873654) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1098976173398679602) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854093) (lf 878287698908119056) (lf 8117414160427787976742) (lf 26939175854093)) (node (lf 855780147877691534) (lf 8855364976076177129488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2007237) (lf 105013293342740) (lf 2007237) (lf 2007237)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 981874339434151964) (lf 8560172056890246201400) (lf 10330320810210796666888)) (node (lf 1515577) (lf 1135030259721961496) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 909832137485139980) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 1044909887320358920) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 963872585778118714) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 9297978760649094119464) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 120952655151140) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 828739301008605196) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 8560172032700990390284) (lf 1597575)) (node (lf 270361) (lf 131948912115779) (lf 270361) (lf 270361)) (node (lf 127008023044231) (lf 9298140890235679752232) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404841) (lf 990896932522786854) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033271307) (lf 3178857) (lf 990885382684229668) (lf 5033271307)) (node (lf 101716168335497) (lf 6715371526736136437776) (lf 101716168335497) (lf 101716168335497)) (node (lf 7584096335) (lf 1080977167783411784) (lf 7584096335) (lf 7584096335)) (node (lf 16577896691) (lf 1004411581171810364) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 1008913528579162128) (lf 8117477213021594533930) (lf 5570207763)) (node (lf 12282388627) (lf 819740897712504856) (lf 12282388627) (lf 12282388627)) (node (lf 1843415) (lf 765686709819359240) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 7748263089678137262088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698373275) (lf 981891932425502760) (lf 8560181070686570725444) (lf 14698373275)) (node (lf 32439015923739) (lf 9297942725255005323292) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 122605479002132) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8560172030501967134728) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 747678905225494548) (lf 4630683653)) (node (lf 1315073083908046852) (lf 981902377450422358) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1663051) (lf 927837185985019950) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 105015977410608) (lf 1958123) (lf 1958123))) (node (node (lf 1946296333) (lf 3424633) (lf 891820483057057828) (lf 1946296333)) (node (lf 11745452171) (lf 8855220860888101011472) (lf 11745452171) (lf 11745452171)) (node (lf 50033618214931) (lf 1135039055815114824) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 990899682979577924) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 10939334680) (lf 891820483057057840) (lf 10182728842672787832836)) (node (lf 16443220153) (lf 95662343831576) (lf 16443220153) (lf 16443220153)) (node (lf 138003407790235) (lf 945860934235734024) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 828737101985251336) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 1008901984982138926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 1134992876326420508) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1004423673115541524) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281824) (lf 6936642381429482881036) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 7305739396888977145876) (lf 9597689991)) (node (lf 100616656707719) (lf 1117015865977405536) (lf 100616656707719) (lf 100616656707719)) (node (lf 761931) (lf 9298239972726016966702) (lf 761931) (lf 761931)) (node (lf 1957999) (lf 860288695843356722) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3506559) (lf 882796790993518630) (lf 3154239495)) (node (lf 61026184060967) (lf 9150422809263519252496) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810643) (lf 9150593984532266614870) (lf 1810643) (lf 1810643)) (node (lf 7986896983) (lf 1044943972181205062) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282159251) (lf 878294296783290396) (lf 9002920932959310135346) (lf 12282159251)) (node (lf 11437512781245968597014) (lf 113254932742168) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389369885) (lf 860280996711710732) (lf 8389369885) (lf 8389369885)) (node (lf 16980599005) (lf 9002758780282980319240) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117414155484147122316) (lf 981891933365026870) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094107697) (lf 783718698971414568) (lf 4094107697) (lf 4094107697)) (node (lf 1892455) (lf 107758515421220) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1044912086343516172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 8117459186528457113620) (lf 40133852274697)) (node (lf 31339370061863) (lf 963849490866044944) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717255) (lf 963872580610621498) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1004410481391730744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26940249612301) (lf 878297594512916496) (lf 9002893904764476096550) (lf 26940249612301)) (node (lf 8781505959233624260750) (lf 8265105194513416765456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 107764958093380) (lf 14832672917) (lf 14832672917)) (node (lf 13872528070710259515496) (lf 1044950569250971730) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428900450345582600) (lf 1080953531236483100) (lf 8560199078488010473528) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 6715371533333206204444) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 990896930777956364) (lf 778327) (lf 778327)) (node (lf 14093889000144529899614) (lf 6936804508817045258248) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1269911) (lf 1008913531397734458) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 9297996775047603634216) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 134148203995172) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 1044912086343614476) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7417c42ff87ba0bfa247c589091d15062c2854088b70ff422d445587fa1152229c3fd08a512262c48488890f1624243448d8b1212321b7c3db06dd0dce1ed837286eb0f6c1ba43b987b20ee21d9c3d907650ec61ec83b084e308e4138426d847209b2139c23904e513761ff84dc84d708e4135442787f6109a28ec5870a390db61ed836c86e30f6c1b8432f847a0cba164c23b059110a61fd8428884b0fec212442187f61082211c3fb0845115e1fe845688b30ff422c45498b0a15222a2c5850a89150e2c285428a8f16142a345958b06165296cc3fb25b1486e1ed921aa5f3012c8f351f9847247e297bc6730d194bd608a806704dd4bce0bc92f1911a1f9646087e485f709ac13885f905f54bbe17b80ef01ce023a976c03f08094bae4188877912221da417c8c1105d4ba60338210a5cf0af41d852e58d6e4b8e202885111694b8608e8b54a5bf1f7c45a52dd80ce4b5413752db8bfa17d439242f58f360bd410852d980de17fc21452d7847a1cec39a832ea5ab03bc075802a880b0fc420252d38b6a007c13752d18af61ec42c652ada55a2cbc967c37b17d54ab61c292aca59b1ce42b68772a5970f740739204a59306140de52c781c60842962c5d30c5d1fc642487f0a573089c95c52c38e760eca960c5f50c5d4afe337866d0b854af644688bf918222fa596c38707120df45965235870e0e244984b5587e200fc0a0923508092cde5aa8b36a577064406381d6935326a41c28956a57315ec3d8858d247e0faa95bc3fd0c9e170a1dac3d907692d561c2837b17e92cde5aa8379166d4ad600b801f011d4ace0318270a56317f42fc879a863308dc18c52af8e760ed2956c37916954aae45187d1910e1f42954c999070a2512953c63f0b854a960228094a5470dcc0b18094a5430fec2f98424a53f08e42fa826ca53b036417543b787b20eda94dc3d90e760eda94cc19303b94a5e11480cd02250bf61ee82fca52b172430d5293846a027415a529185f219de33d86770b854a3e11a809d05754a3621d85c908094a2e236846b08c2468a944cc49060a2bb2943d2871ed203f47fb52878202040c78c528587b21a8435183b2a50708d405282ba90a3221c4285281823e00f490a927f8fba05023efc8870fbd49f61c586b6a46b214c3f0c83b0fc1223e2d885b30e8d1fae3d883bd04320634444888b111e2364467889110661fac4229235037a46ec189813906ee0d228edc5ff23b549ee2e985f50e6d122e2c180e9091549e60738112a4ef1e941f451c1819a031c8e08067005549d640787faa4e7045c3ed52718e6e1ecc3cd526f87f616242c38428a4db08b4926470d8e1a1c7c3cd526b814a0ae2410c2bf0582116208bc8c71041044608b81f9022149a6074810ea4cf499c14882852129499e878827b2169499614682812129498e853827b21bd49862e186bb0cb9497e09a84dca4bb1f34426525b86c2476a92cc02b23c20cac1b85257815a115292ac58702ca00ac0c782109033236440c525383f6083408752519116493e46787ea8e6f1cdc39a85c2a49b039c08a426f847209ba925c0ad08ad476e11c91daa493192c22b845300461cf42e15247830e14ba8f9c58901e647ca922c0ad08b1490e39e84d30a8949060738110a47f211491ec891111d48ee1bc9239844e0fb291bc049024e00aa91ac733031a0e92363c3d90e8619b43cd4407809a101a0f0c6c70ee5077e0ef81f503c148ce08e8142848b172c12252318bda017420c522f816616dc2da85b10592065c015522d84f648ae1219229810e489e3fe87cd91921f32912c87111b21f8a911c295048548861478242848f08c401c8246a43f068c0a1521d8462091a3e3c7c711661ae290dc6f302ce0dc290cc68b0d121e6a90bc11f028548562e78246a427086c0f9858d0fe62364444521187ee1a4408f84c8a41f050c3eec8010e23229c3ee47058e0a1c443cd520d82b21b6c905c17d0e0648263f388911185481e0fc81f705fa1e441b952058ce60bf2901c1570dba0d7c3819201905a236445d40998e72151204bc099001e025a8ffc62b23fb1c2c38e879aa3f702b432184570b1212343c2878d0d121dcc32e51f787fa47da8fcc5f505420d9c0358270a3ef193c05b8456a3eb1d0c1d94127824e049410851f38cfa122a8f8c3dd0cfa0bf28f7c3dd05f547b62c4867d091d47060e281cb018e0844092823901a200ac0e281cb2381216e2c4848a90ab221c42d47c38f8621528f5c0050002179c12a4857800a000c42b480f918e203a435c7c710d5001e00380011143179420b47c58f8a228242bc3990d260c6a413c7c7104d208e3e28856901320244648822a3d3232440451e787f2175c20342f787ba0bda8f2c80911922042403c8c7100d478e1fc8406902722e4409416582c2059401551e182c6057c01551df8e7206542a251dd8ba61a328edc06f04e1476641988d91195475e045808d0055475611c801f0b6a09ca8e9c1f904020772121c23104850ca611c85b3065209ca8e8c7890f02064c1da51c5a38a27141828922a39f0c1c1878ab4a39b471c8e491cb996e12b457551c9894a12a42488af4a38f129c255849519394716183830f11fd470e03391c180d608428dfc307061e2b028ded1bd237e00bc0198fb8a37f46f479380391e2146f60188037007a3c4a8ddc22707d1) (ReplayFast.packedGroup 6 0x64c1db53eda7da4fbc65e84a319414fbe24e84b519a14fb658a8af909362bb29f5c67d01e612329e4c15d279120d641a883ea72b0f3c9ca5315844e4c5294cc65925314fa69f38b11095232e29f3c493095a12945715299a64e4a6494b80e927cb4f948e38ceca7cb12ac2498cd0a5334a6458884ab16294a6625684af19d918ce2b9822b253118c631885a70c654f8e15e83b6904319f498280f305fa208412d825d084e123a418c15d0dc207cc418835ca7c303bc13182fc81ef061410b93e1037203dc07d87f30fca05d29f0c7ed0fd21f943e580f902e94f3633e93cca7bf1cb43ab53dd82fa1f9c41853dba77a06f29ecc5590abe2f429ebc04501214f560ac81f2a7a74bec96e8754a7a34b5417e53cf87fe0ff42a153cd81e60bf29e5c19303b54f26370835ca78f066410853c58f021e149e1c5472783080442d53bf8fe206fa9dec7ef106d4cde0c2872f266e06fa9ddc0550bce1fda9dcc2bf23dd4ede41987cb074a054c1898370a76b08042a353b384b20be417b8791040e0dca9d8c2bd260b03cc98253af84564db29a9d35307d94e3e1ec938ea75b011493d802aa7574b7497d53a9840204529d3c7e510820fb29d2c19f07694e8e41d852ea7430fac9cfc1bf273b1fbc422535ba6b61012993c7b7264d49560649254a73704e40bc536f830a4dba9ccc07302f906460c7819100554dbe1e0936ea72f055c0be539583264a6a9c9cffd1ff2118c7fd53918dd61e6a9c7c73f076a1a9e353879aa71b186c9c5c7c50ff94dd60c99374a71301940485387a70e11bc2339140a70f4514232914ea70b193416453838e860eda9c0c7c126ff1fec90e537d857a4cec100929aa6f706141de81bea6f30f0c3d283eaa6870f049a15377857a1e043c283b704024cea9bac2bd26e74cec3c683b6a6e306149b7c72f074d4db63de8594a6d71e949b4c3eb26cf1d5c9b2c8b3107d4d8e12c8373040e48129b0c89b10ea143a9afc07304920aaa9aec24326b7201442953598e6611042975357811a032c088535587d24d4e985817ca6a347841b9534f8e8a15229a6c2d102214d2e32b85c2a693032c062802aa68f13342a4534582ba143a9a1c1850aba086c445924f017e06fa9a0c04901a14cfe39f8197065a0ee299ec0e726770af48f753398f42157c0c3872d08821d5c98d852ea66f1d5c3f8c7f111a94cd6116933381d20452998c18d0e660e9a997c0e7252d4cb6031826ea65717d4137532982b205f2993c22b0ae61652992c67101d21a348ee930109194c8e0ca8546a64317fc213531f8402043a98ec72d0a5d4c6e41d88d2a63308643d783eaa62f039c8f753158f620faa989c1b320a9494692881bea623039c983530fa28a11ac7fe48ad908e22b2986c38506160f92985c7e710894c2607382bd260f19cc8f753058cfa47ba981c66b05d54c062f9862ea5ff21ac42752fd8e5a14b2973d2fb0eae4b76459888aa5470a24856529191661d5a946c845247a4b42940c899111149ee02f806104211fde3e487f6a4d707cc44e52658ce21232931c5cd25c9498639688c0a4b319c43465249a14e173485752478f46157497d523b906e1e8c2ae923d25f548d607582f6a46719cc17c522d817604428fdc5d323f5470602491c085eb0f7417a47eb8aa21faa910c3db24b148562ec9260a42715ec90942fb84720bea903c3db2545480e1ee9290966f00cc91649a984724b72470d26524c516363d4858c91bf0e0c90148dd87b24b9a46dc0352519236691a89a8919f2cb459b48cd847249ea464c2312501231e31e926a90430ff441048c18afa491a450c1fb240d0fce1f988a0917300f490a48ab8b9e4872122c231048922463d8923a910f0ff49244881807e48ca0f0c7b303c121262e59220862f08dc18b423f846208fa15bc235056d0aee11a82ba857308d415c441387e6104a20cc3f30831095e119825684a708cc129425584660952128c23304a109061188240856b08d415a431b846e0c6a263c3f7098d10561f98414882f0fcc20b44c387ee130a265c3f7099513161fb84c48a5f15f429747f590921fd2423c849108d20e6424883883e722440f947ef91221fba42fc89110bd20ee44888808fb322443ec47e791221f9a006c83b0019201641d88048fa720ec3e9482b907620aa3e4c8870f91219644388648faf221c3eb486d910e21b2454c8ab115121d646088749167233c466487d919e21f241ac8cf1069226646c88988f9723643e5487b91b221ea438c8d910e120ce46c8832905b236441648a7914e22ca431c8b910c5207e45c881e8fab22e43ea48619192218244ac8c711291f0646387c090cf231c433477f91c21dfa46bc8db0efd227646f877e913723743bf489991ae1dfa2d2c8990b49225e44b85a4912b22542d247f9913a16923fbc89b0b4907ce3fb81f28feb1fe40f947f38fea07ca3e5c7f303e500363e5800c8f931f2400647c18f820032296c57d0a5914362bf850c8a1f15fc287447d8b0211f2264c3f709914bee2bd858ca5a3089c96852c387b24b0a04cc58501314ace11c92b2a56f08ec95b52af87b24aba92dc5ff24b548e63d89238a50718f4941525787fa495a92fc6ad24bd49161fe9244a4970ff4925523187e648c2203c3f9080d490e2c29242a40b0f7490251f58096478a8efc3d923e915b62b691de85f3)) (q (ReplayFast.packedGroup 6 0x16c42d994ab28fa1a04a53c3d30cb951f630b86190dfa10b47404d3ba912010412187fd0f8a382469a842d0c321a146904d1d80820fc411883d907b60f7413a829504d609b4a28947d291200642d88d2705921a4c68e921d0ff61f0c44a863d1a75186e70d8381295209041c08e091c363ab42f287fd0f8a186c30b86190dfa10d473d94931a5d186e3fe87c50702382470d8ead0bca1ac41ed83dd0d02529c30d84351a5e018ca4982730b4e16c42d9865d07a652ae1a7949f068d529e40187d10702382475686fd0c1a39eca498d2f0066015c043830f1c855296a5288b69da30e0470d88a31c120f6c1ee94a71da23ab476585e5086a1764697945100c6524c13a8e4304e639ec2d894ab0482197427d84e310061ff43408dab1d721f7c3e28617007a047c1c48140a9571dbc76cc3df1d2d3b46704842d1dc21e3c10184e309e6151476c846f08c635c468b8ed0a94f0e0470d88a3294e51de0209476a94f386c1c08ecb0bb21b54a5394a984ea0a54a288d2ea94f0e047048e1b1d5a17941ed83dd04821fec3fe87c30f8a1864340865d0b62190c1398eb300a211cc20b54a5900a0902a51c3df1cf5528609187c0a93f0f641ed949d82520cbaa4cd20902f1228e6ee8df92932228aa4dcdd9291b376c1ef8dd0a52b190c92548a39c12378c21685e507e20f6c1ee949b04ea52746888063292609cc6ec85a70b624a5444f88a30f86214420280010076355ca468de908c637d4a4f803f1b1d527e1ed83dd00c609cc2d991d504720f64022814b00560cbc6ea82370156373c31e88950d2614046fe5295885a179494a86190dfa1a046fe86d50cb952762f28057085a0fc446d884b0f86105c42687c510a61f4c01a808709461862a4dc3db119e0e546ec54999c12378c6fc842d0dee5264a4983931a2251f401a8dd50d9e10146fe884f0d26229c35b54998f121e543678724a92f015c0444e9d87be3a72a4ac03d02e20a44a175493853e5142a48d35b048551f61ec83db07ba09ac136801b28f9523e05582c8a91b16c42ef924b08e2105aa45c7c50c3134ee70483db07ba09ac136945100a200642d88d351a76115c216847107e5522670483db07ba177c2f2827300c634d2a43c3d907ba521632780b70591520e4028244a90300cc1224e1b8bb6386aa3fc8950ff60902a3ec5b3065d386e70d8380a71b172c9c68244a8f7160407081f2a8f30df453b47dd823a1f7205ec7fb10061f043ef80bd02854f9e3fd87c307e5388e43688029c3f1f244014e1b841a1e64704848d0f1207ec8f180470096494c7088e1989e21652708d3e72392327424b8ae889db1e3c10184ed09fa1512706c49315ed38261ed83dd1c0b17fc03782729b2b00f40b887dc9a2f190c92243818702384468b84f91b29380e0488dcb803203421c0c38108d2387a6adc80524390e066e594791c221744020921d0ff6219c68b8d9508d611746ad8e190c86491416885290a6238347018e1b07be38241a083331c4638141c08123099151e668b84ff1b2951de9ad921c8827179420954738a624912a38c51128a701942134d17a8e2345c3fd81171002229c6e5803d10061f7c0a1814128e651dca298e22a8ef08641c086b90d6e0f0c3d283891c1a0fa47048841066220bc70294050631514ea2984f31c3d51ce6e594531c3e17442e78e1109fa388a68bcdcb007a48742e285d11c22515c68b54539b9608c4a3b8e231172372ca38803d28e6200a68bcd171b96514ca2154779b9600f427b8e110ba251dc401921ca8ef372ca38803d28e71f7ca395475a4fe4872a39c143036606d470682d11ab50e0634983811c0951c608f811d1c363814a37c3d907b651b609a86ad065d51ae321865ca8d3175ca2b527d85a20d3a1c0c3d907b61a3c348832f026a386a1bfc693023a0dfc18c8829022e1f7c457927d02810dfe1bf838102824b7c35b47d58faa1ffaa33d45b04851f760a087dd0489519621a85e500ae1062a31c03d02821f741215295885a179494a54618be6109aa2fc69d0246131aa2ed21d28b71adca2cc8a71001515e02391e2a8ab1a4c35b5453851a380a975d2eb0a1d51461ed83dd289f018c135544d8e5e2262a25c82d107951262d9842509b5511e11d823905f1136e26d851c8d4f1aac35354458e5e1d5a9dcc02b25aa4ee2a21c03d047d510605f8217037d50fe2ee91f4a87b1ef4a1dc22d0b2950e636086d10ced50de8f782fd058209742e1543590d61692a19c6db02b2143aa18c0330522173ca17c089244f489c121542d833e1d142a253d38f464f4aa15c0e301ca00aaa14c185284f1cbc1d25425879a4a6aa11c6f106e90d7e370815d06bd50862ae81bea83f056436d850ca83b157c99b541ba29a10bc8a354198626505e358834ca82b0a448565413a826505485c828d2269505614d82952145504e7b48f89051e3cfaa08c559266f0f0499b540fa3c200ac18f8370a81b0c8c1da540b89c6147291bc0ab047648daa04c4b109322f0aa03c49f1775494692892faa80b0e0c0ab86dd06bd30ae3068c2aa807059c28e5401844205f29ffc22126514ff636d8700825f04cc0978210a7f713342934bcd8ab2156c2a68bcc965315642ad8b28a7f3053c0eb53f78022006404a4c8d8e5e1cb464653f583260f1c0eb53f38f4a1cb42a99368a7e30f640c98210a7df) (q (ReplayFast.packedGroup 6 0xfdc04482330ff6200c40088670fbe229c26384c9242e050435b86b90db605643968557030e08543cf8703241a230c02a883b03e61f04051852e9d0b200c40087df114e51f40a04e3180aa05c40424e2b9c5634b47164e2b8112390c13b803d28de3ae41218801114e200c3ef87fb10ce203c08f82330f32083416b88c71d6638ac34888c9242e1adc35c84c70992061c36d81590a521cb42ab852f10fe21d492b850f08121232715ce431d960ce419a94a31d2d05166bb8333066e051473d8ed91c85051619980890082051445b880504862cb613b82791c79051619b949f0d1e0cec0a28d8b1ad21ae43a784f51afd051619b8333293e16e4347812906760c4c11e8b2d1d3a3b840a286b91d0a38ac3a784f51c613a1604483db07ba3a1473c8e3f05ae0df41c48b3a9d0b1a3c35c86f7009201042df85ab0b66022411988ab0e9e1fec4078ea905ae0f7c4638e8f1d163a1431781d3015a475c0684ea989ea394a0a2c1451d520f7c72d4ee187b20f74a474e9da8de0ceca4f85b90d1e1e3c10186b709ea1514784924508c63bca596c333293e1a3c19d8b2d00823a74121880310a2101435b84391a953a76044827904f634a2596c6f70666527c2d585b31d3a2cb2753c2a7119d2cb6044824907b63a3c1568b2c9d3b02241248e5f854e18ba70dc6fd0d6d35de6bb8041011209f4122880310a236c621b84049aef022413e82411ad61fec3ff8807103e35dc69780431a5a38b46d88e430112179c13e82d704aa0c440288e0981ea02426d8c6851c8535de3fd88071ad602242f3827d00aa09546968d719c5a0b5c7214d2d87b20f74322948e9a4f16cc13947cd8bca1f3261ac087255618623e6c4310f8f1a1430c45e98bd200d40178d6a8bd334bc01d8d068737357ca438d768703179430c41459d220cec72f413f87b20f7430d408987020f6c1ee8e1b07364a7c15185e9027e05143e38089008200d46884089811237446fe834307be376a044c5d107b60f742fa827300a24a7c13a82a31c12090c40187d10f9a39246908e5b085e022438b87cf86f60e2463547cd8ba20f6c1ee929f04ea090c40188510fa20f6c1ee85f504e6014494f82750f9a1f3c21c80888f9f0f6c1ee929f05461f3a3e6c3db07ba4a7c15187cd0f9f352c1a183db07ba4a7c15183df1a591f3670487cd29123b823e6ce090f9a10bc1a18e9c8f9b0f6c1ee85f504e6014494f8275010e0f6c1ee837b060a0e2438b8c348f8f051409f85e91c863b2c1a18ed88bd716e41644145827e17a41ed83dd0bea09cc028929f04ea0a8c70481451d5a37746978dab006605c421980890f9a1ff411f4415823e35c20a2c3db07ba4a7c15185f504e6006c00c8051001e09d470487cf0ba201040a28d0d1b6236742178414828b01042e8824310061f7c3e88851080a1f1c0a08145023a047c0d18d710bd6349a3e3c1710f8d35c61ec83db28de0cbc3518f008bd717ac04280f501a11f3e1ed83dd253e0a8c13a8e091bc634446c7842f006a05c4a4b87cf0e2205040e8c11d023e3754a378dee827f17a41ed83dd0bea09cc00c8051001e4a7c13a82a31c12074409f85cd1ae2378c6888d8f085e00d40b8949724ba10126b8c5cd0082090c40188511d4e35c40b88db1291310bc2024edd8dee1ada753c5cd0082090c40187d10fbe3a9c07a80851a1a050408e811f1a4e51bc69f4ea78b9a010412188030fa21f7c6b880890bd610bc0688db10346051209fcddd1a5e390c6d585cf006605c412188030fbe1f4404280f501f635ac06881a3119204fc75c811d28de398a0e8c5e907b60f742fa827300320144007929f04ea0a8c7048ea71d5a37746978e430b9e00cc12188030fa2074476e8433010d3b7607a80fb1ad6074c06841d18b9e34bc01982431002229c40187d11c860064028800f1dba522404280f503a20342a44c5cf291107460e88ed8a913139475c869128fb0e2435b4edd9d7e173c69780330486200445388030fae390c6b580fb1da203042af86b909ca1a4475c4ed1813a027c71694871d653a9e1ed83dd0bea09cc00c8051001e4a7c13a82a31c1217346b8803508721014451885301ea201475382431ba203ec6ab4ea781a20744121948c9ae317346888d350082090c401885108561012451c035080a497404347c7885634d230dc2d30c8a0b222f5c089010a10bc72480fb1ae117a61ed83dd253e0a8473d83db07ba4a7c1508e3d054634a46ec804104ea3824740842f0bea09cc02885d1082b090c40187d10206021a1f0c7c710b10e6e70d839b073b0e742e585c91bb90e7676285d11bf10e6e70d83811c12228c118861b1d8a3b740208ed12926351c02b842f28fa090c3fd88030fa202240438e570f86203c1c08e091dba386c76294931a8e10bc02b80f901f6361416782d11c6a3a9c10e8d03060a0f844638eed0c86492c2388417082a167c2f485eb02b20adc1ce839b24d551f66a3828d1cad3b467478e091dba1e243ca8ed11a8e015c21794951b8251f439283431d4e0f7c72b547d9d1e0f6c15888ce9da33a3c1ed83dd00c6395c13985a70b6234ec32e83d307be3a9a69dc7990f121a3268ec51d0a4d236e2d8865c8c370e0470d88a31da2186c1f880411a3a090c401885111b6228c0208d1d04861ff43e286b11c120f6c1ee94891a76018ca4982730b4e) (ReplayFast.packedGroup 6 0x351e2e880412439343634e84c898c751ec44e424d8112090c13b8e3e8137022411983d907ba093c12687f90f8218d404d82c8965b002c18d459d8f561c041f681d1908e2312050c1211bba355c2ce80a11baa318c6c781d11bb20d046fe85cd1bb62cb41cc8693063620a4412811710da204c45786b90e9e37d49418de91a2e14a429884c91bdd318e6ea81fb040604e41a68c6309e6076a415c31b10561fe2683c7ab07d9318e6ed808907b20f746968dcf0732318c34e8def1ba20b5c5c984e9036a37d2631cddb023a34b46e78399007e0c6c414882510561f7c4098c6302864a0c6f781b51bd2341c6fa4c639bb621bc2648c630a521db468b8df50a5637a2631c08907b20f746968dcf1ba20e6416b8c3d07862e4a050c2d11aad003611980a100b20032451c2d1068d16766ea808906a6355c3c782030b3a166c2e68dfd11460e246318d8f09de37bc28081231bea151418c8d17105237a4436852b0991318e08e803f028249cc18c48a39a5a373c451839905a2376a451c3d907b61b3c631459d9baa16746c788a3165b048c2728dee9147363c6ab8b2d01120d4c34983191052045c43688af114611a422e84c91bea37a46f78d078a62345a596c4fb1bf9228e35c855309ea37d22cec59d1aad205e12985a10631167609c814586ee0b441a24121824205146fe83350672526a0a2c1211aae05140e8cd2d1b9d0516090946f1bde1a440a28d571bba0744a4f8d8f07b20f6c19781190036167435c803f102e345c29484c910de1f840a182d10786376a40bc45d1bd1167634883f1011208cc45788a7101e219c26384c90a0e14a440b92451bd216744634817811208cc31a85b10b4a109c2f68de283a351bc6f786910b723b846e781d1102e1ae44578867099214a49228de9014a18f445148178b723b846e7808907b20f746e882d105ae376c3a78df5102e02946f48d17077e0f0c2b58b92902f022416b83df077e0f0c6ec82b50666205c6c787df007e050a0e8c1d11b1e0ccc19b949a9147203c7708dcf01120ae42cec2d71ba110564038254828b04840a285cd1bb90516090946f07b20f6c6ee8dfd0d460cbc19d81191bde363c01f85c90b361674044823307b20f6c351832f00360ce46ed8df91aae34b46e781450fb6219c26384c90a0e14a468b8de9014a1f0402e94611bc505160a181b509e637d2090c089024217442e78ecb066a0ce419d8e7b1d2e36ac13c803d082a510c40187df028606d42798ebe824351bc04483d907b635dc0a28e2b0082228c0908d7b1aa2047c5968d8b0d460cd41978d670026006c13c824310061f7c0a081710122341a596ce2b028a35dc45181211aa251bc6bd811f19ea01043488b2d04863a1474e4b2d811209dc6b04121a8de02240908b2d1dfa34346a382771cad351e08f8d030082090c74e88030fbe05040a18171034636946a34d0da8de3bf408f804101120f641ed8f0d0d460cd41978e8f0026006c13c824310061f7c0a081710122351a596c0891a1a1bdc6dc8d4b04ee2cb419a8e5a9a97105402083d907b6090c40187df0282050c0d18d3f1b4a0cbc3518d4b02e21c8c7484db9808251bc1ec83db1b72090c40188010fbe229c35b868f065e046490f8d3e9b730104044823304ee09e476c88b89a1b343470186b11b7238c61e8834e9b73022412483d907b636e2701cb2d0082022412483d907b6105412188030fbe050c0d18db99a7e0cbc2d985ab1cbe36960218e029a7f004c01080d0965b2cb40444d0d87b634341ca833504ea0a946a580410486200c4288439080934361ed839506ee0104a378275054a34fa090c04107e251bc044823307b20f6c6e08db91c62369419a8dc50d22048419781190e4638dc13a82a5048634343fd805510ce1f0426485290892345c6da4e3787b60e52090d46f1b7238c46d283351b8a1a4418987231b3a16e47708d990b5616cc6d28cf700820224119827705ae090c3fd87ff101e201c433881f118e36d4922862b0c5e14a434082a50992130c1888d0d0012048411180f910620942718c2d11c6d228e0a288a31c62354473c83391c6f36a41ef8d9c9c63228c71581451aee33f47408089008203d413c824310061f4471887ff103e214471b8404882b046420a4e37811209e47458e8701ea02242dc86a31dc2396c71b84a705ae0c42743c04306ee022412483d907b60cbc00d809505523a1c38b83d907b60cbc014946f047a08243ca85d51de617cc28e8ea69de7170c329862a9d4f1e240fd852709e61652745c377011209241ed8d471a961c5c7534e8785a252aa740c6b11cf30ddc93e4cfd841a07ec08948a39c5605146bb8ef301ea0104a378f091cf2228c67e8d3f8486200c42884051d0210e469f4e8184861fec433811f1d3a1a442bf84c699fb0cd407a80891a96015478048a3808202241248e8f19fa3a1c6948e9d00aa228c748842f0baa3a0438b85f31cbd39e6784804128de522467e8e87023e3a747488339048639e440187df028606d42798e8aa9130104a37833528fa340c77e8f0d1d3b3a741214f099b8236947848d0d28fb0a941ed925d8e460e52784c20d03f601cc08a4f018872228a779c08904ee367404482771de6396c19a8e3c9de7022413b804128de487476cce5119f63a72715c1451ad638ac6d54ea984ee390a74ec691023e)))) (q (q (ReplayFast.packedGroup 6 0x36ee2c28589015a116a6d1c5870b0a1a443498dbb1aea368a0fec20f03fa04527afc6910d6d2cde02a8b369a1f343c2168db29b7f397c6df4ee1807221226dfcdbf09ea3b827a6c7710aed3cce091831a9e63179c02a828904a93c9e2f385e51b9b373496c8de69e13089c3d88f07a51a0fb2770cdbf1dc236da687c5870b1210ec21180651a1d3b8627884651b5d36fe7708dbe9b2f161c2c485e70bca365c96c8db29dc313e4770846f08ce3ada77ec5870b12179c2f28e159c2a4b647584ef9808a3bce14f8ef180c60252713c5870b12389c96c8ee49cc3161c2c28e609dc33bac27c84651d853b762c185870a4d36fe6df84671b6d091e2e582469d93160c2c386cf0a4d36262c2858924ad20e63488e81242d0fc61f88ec91cbe117477843f19072362423083f0907316142c492571de2117c2788f068a5b1c9429343f19cbe3bc2006c6930fc217341f88881023a1ae435b8215030e104418d83190aae14b41e0815710fe220c41788390fea501400693709db31a4c35c4ea982b208843d192f325f53a862c185871d413a9e032926e9d4701543e0450b8b0e162471545098bb647d223cc5850b1202dc327845a88ef142c284847908ee49aa750cedd0a4d3a762558b6c9d2322fc3814e8ba6ca1d4a743c6f70a4d3a162c385851ae93a0696f86b89cf30dc41b983211cdf09842e14e6d89ea0d3a730c12b09b935d61ff925e9abb35d496c8d5c9cbf16142c48e378c86114a715c0650845380e3d1875a9bfb1b6c0ac87ab07120fb442087e510ea22fc0be8def8a1e10d438147c98e8a067c1db469b8f4a1cb49b44699a70e4e4a208c69b0e5e0c6a1d2c5590e024af497d41ad84720aa20adc06f2641037e1e492ae817b5024a038bb280b707d498f404d81be02f402d8047009a3c9c08f8691005a00440d68f4708b214a4264886f0fc2056a0d6c0470d31056e90b81b302b5016e016841101be173c1d28da904621a441fb88b911921fec401880110ce1f7c45384c9098e485c35c86b70afa05640d681a503661e7c39686db0eae234446988751076143c297809f0f92016c0f94db580ba09521d2c41101be173c05e8691008e01340168011243a1fec43384c90a521164799852b0749356e6ad886e9a5b18b431786710e1910460268047023e13c42368f34817b011c0268643017a047c7998467074b13c479a40bd81be190c3488047009a00b400780bd1e4e3ccc11885cf013e4dfc2d8863507ee219c44a87c1098e141c2088dee817b037c0238dfd1b6a34b46da85cf008e37f431a8691005a0fdc43787f9098e0e9420880bd11710e9600785b10a0e109c32180471f42119c1d24db5808e190c6da4dfd846208d43228f3a9b6b3d1c34cc46702b50e962788fa282b713c47a440df808e1a647d78f4d0462013479b811f1a9a176c016801500220fe41fb864308b214a4701880f10ce132426285a30b361a3c6d485c31f2e0b347b3809d251e0ae43e080df1bfa056c7db8db510061f7c0a181ad034a07cc41b83a49c07011c0268f37023e00b43ed8e2b02851a6602384671c050e9634c869d074938ae0d98e0389e23ed26fec5f50be63d7c02e8fa69beb050c26488670fb537be2138f3090db3434414c86d105137a60d892169bab1ce42a04db58b9648726d4c1b1241e48726d0c64308ad366632784589af74e2c1214d718f721e6a6b4c2952901357e2f2843500ae105a6a8c36104e1352e118886f1a5b201445c46338de6500a1e7c3cf0c65205e161819b0761204e091831b102e4872405c03d0732047415d8815101e209c3fd831b0b364872280c2550622207c40542b7856e3592277c27704850ade15b83431ad10ade02085d1243a1fec08b82b687370d4c6b342b789de14046bd8d7f0d3a048c231831b07320e6a126c0a102420adc02085d110260d341268d651aa235a408e921d0ff6200c08b87df028606d41de8d7f063613a434e8d7a849b357c2e880411a5a36a4126811d0ff6200c43387df0286138c2798ea11a963a8a696c0410ba2487440187df0ff6203c6af8d711a5a36641cc92831b6a1e3c10184e309e6151468b4d71822e04740a181b509e6138c77c869d077a0c6a6afc5d100823684730921d10061f7c6af81b51ae120961e086b890270adc050812110260d2c2e8804105a220926b8c4f31cdd357e0a1811f09c639b26a5c5551a1920960448d651aa2359c08e835304f2090c3fd811706321a742718d7a9027028415b812105a235946a88dd50d2604741dd85d100820224166921d1abe35843fd88031002352c13b81170fbe229c3ee831b11021ae435b82151aed0ade05081211ad60b4473180891b5635c408e803d1d2e37a490e85990b3634b4716839928860c6c125882510260ada6f4ce971cc636ac08e803d10061f7c0a181b51d7e13cc1a64d7181123aa408e803d1bc63b2c6b88e97047e04743fd8803022e1f7c18c81430d3a06d475c84e91d7d35c601e811d011235c44044de38b9e1a4c1218319102f045c3fd4809902e1fec121859b0b2e0c644048252902f201c08b88169ae30b2c6b84ddb85a235aa6eac33f1b15373e9bc8db98f9620f26c7c219274135de2af879f266d352e349811d0ff6200c40081170fbe229c18c831b1102050435c86b706a60d641cf82150abe1e7c0df8703117e1fb2686c1231a19) (ReplayFast.packedGroup 6 0x43291fd2d1247e46ea955d2ab010d4a0697d8733250150260ab8e16a80f1b7438154038666075a9f9c06525414f1e0c983b4a7730ed409691d6a747039c17b53a18e4618c29c9c01901214e1e11481d6a6ff00fc9bdc69324c54de60328424a6eb047468d4d518b56169c1b08d5100360cba8e0c2392381367e3d28d9e90271a744095371a88e4ee29b4c677286d20c62bf8830a44316fc9104e1b8b8e386a15bc121056d18160208604a6c3086ca10519f8bde467a4a4c21b12914d7601e82429a1f17246874de9806e37a29acc3cb26e94c860c69358a61b0874986458d8af6163277ec1631df938563798e1489b71bac26d531f878250a2463c21926f108d611a88c6917308c445c51bb8f6246ea979c0e924c915b62c2856ca5db07d41008112a5d74bac50483bd130d4bae1df83c312cd4b962188437217d250e49f849112854b7ea09828b05323d2a96cc53108b14af603292a4a51f17bc2f8879aa4bf15ac92f528d8dba0d72939c2bd0f9149be2b393ae815702ac05391eea4bf1334913c1950a89488e3c8878d0d5e4afa90fc5b50b5a18aa907c06d084546b600d81612891467e31f85d30b853ed615280969f5f17dc2124fa780d208427d2c4a50952129c5874efd84be0dca779c297053a505223ec0e10cd611f2730ce691de639842188f9e9de73bcc734c4391cd13bce7308f989d4f0e3c1c9826c9d4310ac21b91ac9d3f179c12a4e69887a10cc8cf4e61886e10ac7d24e4ba44e021215bc2b71ad538be044827b04ee3482713c58901d2084270bc21f02f1385627194029293154497d4947928e25242e14e0b8432088c10f8a709c0f1a34155866f04e5373633a85c29b7716540fa81f90a8e1e3442d4db1816a14dc22c4da98b0a4f1a6d1c22d0225367e2a9872d27be4fcc46981e32745365e10d81bc9b2b08649bd4d5d86fa0dec5ba4d398f524ff268dc6930631343e21692ec8fbb219c2634609807a483c1214607a90622922f1c8711175082e24a8c0e823304642c385891b99046669c8e0b0232389c348820b1a3600cc14a85cb0c0d0466301811909f6343a08cc1191a72382c1058d1b00660a542e58d951aba178c3ee824302d61fec08b88670c1135761058d1b052a04646ca83351b4534e669c84e31c4d34e62c3858507fe497c2f1820b1a360a54a408801114e1a4c2e58ea090a3161c2c48e148c131a7418c84c706be1b849754119823e047408c8e0b0d5a178a107c2950b96365400494948417142c6f3850b041e3a7c72586850416169c29685cb0c120a3c6ae824100861ff43e28619086e478c758420f8a16083c6f38e4b0a5a180c1a18d0f007a35ec21b84f71d61182610585b30b9636fc08c84dd807a36a208cc5870b0a046408f84dd1c15083e10585b51c4e1824285820e8c13161c2c286910d26382c92f85e2841f379c1188e270b8e082c2d985b10a5a180c10786091b7e343c6ae8e611b76382c76983f7112a18f41678e2e8c13379c713803d0b8e392c1478607848620044538ea088f3184c35b420f915e1fec70b85c71c0e090c0208eb11b2e386c6d1420b9d4e379c10585e30c0e368c14985cb04623a1470583f71d4e14b41078e2f08f23ac43048d5d1b123b4c31e84f71c4e1a44a3f46099d4e11e4758820b0bc6181c6d182930b963a1470580390486200445384f71c4e1bf47af44799d4e11e46ae84651cbe3b4a23ccea70b0a162492b8608841f082c2f18ea71c2e018c11c8603041e36fc6878d5d008a04a4055802b07f23ac423c860988ba3b4a107cea70416178c3038da30526172c01e8243100621441078db11d61083e10585e31d0a382c3038da31d4e083c27b86911c4d083e1fc82930b9600f41218801114e1fec1188e851c160fdc70b82390a5a225431a85db0b861a8c70d8e2684173a9c70b80630f2e083c1058793062618241b8827323de34e409c82cd068934e66df82cf1ab918267538e171b3e379c69c8e17053e018c2c385850b9600f4725828f04861fec08b86090d1e1a7470584dd0026025270ecc2109323042703c28f1c9535ee2e5828f1af61f1a69cce170c063be468746079d4e38722f1c5870b12381a296c5e50bce177c301852d0c0e3bf469c8e171b2e346c2f184f91a1d365e0238ef28bc717942f38e691c4e181c77e85e30bc2165c2d085790062365c91187fb1006200443387df114e3e9c2708e0a9f4f047c263814109921adc35c81590df61cb49b04f67836a1d3c41c4e698c0e13dc77e46078a5a17942f386071c4e1c6c76e460986a20d84734811d0631181e303803f1b2e18162cb85a10c09181e2f285e70b2e16843018d0f1b2e13ec0208e270c0b181497284050c0e4d72302c5970b42181430494669e4f51641214e1d9c2e0a7c0318d509c0f39a496c8e069c17161c2c48e1d25b23b5a296c7870b06161c3c986031d9214b26e4c293048534e62c385890841346e2c385891a724b6468d4da38b0e162474192d91c1535762c385891ab9367e14f92b29b370104a484d978b0e162479347d38fa621726aac055285d343e6df83f11aaa364c6878d970b96343ca1f8daf0082101442988051092367a687cd0f0a1236ba6cbcdc91b4616146df8d551a2e36dc1fa83f11b26172c1188d971b36225c3e28d9f0f8f172c14787c69b3716146df8d551a2e36dc31e82cf1b35)) (q (ReplayFast.packedGroup 6 0x530c1a64ba9877e2ea2af2cc832bc70ef4aba44298bee10a2af0c4d50a912e9663d8ba529ca31daaefc3fd2a8e577607484889d231eac74855db860e087c10c8b1cabb30394038556b8f1a1e4426b956aabaf00cc91554838f56520a914c033245208faaeac06b2b055246a4883c3197d574e65e838916c957462ad854d1795573e77e940eab9b192416455cb8452033408655c98bee1082a0ac1f7282956562d39594985f0c1c61755c7860e2cfaae2c219043e2c941838b1cab870aac158838d2b0557060378faeab7f1e44adf4b4396862dcaadfc51d2ac60ffc6e64b43860e2d0aadecb63071232e2632c15902ae3192addcefd244156c6ada95b12b7328e4ad9c491144956c610f95b12b6656de2488971145a21f451e55b5928212444a255b392da0f0c51455b18f560fa442088bf280e1c0c36d89daab5f19b433785c32af20c9c9a455ad847a170c1959348ab5756a4293554d83ee5532ad4c7910a3a558c1ff92beab3b19fcacb959cab4f5394a92558dab1a32daad2c7ab0f5e32f2ad1cbbb2b430c1c5ca4c4199520c1c620559f8bde56762fc82aaab3731241838cbcab33174ca9f55978f321e343cb8785251e54fcacac5a90cfd562e2a4958aab2728cc2488a18ab231e343c885bf0d5e135c01555478b6a551aac1c7990f1a1e5c3c29582ab1f191c22b558d860e3112ac5c5770a0956263cc87972b0f02a40538210ab0b01a42125583a56209caa82d50510794ea60fa93a8ab030c7406f957f83fe0dc2a61d4c30a4d502ea058526a67f00a4013933f257d2f165e28bbd09322f42abecbc509222ef2abdc4cf0a4d55e627984df244555de3cf855925f555d61c4855b247d55ce1c494e4aae315c4a1e556f8ade50f2aa5c1f72a9555b61c4887ca3b34764a22556b8d821aba0c1c6b50305484e2a88187242555a61ff942d14ad559e43b8844aacb1b6c0ac9499a9321c0aab1c4cf0a3955860ac949eaabf02540218112a78f0f1c19293c6aabb15a40d0555b847208f41ba55598f223bf490d81671f5e1ab428e5557a402501aaaac3bd247d554e11c82a689b313643574def8b6616e433f487d82b21b6c10f87ab078649dc9aa884110ea22fc6f747338b024c84399887c849f085412783e8a97307dc2ca424f908221143f287ef2971060e36e81570f3e085441687cb113250149468183049d538e36a94e2a74b0c949d25551a89a20f2aa7c37106de058c137554d840e0452aa5c207022555261899534837704e40dd55478b7619fa978d2f125f555160c983c72a870c741da5541847208f41b754b9a97205e246bd44d0e5e0f04465875490fb21f446b53dba63e0f040c293daaa7f17bc3154dcd8cf23732a87c21d2a1d54f619283b4a413482470b5537871a54daa9dc8bf02ba54e635893fcaa6f0964a9855358f1a1e4426786c50d5d54ce2698540aa630c841b755298f0a1e441c995288d5b08f41ff86ad0b8554be1908370aa5b010c04a55298d7e1c920aec6e102ba1e343c88875105e54a2a95c23b04724e8aa94c50d279212ec18986aeaa4f1b6c38152dfa5be0a5ca0951ab9f4246ac21d919aaa4b12942498ca2987f31142498c3e8fe31fc40de55238db6318aa90c15926a9547e62984911891547624984a516bd4eae9d594449c0f04540728e06aa2b5454293551b851e09dc7ae551982ae545e1e1949e849f1cac127882aa343138428e4ea19d42469c21891a0aa2b133431952f5a65a4bd2a7cc559044253e2a89c29b05020a3484d544b9cc2512c155551180c60242a10c3932841543e03f94e6aa1b2b6c2498ad6aa172a5c2498a92aa13526438055078e5e4edaa82c6dd2899540e24b8c52aa03125c62754ff86ee0ac2a7ec16706e953ee26f8548a9f34eac7014bef82ae05645f754f784b20aa23e9c7d3010d53d6197834aa9e722cc70154f18856430aa77c31d069953160ab94c4a9db15bc3b954eb8452389aa74c313255d539e0ac850f244b48940be54e58aba0f0c91f54e38aea1dcaa70c38d069d537e1be9406a9bb0964a6dc38d0551143e0ac850ea9b30c7406f54d7863a037ca6ac1ff06e9534e0ab928c8a1f102c36d850ea9a304e4189834ca99f049c0b454cd8dba0e0c38154cb8212023404585af0b5a16a42d387990f2e1e4433f8273298e475c8f08371299304c410854c781d202a40568e2729021222a62c7b126a9530e272851ca98300cc6b4843500ae48a2a5fc7a91fe705f490487009fe3059c1b94f179e2e3fc421a8ff2a97b01041214415882a1feaa5dc01b012136d62f68db483cb08640e1c3c324ed07060c393bf27bd05fe0e081e3038505ee0bf81e502f552e60f481bca96f109407782f6a96b5234037867d1f5d52ce2838526a963149c26f851ca95f31a41bd8b64a95b065c8eb4299853252a613f909aa93f1eac9aa549b966a0dec5f95497852e09fc79c5355843e4d52a4ac0470121524e030851ca92332fc65b8bbb0aba48faa47c38d04e55236037826ea9133ce41418f4a9c3b3874603545980d65162a17c7ab043e50baa41c21f1d2152060368519084d51fe36e815724d551ee031806106e947968f28254a8b30d9c138544b80de1092a24c82f06bd50de1178210a72700449c9542fa80a512c1f4542989c218caa10c7850f221b3431387249e03040c7804e9187d23a444205415840e) (q (ReplayFast.packedGroup 6 0xe24adc487d8ce219bc336808b0cae2e8cab7943d00e628fc43e89d9142255e45e295ad01c6368a508ca1102b22d4a4ecca1302b2276243eca3f0ce219b4a1e866f0cae2e8cab7879110fa368caa580e32b6e319251fc671287a195c3c88a3f1b46552c07195b918cb556c5e2d579257e0cac8eb4a3fa87a21f627a84f305a253823f9c2dd0a3e1fcc1c4887d004a0b7470387f318ca02340458073287a55bc32b89d9147e368c5a99579257e0c9ca154b5392d6545c5134a3fa87a13d4279865705a22d4cad749d99452545c4b6487d8fe60e2401282dd1c0e1fcc3c687990f2e1e44a1e956f243219c42b1808b2b06152c0398a3f25da21f415486710cda50f42b184532ade13c40458faf18e656c421884372336118480c487d90fa1eac10f94e713b128fea1e85632ade195c5e24a2b821253249a449d98f1a197c11d823d13b228fc1dc86dd0e6627da43eca2b12de21f451d4c739b46038c32b943d2af257e48eb4bc5843e1eac27a84f30a9619c405d82d1069a08f4ad78bc529ce25d45258b4314812f164b88a3d145e2d0e1e181c08fe70b7428f802505ba195ca1e86711c0e0234045856309e62d0c5e28a25144631ac6248bbd194231946558cb3257e08542c080e102ba061c3f94b43a87a13d4279865706ee2d0c4f5834b2b5e4afc636c3272856368a5e2c02505ba381cab7867100e655f42488c7319aa055c3d283c326a92d76a8e8b5d16c50b7601282dd0ce219b43378bc497a310b41c04bc58cae149c5d1c38d2ab12c7e1be8b1e93ab0df449c42dd804a0b7433889d52a3a2d8a4eac02505ba19c44ea8b5d89222daa592c3c52749275601282dd0ce2547216ec0250f1a1e643cb87912432381c045958305ba0ddc15442dd9c0e009432b8659011619c47d7808d00e6197c5928b5d13aa552c5d185272b56008c16e4ba380e619c432f84a516b927567038073004a19c432c808b011a2c9432f865713aa2d765ae8bb918ce546465d4b5d8af608843d48b5d0dba055ca5f94012a4a1f8ca4f8b7b8e9a22625aecba329ca31b24eac671018a3ebc252852705bb27544bd897d05b9275633889d52b520b740a9951714c5275653083c313a92d4e11e834c964b195c32c86711f5e2f14adc8b5d164a552c3388b53092233325a9cb53004656aa5aec2150cae19643388faf018a0b3c5a980bb0cae196452e8bd1267e4d225a9c52705ba539453649d5a93e055c4f0849913a927ae1bd89ea96870dec4f44b259972124c65042dd82ca56a2012c63f2b320b7459280250e9703a494b42dd9c0e009406682290116560cacc878d07a20aa43a582d2804b381cacc863f1686009416e8b258cfe17e4a6d42dd85ba0a7c6784025968608b40128e070c7e5244af895472b8219fc91094cb16f22d145a98b6d0dba16040708b250cbe57143d58c8f07760f4c1e293d916f655445ae4c8f811a022c3c682d3191e48bc0a993b916ba0ef40c28db927b1532e01284a72b8d524604592aea4430ddcacb4b43804a2d0c5b984a516c92d0e0128b430962571a678d599035a08b4046808b0f2257c416e8c91018a532c9108dcc85bb08b431f87850cf203a4af88c910b2a031467882dc8a0301742804025804a381c04592af2be2565431f94a70c7e022c95795f10cfe551c116954b191d4abe11687852bea33be2b78594991f0234045878d05a64b1c91795fb0769009601280cd04521e341e882d32c06009406683d105a608a4703959901161e34ac182a90e97500cb0042dd8f321e5c3c883752bbe0842012d6092bfa381cacc863f011a022c039879105ba06b4acb82a90cf2560caff874b0cb60f4cac082d32b9a0094af985c28e970e243c8874b094a296c5e78cef281e57141e192772c0e527c41e8c8f03de07a40f895068e975244ad142ddac12381cafe80730cbe0ddc1c682dd07a61d2c52c8a5b179e31dcae2815702fa527c3f183bd105a323ca6994ad29d11d2e32f8e0700e657f4b048377071a0b743a584a52bca568a3a5c3d30e962e961e982d319224bb4afd92ae8e971e3406282cf19225094aef83b285bb1eac5d2815705ba2f3ca8b8cee85bb055c36e857b04425004a5f87e30fca20b444c888d280a4bec3a58bd718be527c16e81ab0fe55826afe960519794eae2ae93aaac0f0f1418e8816ac0b12946765603aa8a5806af493f8a807064ca0183b4abff02343c880c51922573aafec4ab094e5632afdc23d05860c8c8eb55f986620c8cae682d2abef176432e55f58c7e1e643cb810b02120b4432e8c910b5e17649a4812729920d32af9c6c306420d1aa64c7990f2e04b4a6452c78f321e5cae695e9258d52b60cd94aca7730b0c9dc55f1845a57be0748112abdb1ebc1f455eb86e20a7c1ba55e981665732af3d3b71079565eacb867f0bf20aa2aefc23d0262475aae0c5b70b7a19fa9ecc7ab07d133c6a4084890ac64912648c3fb2bbd2f466788c9117a24f643d29336a7b34f6467855bf89c61512acec76d09d60d32ab5c78d0f0a15a4a61c6d50ee5381e08887990f1a1e5c3c287912a9a530c338865724320ac415582392b8256ac116838d1c0d530e168878d059e4ea41db954d0c7e1e64ace95991c4e0aac1168527298608e433c863f0cb656fc1fd841d1b9a560cad6956b2691530e32e85ab0bb20aac15887912b860e3400d806f065e) (ReplayFast.packedGroup 6 0x383436193c7259a1dcc5848adc9c1b373470646d785b20f4439982d3047600945e291c518ba2b0c36b8b0f04564cfc5679281254e2b7410f83bf25e14cfe115873307a20b4c3c69602a54f009416c8c5d178a1ccc36b8b0f07a208ac56182d3047647145679281239e54742e983bf1df94a063c69403278e467c67846d795860f443c686d72a8a4a0456e8389077e48fc2a58b7b829e077a46fc5ab2a391b5e32f8acf07121b745bd42d991be00948e292a7004a2f1416c88df004a31741879551071a51e410e91c50f220e241828b9b18760f0c93b883d10664c7c36b831302724cfa9cdc83726bf157c3f781850782510299fd21b06e22e8c0a9857f01ed0b6601291c511be0b64953c791071a0f4caa0863f0cb655f4aad919e85b300945e288df1586009410f8c5d0f560e34a3c8a8f254e2a6455f8add071249dc41a82d8a54f009462e8a8d071200941c6947918ba1e4499f42d9830a1cbc32f8791263e4dbc18982d924360dc45d181530afe1b6c93546d78f220e34aa0931f06260dbc1a582610dae1b14953533fa39e1cbc547821f0f5649dc420883d107e1f9441988b3263e0c4c3a983710d62054c9cd834aa3b320b4419940505ae4dba66ad1d926dd237e01288df077631b65e2821f18ba4bc456748df99aa55fc0128c5d178a2b3c46f84af043a55441828b9b07864bc246fc73305a608ec0128c5d267e1a145e2821f0f562b3c0ab8383238a237ca03919f118622ec3f3882d02f2534c09c831318660c1c636533f804a2a6466a8bc5043e317456792f1078655fc56152f18dba0e0c74886031dfb055c1c1935e99ab566467883770e660b4c11d802518ba2c3c5e28227159e1ea446f8685095a2c3c8e28cd51532196caba8493077a2bdc56e8c731b9930ce361834c959f30cc5674c738f1a1e1436187730f220c94ace86ae8e674cfcaa3919b0e652d261828b488e670094639954718b61ccc06380cf1c0e0e349784733804a4cfc39986570ce219bc77e4c8f8f562bd45898acd15b6087c2c086dd077e513441e93d898b7247c18289c08e670094639954718b64cfc3368671249619bc703878d0cbe0aacac195d500ce544416882cf0cb2195c9f7873323ea512c64747338f562bd45898acd160e1ccc56d5223a83e4ff425d86b12445316e62d8b108e671b742a98732aa030c14a804a8f877e0f0c547533faa8e1e140128c73161e08ac2ca81d503a6071c9938e070456471406380cf0f1a4bc4167951d0bb20e349f785a70b560d34974832f0556006c91048df82ae237ca03824911864cfc155535fa85e4d7ca4f557f8f1a1e14a61c56f298555f61c694db04c2170caadc3212a1955461828c5eaa8f00947038a111b4a570aa8ec63f0cb954661e283b6aa2f124c57d55118f321e343cb81950a8e07341084c7398e619c42c580251c2154363628346aa0f162c249950d077e2bea77ed22126f2007403095aa85db0acc1764c73895a381c6398025238a3bf406780c725e1540e31f94cb8cb6170a978c1ad0f22573c6784efd98e600945e294cb0b16381c117879119e23bf40d691c52b8634fc021802b2b12054c3d4838925e133c615882a900c6560a639ccf1071a31ca940c4b118ad36e6459875098e7540c1bb8025178a0884a6591c50f5215ec3c687850cbe2b3c1e886dd18e636e41838b7b09262bdc33a8679059e196c9f785c315ba1b0c3b992cd1613152c9408b0896f708843d4857b158655dc2ac83a511122dec91f550399e2540a619c30f1865540e1c680251c0e532c1bb8bc50f522b3c0ab92f18442284463995c3060e01cc54c94010ab64bc266accd5157d53d6a64802a9393272449352e98f321e5caea92e904e553a615480432a212e761828b9c98cb009462e867118c931861828c60a997009462e86710b164fa2546c307151952e63c895410f0a0dc4abc94b8a97f124457d5491878a53d2a3cc78d0f220f149dcc31d2afe0ed29ccc6dd06fa3a4299fc7e7273148be0a981572a5e2b42592c187030a2c92910c043012133c625989d8959f33c45674b3b860a2cea8dfd1bf071251e28dfca8706f62b428cdc571275d272618289c898cb0c14a8141d18f564f640e88c64a03307d42ca4f339236247c95f4e078d1256626e5c305136d36e6183892098670c146194cf1860e2aca66acac3060e539454c4c7389562afa561cac3060e2c5a592cadf164a2c2a4ecc30f13b131b655f8a8d15662b0caed86dd07863a4262bcc6d15d52e8e5d18cd515752c3e62b8b0e97470c145d14c57861e31ca5d1c30f18ad2c3e5d18b0e99ab0c1c5804c8f860a311262dc30518b52d1e1828b4698e70c1462c4c6d860e2ada62ecc6d237e0c1462e4c6da37e2c525e2cbc5061e0c1c53a4c658e06501c36d8aca978b2a141828b4497470c1c55e4b53802a008c0684a3f988a0c145744a2b8c1a2b02508c00f1b9527661828c4685bb1a4c799402585ba00947038a11019a276404586711f5e195caa595a8942355c429349d98476250e1e882d290fb0f440a381d68fe7564c24984a5141d0b763f980250ce2250c70380250ce20b743f995b5287a023432b822d011655e495f8c6d145655e23f9c02505ba195ca1e8e070ce21e443f9887d06ee55045088da301c62762508c7910fe6381c01282dd10fa0ddcaa08671287a195c06289d9978a))))) (q (q (q (ReplayFast.packedGroup 6 0x196c1e98025192218fcacc91e3175a01cc5d8884319e206b4706484396460ddc1c688431152471c5ec484386ee196c1e98843115312ac1bb9239167a1b545d348439646197c5ec87af07da21044218b3d0fca20bc45486870c1a285c6338b631b9a055ca6986c329a205d25eccced18ee2dcc3d5815726a52ec604583d3045a4abc169954b174a4b1a5d6c7912b860aac9d4954d2b3e007412f806f25d2170c11695630a4d2e9e1bb8b230f1a1e145d3854b0ee60cf45918ba70a96141429384cd2ba12e9e3d58f06973b1e143c8839316912e6621c911a926f0e241be89368d0f1ebc3434b978f0a1e445a4c6c90e492d1e1c695411cf12d061c6954102ce3fc4a978e6e967b2d0459e84ab0ab62f525a0c845247a4b4459ecced094e32e259dcb3b08d2117c8c34b3ba31e11748c44b23844e087c10c8b22964f2c9c1df83c317592c9e64983bd17a52c962688526963b0af4584c19307960eda2b9c5530ae51fc639781850fe12b5e1e982bd064a4b0a568c0bb05a51fc63f88756959b2e9c1bd8b26959753241974ac9865e0d32562c3d30f1a1e4401595030d860c9c1a6812b0d5d2aee6ae8c7895730664af045018bda14024f5c0c5019619dc9a483272b21255e4f58956924b24941df83c3176124965ec83bd192d2426a48834e920b5654a8e40af8f321e5c32482c92bd202bc1084733861e55421e7c5ab065d0b6610d923b26dd060e0c183cf23360b622b9c7a5077e4c8498d9444879f2b3416c8671004a0f3c9668a82879f0b6432b8659030619c4337866d0e6600943c6865f07a20b4c36b91f727d20e241e78b131e664f1c56d8c8f077e0e348b5846120110f3e1c4878d2a2e0f3c2e193c72a0e156491f43cf8926244a0c1c1830cb20b620c1c57303060f3c1828b1c879f009439982d9079e060c32b890512120eec2b98b49124a1cbc3388abb01b616045a3879f0f22085c0c28ab9071a2b4255ccb49124a1cbc3388abb0b021e7c32f8ab9289a1b7459d4ab996921e7c55c4ac18abe1d5a55dc305168124961828b3c92130b4c34495cd00324a9a482c6710cde0f1436b86891592005c1fc801f12820244a254573804a060c5388a890786382c54382d90ae619c453e85810f3e29d447888f30cde19b432f87910cae0e34a3c85c32a5e556453c815314fe061439795228ae7009416c867114fa1604543879f11e223cc32f8a77237e1b749ec883d113251343968a79150219bc336878d0cae0f142b9418383060f3c16c8905173a0e241828671172e2e54a87851f1731241601282d903062a4433884911525060e0c18925079e0b64399890912092ae62af89c991961d5a484c2150ce20e2418283c324ee210441e883f11662724484849713712726338849713752426419879f0cae24241e289c90cde19b42e188bf10ea147c61c92232a760c8461649098ce20b4c1598ac926de125c61b4905860a19c424b8c548daf08ec1694183804a0b64492865718c20f0c10a83cf0cde19b43998791071249dc41e8ab90b02060c1e28abb18a62c242e186d7071a2b0236bc215071249dc41e88330f3e009432f86d715962b1236bc21525e1060e012873305b2249432b8c6107862ae42c08215071249dc41f88b3107a20cc3cf866f0cda197c169868904760acc9b786d7157624144848ab51216157c2e1957d0eb61a3c0c18ac48daf1ccc169823b05b20094492865718c20f0c10a83cf0dae2b249788902959319bc336878d0f0a170c19283b503ea55e42ca4ab9842a0e2493b883f116620f44198841117e21d43cf8671157224444898b25078a2b5c8ec931f15920c4c1c6921b24462bc2630c2d9004a19c4a5f8aee9597513498f86db062654d45654c53847223f4483868923b2536c4804b09842a23fc48581850e5e47645848902957716043cf82150cbe038447f88fd156a0e2493b92bf0e5e20f444c88330db64c7caa48aba964b19c448989110f1a0b4c32b82b3257e4dbc2af8ad727be4e945794ac1864252e2492cc65004a0b643388c530b02318410a879115821e941e180e1124a0ddc8df947915be06143978ad1a76e232c4e4c55f2889249601282d90ce2314c56080e118c20f0c3d289250b02272410a83e9108a195c95f82150f1a1e4459281f302ae48bc1c68ad098a72be41828c5298c3318458c4efd80ba095a1e7c3cf159b2b3416c4b09871a4eda566c671095a540255ec3c30383157c0e04573a74a170a1e7c57305b219c4012865f0f222b341e78a83157a2c4c54b8adb15ea382c1c48a8f191e0614397858101c249dc1c695e6879f2b342b982d90ce200943c887a9044e2c245388a7514f22a2453e8a8f01c21cbc0c2855d0af60f3ca724b09aa2e0e245844acd8ae60b6433880250d121b5c8df9281159a2a0c5898a9707863bf2966c49314f94a06a8b8b09a9ca542a36bc38d28f115ce01282d90ce24fa21e7d2fb06ee46fc9db888885b31ccc01282d90dae2c241eb84ad161e08ac1e7857303ba57a41694b0985b22c241158025238a1ccc1e8933f05a618fc11d928105920064a8e85d3254f4e4cae14b09804a2c3c25686d7804a0b645e291c518ba1ccc1e882d304761b5c32d8e0d159e2c24587822b079e15ccaf481dc9c1b1e643c687970f0a0e34af99503233e4ac4a6d4b09844215ec3d591c50f1a1e1432f86dd0956) (ReplayFast.packedGroup 6 0x47ee1fe91fa88ef160423b482b846e20aa1d2c79f074934b62c48d2ca7d30194a4943d587a60f5436a88a8a1cf481c4674c6ba1ce09e48564beb97d60e1c63553c98bf252d2635c37918d5481e90383730086552a9e3c6890bdd4ede65b8cb10aa22eea9d2c7710eda0d3a799c27d21b522a63c6878511513246009801b01290f5632c83d498e711a422f9140987f191c2294b3d980e12ac6024ac595ae19da421c015003a02523f6c0651f5d1a1e22e913687ab1b541ea465f9e660c341808c4687ab0f4cabf80250fda1e343c283d30ee62b148c793f7108618fc1bb80730f22196c1ea84f516460d3411e83130cbe2e5c16982c929ae31cc1ca8dcd0a4230fa32fc0250fda0ddc3c6878507a61dcc2a583d50c7e4fdcab584590cbe13d41a6865b158a3244665823d0fda009433c95dd1b9a514c19085210729197e591865f1e1232dc6028b9d0d0e2ec433c95dd0c1e2cf42909452a6b7129c6104ac581ce210c6d18ac4a65f10ac21b918c958b19f43c6878507a61dcc2a5884306ee4cbc16982bd158a332e25384a50922332a9a9c5db28ad4c860be930b07c9488e2fb847f26f1463e031918e97872f0c911485590aa22d27ecc45d1fb14b3693c918ea58f4b1c89e420b9c3a12ac10548438fda1e140858cef10854b1e852827d21b9210e3f6802500860254030806500c6042c2f7810906ee01cc3c687850daa4b1c1c783d3019a0b3c3b9884309e22c8c977854b0ad20c4c2908c97259a30fe61f932118b2129c24c933f86023142990d2a317e6055c0be87e3105a4f2460a84b1182d30fe7998301187d4b365d38f0917394b1e3c8839529ae1b543cc878d0f2e1e14108958906ea04c41988773038e5572421c78d0f0a210c1a64b75870e2dd263ecc7d092a320a911cbb3092a2eea886c22d24d131e61bc838718f13ece7d99223052a09ec88652af8bf209b28ecc2bd2a311a1e3438bb098b30c041868c589eef47647bb4beb98120df45f552a798120e2459752a3966a0c1c5954bf397b60c1c5f948ad866a0dd2343c8ad0d0d043e073810ea5032fc41be8c229bfb087c6fe48138732204a7d9cf5b1e9209f47d947ed8fda0442924cfdf04f63faa78acf1504fa3c8a917cfdf05123f32911d0d1051242628ecd5132a3652226a3cd470ba201049ad51c784c60e527aecf5d072943562e690d4a3430a349145189a1960a2484b4f4f85223d3a5aac11f16a9426e1a78f5d86c20d3279cd09b1eba3d2c79c82871e7d3d768c4829304f23d728c4d1891f11426e8d0829d050a0a4484d51a1a342424414490b8a3430a5413d90f4a31f17e4137518984fa3d4288dc03524c5424e92485cf0ba245227bbd11b1eee424c79e511ba2364a8c847511b852a09ec87350f99eee0a4c79e5093852a09f47a74f598d221ae27a9cf591f2a3d0413e8f529eb33d6485e828921253d6613d829521f139be7ac8e6f1ed93d66737842b1edd39be2198439227d1fb632c87ec9c1b30042498c048fdb00942f783d30fd917be2f78c8f8ba618b25fdcbfd077a2e325f1cc21060e2f8a5cbcb97061a0c044e24b97934e0c1c4c649eb8c66149a3f6d57f0c7e009405d878d0f0a4ea436a83d50ee6152c32d82cf284a47d43f68e6f1cc227ac88d8b9d1c1a1ec461c80bc93d7196c8fa80250c7e0b3c7378e61275250942a583d50daa54ac9d187f313d6098c9568ac5973a383491f83bd01791fb632d91f5059e4ea4a1280c501961e343c286d50ee6152cab58d1707aa5534abf863f004a02ec33e8679192e3244a5a8ac5172e0e3c1bb84f50a420d3411e85c30fda3d646328c8f094a2fea3f6d1871e12329c6338b5102ba1fb28c3d187086e10f47b651879eee10e48a34ac58cf252d43c89187047a2b1420e8526a30f0d1c8a6c375072939be2fb94b51cdd446e649958c9f3f55349d481151c4e56127b0cf611eee3dbc2168f6c9ec3506c21a843b227d3d667998c8faa26323a799cbdf060e301a783c45d215139e66038495180139be9d1867e98730ef461c4e0da38e320a5fdcb8b077a2fea6cacd5d142e12ac50e4d5d894a129c52c4cf1872a0cc4a7e4c978cea4914aee4c938956124c64f4c8f991e324c13e8f4708ba3d0a649cf5908ba3d52647cf9f08ba3eb25cccb991ec210dc7b24b99887a2e62632cc651f2a10dc7c54c65887a10e48c54c61847a53d262ac03f24c5314e896912f085e3da25d3cba7228e10ac8a64bc3894e12445e14c39830a363a61bd1a10a4d2c7e21b843122dd2b3658f8acc97b31b6c7484b1f87122c7a5d6c4ab19792e768e38cb696a32ee46ca8c809577357455d838916a1275610f82191641255e4ea89569143061c2a88d96804b2eb401280e707a60b4c1788b9d071a22840894bb18f5e0fb25cec025175a0f4c16982bf057a54ac33d86730222022c0468ac5005216fc1978b9d054a56643648346973b00945d683d305a654ac33d82bf0cfa039c088808d01162b141ff93790f222e746d1954b1a3927561c489d4975b00943c2878d175a0f4c16793a3053e1b544544bad804a19f4a95867b24da4d5c06282cf2746096c3f98ac4804b196401243d587aa1e343c294e2974f10c421b913e974b31dc1bd8b72804b18fc01283d5252e0334071811105a62e9416440258f1a1e1401283930d920f4c454c34f108713d43b94025a6ae)) (q (ReplayFast.packedGroup 6 0x1adc13a860f012e221607a84b88c0b019426286910afa15fc02280910c0a2214265460581ea16042bd886910c21812442d2bd04ea000c73b8dfe88f310dc2188125087a21947578d3100ca0fec26284791d76137c27294710a223b046d685ff0bee384c2b0c5b7024a13142be857b1bbe00f413e8245100a221445288b71a821a4c73281351a961584236845f034635b475a8da52a5a02b48eb4d4b8bbe16c42e387490d66197434086169a8316c42e386030d721adc3a486f70cba55ac29344799bbe130c43388af10de201434885c708f236b46a592bc90cb478c8fa94571a12013443241258bb60492432c4e11a81218e2888efa88f300f423c4125898a04946c685d31d8e377c4328d6d1c8a16042bd86851dc204044314d1385a23a62432cddf10ca34c42e98ec71b1a1714722828f04821fec3e184131b8e3aba432cd8d10ca33e60818e4490cb174c7638ddf1ad2200c43285810af6181625c86851c8904962628e25024a36342348df7008218146bd8e54824b11ac7558e25098a36342e28d591d9a3a4c261802d006a00fc4348823082611742d785ad0b5215e467c8d131b2237946f5806503a602b4925802b024a3532766ceab1ab216a46f8947308ba37aa755c4c51b1a1714a3b4e25898a36347124d1b823a0d4c68d4e258b8a3aac0208e9308d23892755c5d31bf53896235845d1c493a4e20292ff098538962d485d31b0e3c1477794731dfd130e2be857f0d22130a6c6c5a90b4e174c7128439086e10ac6a48edf26f252040328e931a0611ac234845d1b0e3c147778d8d0a6e4912749d22108d6361a73bce23048938962e98ec708623abc21e8d311b8e35b42d394530a223aec3488e451bfe21bc4028ee11bbd37fe2be857f098511e623c82449b8f169ca29937900ca33fc2d785ad1b8e488407480c3045249526e3c0430b4e4de4032948119fe16bc2d685a90af2371c7608da502163634ac3802b0332117c9228eb49b8f010c2d3945326f20194a408cff0b5e16b42d4857d0af215ec6a68da501d2042c6c6885b1c8a561c33886850056066428f8ce29b1b042c7134d4d8086491424080ad0a6e084408580d09a9709d41204d059a963892409c0ad0055131626288131cee3b3421b85d31e1d204e4098e771d99204e2628d050af210e421b842b08d611a422e8d4d1e1e3b8c6c68f0b1dea17cc9f9847f28a6190c68b85170a6a1e6c90c87670cb913164098dc70afa15fc73b8ecd007e11ac234845d1b1a3c2c77a864328e63c0c08f84c510d6213c6ff84049cef176c8fa84f11b1a11b47854e5d814e02b442d44138b0215fc2094e3985264d726ffc5d11bfd38962be857f023e1312095c12b0055204eae18dff0ba23a4c6a695c510263b8c02b846b08d211746c68f0b1dea397402481d3015a0a3491548139bfe3a4c6a695c71c4a01bc1fd823900821744235846908ba36347858ef5009202b468b802b0a620b4416781291e063aac71c88131ced3a4e749846b1b193a4e72e80451a0a15e4ae68f0f2ba210ac77192bd07f601949f985f32902514c15182a5012203a47f88e2523e23a4c08594c7246e049c1088e3923ae577c16b89af06a639daae8cd471bfd57360228dff008217442c0857b051e10dc342846908ba3c2c77a81d3015a034407a824310c712e443187feab8f39742e895c502062cdaae2c4392b8713e4766469d8d3a0c62277c5d109dd00be0178086a45700cc06880f5245557061ed86e90f354d2e329934aab7319cca684d99816e36627b2c06f1ec956de311861d0b8556d60748785091949d63de86710b2a07e424651c3a38609ca7b2c5ff08493c8e7a58fad1e463d942e78039046a49d490e55b1830a4dbc9ded3bd288151762e7945cab5f03bc13846a58d521a943cd55ab8dd61e6c354851cab53176c8f1559f9b4247dcacec0eb23dd566695085f32b0a01bc90255978bea09c234fc6a10d3e1e6aacac2a125812c160a3814d25a92b6658283bf15b14c0e070930291430f0c4504f33a6220b3c79946e58ba618aa371c6e50dc6170aac9c3bb069d532e32a94caab13081c246557d8ce255ae3de868ca6174c2c5d855638c520ac2aaec02308b1359e6b3846b1cf5556e0ec95598176093228dc51b00da109a740c5cd11021a4c7404f3381ce368a5f2d53717ca0c145564c6b9e6631ac1498287211d554621095c92a9317ec3cd5547a51e18aaa9dd5110c61315e2fa82a693b3276462b5537861e0c1c54e552f82b60bf433e95c8aa47511c01592d500c60bf2a8dcaaf061e309a87ac277051643d2a8bc23905fd46de00a801d012546c611183ea8a5746c48dc852b236d544e3c88372aa230a9c2fa862aaa1716ccac25507869e0d14351832eaa07024c02f806509193cce89a8f33214501a6213806910b554060fc8201019a4e1c43e814d285553d63258452a9c7092c86e54d78c46187439b54d38c3e189439b54d18c5253263dc868ca97f17cc31654b9846209ec02a94b59c3e08fa989cb7d060e2e325c0c3bf17013ffe9898ffea927176c32e549197f20ef45c1540d816e5214a06802a97af0efc5eb4c5985e2463a5f1cc5917c5523665d83c317712c7e58f9177085645eaa44c30717cd33be3db8ceea8971bb4a97541b8dda54daa03c38329a546b637591ac9fe31bcc7f853fd8bfe523226dc16109b5) (q (ReplayFast.packedGroup 6 0x181609287490c0933ce2bf857b099600d42c08cc5194e33cc42d80e909522bfa679c57f0af61604662867119e52c3e777845d1d8d132e28f8035161e158c2be857f194a15fc2be85811986129c2548cd909962bf2587c51f0afa15fc5878ca5094e12a466c943d15f92c3e01a8b0f278a36ea587c51f19f12216243885b0a22106c100854910c71cf43a085c28c0b19c4a8e45318ce2216a01ac5310a3e00d400186051e0a22143028003024a34dc01a80030c0a11b478246058a6200d409284c50af215ec302846908da218c05692f919fe345c6d08d050a22144c29d93eb24320b448fd8e4501d22c3a682cebb0986219c4578ddf1a2621be2e7874f1eb1218e6b691e3005a13846ac8d7d0b9e356c2614605806a131430284f91b7a13846fb8d051df5181601a84c51d8211ac6c0886f098a173401a853110c63b6c215860490df130c43788051bee01044554cab9c66388416b8e54910b11a476345319a1215f42bd857f110a335c2268a43006a0ff40018125194e14c42548aff1956170c2f98f0508d211b47638d37a3ea361a655c5b32486514c9d448859a12000c3be81e70eee15fc442852519562d841c4870319ea2314039884707da040c99a8ae4910b000c684803507fa04943be857d03ce15fc25384a91a6e1654a1d81f504562c0457e891514fe490c54a852524ea11342e18b030be60e247828885036a3a4269bc57d0afe1ef43db8cd9089a1972684c03519f316042bf8c990afe15ec2c08cc5094e12a4663943d15e122163be81e703e21ddca4c48239dbe10ac7634515810614522b0c0e9091914561c58cf4806b14542c0857d0afe00d429885631986329425384a919b24bcc57e45318b0215fc2bd8cc5194e129c2548cdd25e62bfa01ac51507fa16042bf857b0ac214c429a88850ac63314653847f006a208c679c4a719b9208e2bf857b148604942bc85270dc635c201ac003098a1e2467184f128a633fc411803519e5338e2bc85f30bf6340c3cd48858b62113421045618a2a15f42bf8ca509522bf4321857f0afa160466184810af6335c9228da28a2b0ff400181250afa15e42bd86430ac2145467c845308b2004401180b123c63b1c67f88611a1212344428591195e129c2548ce3160e08a490c875f0aed34262be85790af61e143c686712a8e148c6578d01894e338a67cc56110cb190c67b45158ac2190c432851519ef02d422c48658af615842c8857d03f2160466481f709be21a42468caf0872106c28b864307fa000c092852110ca2dc4672862f19ea0e0c5a08c7499eb1df40f381f10eee482a434c79108fe147228ac5610c86114c43485110a2a08343cc848c8a2b21a428a86430af2084405892d890d313d443448858a3212041084869898a1584321886890d716042be857b0a3e3322434d24508b202c4435846b0b9a15e46a98cf5007e08447498519085635ca432c00308d649146c345618a3e158242cc4391a91208e2e68d0119e610e4749456190d2049432188590a6a0ff427a856b0ad2208c432856119ee15e42358d532432145c43092f316a51586432864310b2131443484f50ad21584411856b0b9a100429a803f1d2611ac2158439110a4bcc6b98da51a6d221612685170af24862432c4c50ac215ac27a88690006190c42c85cd0af2340c6e1803f1d2611ac21584391b0e3b7c6a485191a99208e092865c8ac315ac290886910b214dc29a85310c860ff400181251dfe22142b0862b2a7e17cc411456187fa221468085790ac203d443248858af6145c4308ed50856285a432c67110ca208a2b0cd010ac121ae2358d7c90d30494001864310b214d41fe857908ae492c011846b1b0e33d443092190ad2197242ecd5d142d216629a864307fa000c09285810af215ec28f84f11d8e33fc42c8a31193a218490c8cca90b315a432181250cba04941fe8643000614dc28f84f11d8e15ec42e8a1710c233fc2b585210af219c442c882301ea219628c8481286d21862f886eb0b8521762b48643024a12a432e88598a6a147c2788cff00063b1c32183fd024a1586345856090475624a5845618ce215e42bd928f0f361bac28b85c325e6246a25cc0652441012e2be857f1949000e025800288f3190432185408827190c2e1404b824a131402591e3008e13c42708d451bee3bec6b48e230985012e09291e3098a012c20984c308da13846be441380960494432886f100a35a42368d58800711e400184c50b8e11742b0846b08d2104c05684b90c0b1814a3b8df68c0b190ca3994771be112e62e385810af63a4c261802d008200fc4348df71ba6364443081d30d0a221406844138b8e16042bd8d8109be35f474984c3005a00d44348d09104621846b184130d0a35cc25c80651c1115866a38dea899719c4245400388f2377c0018d311ad2377c14a8033098a171c3fd88030ffa1f0c3e887c508263abc2658ebb0a22056c70985e700aa186425780868997200c3e887fb10ce15f42bf86910996002467c80868007377c23c84c500063aec1ff84e51b5a18143fd87c308263abc03294710a2217fc2fb84df1c2615847604605807a171c121828f1c89000e26285c70afa15fc3488d411b5a1814757841310ba2164402886b0996000c0918dc91cca0ccc73e4d418d22171c2c0857b007a130c437886910ce201443088af0486) (ReplayFast.packedGroup 6 0x3baa365c5cf1e4e3d6235ec5db28d5166604e85978d7a16642cb91e505711af612184150ff6167c40782b8882b105412146a18aba086c9e94605832a08ac2b381da8bbb1b2c35e85c28af30f7433d879a83bb08a406681dc8a274afc346404b84364942001c57f0afa1604025800310d6330a241d501252d07c619c921a833b17cc21040038006067428f804b19f106762b18002833306740cc41e78086204a001c579090615fc2bd85810096331400186b10efa079c0f88777193a3d94289851109e614845b58ccd0bba21640398ff306ee0e0c7f88c708bbb16042be857b199250b47b28c9d146628c49f985f310c618ac2a285412752566457a8c4f290a01fc68f8d1905ae348a2bcc57b0096160464e857f198a000c358877d03ce07c43bb8b6b0af2333427b8e151a62350463845798af6012c2c0857f0a423312289c4f70005132e288942c89874efc3aa4483800617542ee85a7009616042bd8c9d10464de442c404b8006012c38985790a26130c3c287810f061ac43bd81e70eee15ec27184f3090650b42a2922707fa11340ff82010bb21d9459386051a6e170c11c823d14ba29844bd8375126e157c26546058af615e459380030afe2f1c54a8ce08af3144c02580030f7a1edc2c793c5089a57da289c5130af2181428f8d588c0b15ec2be85130af20e245b845798afa15ec2bc8caf0a261a842bc804b00061ac43bd857d03e21ddc2bd8d010f6a181467346a180061ac43be87770e0118163c088bb117a20b4459875307760f0c1df8bc919164744aa28313251a31d22bcc04b0afa15fc3de851f1949144e289804b000615f42bd871319c9144e02587bb0afa1ef465944ed87122d3a265c75526ca4f62261c6c50005120e2438d0510b507b6302848c8097012c2798002809707b402580030afa15ec2418a4d0996130c20d86c50825130e00186c50096120c2be857b09da29345278dcd09861232276c0030afa15ec2ee85d5104632ba265c0030d8a012c2418d130af615f45268a4f1b9a15ec241804b0afa2ae465744c3910a32ba241c1ed0906130c28884c4890707b402584cb0402120c6a4878b0a261512265c1ed0096000c2bd8d3709961a8439c84ed047608e442e8a1714c24c444df929712f6157c65544ed8826000a265c1ed0af213342a281ff040621a43cd8517091907b602580030afa15e42bf857b19ae291452181ed0996338436087390da237349e1844d0b862b6424685fb19c6329c3cd843709da33fa56cc57b0afe012c00184cb19c215f466b81ed0e720804adf44cb83da012c2bd857f0afa335c56c8bc7032a053c26583d103b5132e2bd857f0452132a56cc00303da012c1e18a95952a157c7524a9586720d0c19f857f0af61b3c66f855f1b7a3a346fb8e7107120e1ca21803d023a49fa0f6c04b0af615fc2be8cd70ad215ac6708bc70786000c025857b0afe15f466b85690ad62a543628bc719c213f42a58a430d621dec0f681e70eee1d5446987ef288206fc57f846b08c24bcc92c8eb50be6104a54ac04b0afe15ec66e404b800613cc28f943b00061ac43be857d03ce07c43bb857f152a2bf45b7804b0a4a01fc5818cda952b16540fa943b152a2b62581c3891fe52b6600186b10efa079c0f887770afe29fc29284e315ca2c0c04c942d07122b646744a958b2a07d4a1d822b152a02fc254800303ce1ddc2bf84e3013250b4656941d18fd2a562bf8a9509522ed2652cca519b135662be857f07122dba652c4a7194933766ac8cdc9ab7067c3a283b49ab3129c6534d538be6514a698c43908663aba42ccd3110b23b1a6a5cae9095e32da6a4c0e9041a081c2bc879b1a920fec20d857b142e344c4314d498a3a14ec2434d31886e10f46984d4598462ccc5f88d4187063fca674cff3087a520a659cce9196534de33c841b0919208e411843708623aba674c4a719d12d3e1be8b4e88270ff42ec84129a2717640014d0990c61e6c42d86eb089a170a0ccc1990055341610084810a9133d6114926899e74d9c1f44ccfaaba170a587d45702212ae642d888581d212a458347f1890e12243c88605840e147228ac2010a91132e57f84a9194d131624384890f1a4ed2261c5410a861e349e04125833e4d3a01ac3c10fe1000e26580350b0215fc2bd84c3098a000c6628ccf099a15a46ea400399e61484092803509961314261857b27f6000c42d848704020fec2a188850ad22982001c4c509964fec01a8003024a15e43c2878d0f3219c42a0954709e22c3a262c4cb006a000c09285810afa15e42bf857b19ae33248f98521195e2dc467285150c0a306c42d87850f1a1e6433881832a8e3962261c4cb006a000c09285810afa15ec67984c3199232bc2908b7119ca145460d86050912144426246058af615f42c08cc901d22c1c03f838919e913162bd857d149a16046648a4f0eee122442d85170f1a19d46e68b410d5e31d418994cd2402501a261c125006a132c6798003098a16042bd8605146232745198521099a2dac66685150d6a2ae42a1854103fe06740cc878b10c6147420f85f300563bfc6fd802d0986388c1214ab98af6132c2c080030a4233345b58515181e13345198a31006a04942788ccb23922c3c30f88630a922ae40ce91d7275118160928035099633cc2bd860510b6121c07483fb110a285e50b84a91235)))) (q (q (ReplayFast.packedGroup 6 0x347e4118d198be64b125a4c7b316911b9e2fd86e728a50a6668c82991a3d35069fb84568a6714cc3a34d37850635042328d099a1209dc69b4d099fd60a3c7e64c5188de119477448238a1601941fd88230f7236f434691dd0be64fcca2980e919d2190ca9693f71086044c0fd8d0908b1208e4118c5101d20194952850b012a54b49fb8047022607ec6b5871b0e421c3c29084270b6217dc42d879b08b233846e1c53b0a0935ae628874b00ca54b4af88b2317c60254023865f27fa370c29092a30cbe4ff403280730812109c6b585fb240e2fcc37084b12935370e1418d191a3e10dca544c519c56148c6284dbd8ce21fb2628cbe30cbe12642588c51060238726ddc55d03860f0ca79883e9b5b18fc320879a9b57055c1c19400931723e4182898a91b7169c46d4d7d861a35f26cdc30b162d30b615e8c2c9b2319dc2e1864523dd36361e881de9b03360459a4c95867a0b4a5ebc63f0c8a4c5a5d7cbd7175e0f0c64a4bd7877a2f5a6c1d3cd2b1e360a6c3ca99060a2e6a370c6e102b248949a24d83a3ee0be26c0c30b150935f6539830f166935cea4283c52819114607684509ae3546c186830b162935b69e691f69ad7305c1838be09ac71e3417c4d598f8e4e2c7704d57a5c61ae26a4c7b90a250a0e6a490950506430a6a4c28f04ee43f26a0cd41051e09dc8824d41a1960a0c84b4ce38b72338a69bc2831fbd2afe186830106162afa698c0e901c6115a697c45d22fd348e349831a9a3f346484882832171346614790f49a2719cc0c141a7834e046c0a14d118f061e44346445188a2216a682c5d11b3534063b695f699ff05649129432885319c42144cf981ce0bf2674c0e90a61339637994fc99c70b0490144c180ae0fdc3e187c109825192670c64b0a6a116266fc6230dc533766cc930508a9336e2d985ab0c553366138929f00ce47ba666c0db0b02210442287e50fb207cc0ba8cc9834a041a662c3bd2631330e0c283c1037d32ce338841d091932be1bd9396995b0a54a604cab861a0c3c55844fd89fa076a653c2d71e6132962c39390991716cc2d5862e98ff02ec9b04c758d4e0cba627c5ab0cb92b1632d8ac4985b0f141694bc7878251125dac3bf28892de61518e0705f92dc61e292728b37047c26e859b1be904ae022812a96df055c3fa4b6b87a654725a7cb4f16e612545b54b4f89263a72596c0891a220a046e84b0383fe0ed257fc7a5030e155c6c74afd8dda2bd6190837495b31cfca9e4ab98f42511255ad2af253e1a32559c27904f63da254acf4f21b505ee0bd8a2b843e4e9a0eec3d103b91a76091869c942f118423590c09177190c22c477b86021dea442d18b08624612435c6210c4e170a434c78b07690ade15b8d5690bb533c10848499092402c22e900c909311ac2309170902716dc2d7862a902317442e591768fab172486a40c1807248743ea80c08faf0e145bc46178b7a16bc32e45e98b7616b432e45978b6216a431544eb8476545a18ac3dd0f7a19cc3cd42b58dd20dc2128c5d7260106de3d581592412549a07fc19103ad026e07f8e4307b20f7412888130c8a0b3c1648d6b056a377401c8813011209dc11f87fb100620143ef87d7062a398c2cb85e9036e3afc08b83dd07b2521475983f5068213ac7658eb90b9e1a4c091809b0d3917a66ee803907ba0f6440994851d66027c06080f501f64e4c697459787ba0f6440994851d66027c6d581b1060a030218ac3d907b651b41998eb91bd236aa15ace43294603fa128ce431bba03fc1ec83dd056a38b4a428645059e3acc1648d6b07ea027c18a825129450c5601c808904ee0eec1ec81fb07ba36ac95d81b1047e2e4c1df85e9173e0c3c32c8b9a84a335ac01c8e43011209dc1998e63062a08fc40487fb0012201c12843159ad600e4721808904ee08fc3fd8807022e0c542cb83410d263b2a18ac08904ee00e411f8315297234bc2f480f5272517a640187d7077a03022cbcd6b1c8602241ec820d03f60f745ee831b00123a7c76282a51a5e043407d8ab4856b390c0448ddd04ee0eec1ec83db07ba0acc16980bb024209347318399185a0d4c73d83411d96173c34982410ff6203c08b8b2d056903fe72180891d2e0b34716881301fe34bc02a828105a235ac2f485991bb903fe7218e9701fe0b344098e2d01120b446b58ddd0b2e00e413b8eb3046a203c3fd823e81ff3a5c04482491d8a03fc15482d11ad6390c16688131bba3b843ff881f041a07ec1c9811301120a0c1ee8101156e28ac18840ff9d2e376c72180891d8a0a0c74b82cd102638b407f8eb3046a204440791e90ff637748f5884881ff3b4405d8e4301123b1414185e719fe0f6410681fb07b60f74a438e2d10262f745ed8ddd073a00e442487fb0ffa203c3e282b90c72044c5f28a9d2a6e196407f861717d20df43d5950527b1165ea4380bb1bba00e47688089041a07ec1ee8e43102609dc2cb805d1d5a217473d8113054a040454e45979c5a022440982770b2d2176a43881307b60f7442e83df1d2e376c0808ab306f629d242ec20d03f621741528e43022639ec1ef82d11d2d2176032820d03f6557a42cc799041a216a411c5d3297d204e04482d71c591df610f822315051dee1bc824b21b51dde2c3858903391d563aa87770a123b0a3bbc5890eaa161422e92571dd51d566c18e5f08c2) (q (ReplayFast.packedGroup 6 0xe9412a81570dba501ca66940502f21c0411b811d0b8e0a242f38055027200c490b85050fb6152c4038117112a4bec74f82e51112199ca2642558f4606241d2887507f20ffc4b2814f0a0a152c2b589df04aa047c01881430fb61f0c43384c72866549c2498d5e874b1a54359870084ab08843d192fb111221ec1fd83fd07fe05e4754815303d2276c98e851d0882274c3c889d700fe123c0748902831320bc11083f907f60ffc0c4817902ae25940a7907720fa10bc4e9418984421e8c2bd83ef07f20ffc09c80310a0a152c97d88891126095408d81430fb6045c0c483a5031a062c17288e50f8201e44e942e58dba501c691870083130fbc1fe83ff024a15ac4b488e312ca0624751940484ab21ec2a5803107fa0ffc97e83a5024a15ac4b4841112ca5134381940716de501417285e1023a014c144825502861f7c40643a587f20fec1ff89df299a285421a843b233904ee1fc83fb07fe256c53782210f520e94350854b25f622343f2882f117e04ec436863313de28a41c194071b565334305847702f23a0421a919c8c170e943d48221070636aca66847702f200c42e3883882770ff41ff813b030e061452b8125141504ee4ad822114de1ea4350854b25f6223445f882f0fca048c1fc83fb07fe1fcc09d886d0a0e18cc4f78a290706501c6d594cd0c1611dc349843508761ae48ce87dd115d21b62c585268fe708843d4854b25f6222c927888d0fca0e940bc8d9706ee0eec73646a192b60e9453782210246162c1fc83fb07fe141409c814f13121a8444687e502f20e0c4f589ee874b0fec1ff815902ae3a4a091c6b10246256c53782210f520e942798dfb14ae1fcc2a692fa8fe7223445f838908ed0e960918a6f12b61ac44c484f307491a863d482210ab64bea23bc7a907f60ffc23b43a58f5208841fd83ff07120e9423bc7011a721b7474943a59186231491e884712920fa4ab483bd1415048e358812309e6089c23b86a1125e10441c483a48d430ff41ff83c329ca157435083890e4e1cb42a0894a88ef0ff41ff89850786157435087270e5a1504529441187f60ffc36d86dd1c850e2e3358c628247048c27981390b160fec1fe841104020e2a208c3d10b160fec1fe81db03f20e2e24487f2824713cc091814f0ab20fe41fe907908ba420a091c6b10b160ffc27d838b07760ce419f84771c66421c82c81230d421cb443684108d431a849e98221125d11de3d183fb07fa0ffc9e7854103fe1e2c393851d06e21a844ba8965125e26140ac86db07060884a84438b8f46162c1fd83fd07fe0e2c836906b20de41c42ae8e25125e4f3c2a08221030207fc100878b0e4e1e3428e848f12ea11dc4b8438b8f461ac42c58ed51c660e2c497897904421cb497d8db911150e2e1fd907f07f241e43d186b104364bec446888b117e22cc3a887790e5a294c38086ff085a3b6c1c5894a9db70fe483c8d0520713b561fe83ff024a0efc1e189689da30fec1fe849f2bba283a766c7b10f4a298a5a1c2190f5e2d0a765c0e9091d3b1e13b8f569d8b28cc70e89c09d8715c44b84ec18ae2261275fc57112d93aee4a28eb98882498275aca07024a294a759c219030e06f241ac835263d0816102879a91b30ddc75588d89d5f1744a5e4eada8b652f2755c6e906dd22e60c983b08ff308c401c809f2701112e34885cf046200f445c811f0ff6201443384c70992103420787f908961f02752ca630aa6293a74ec7a32425166601c85989337266c205899896070c741b7836d0f162c0a74cc5ed1df93a5e12c82a69d2727bc3198a4a9cab152c2ae854f1ca931ae14c8c6a9d1b0fec1fe8dfe9cfb152c99b4e339c4a38cc4c44e7b9296049449e4e7787fa0ffc4f98125142939c69178295249139964f186331489398e36c88989cb302447304e5591ee37ec48c47ad9caa297c3d68a669cab1e9c3d48a5a9c6738cc5314e4594b615445284e4392ca18cc4ba4e338aa2295a6eac3fd07fe3752716c4ad092e28ca712ce250aae15745274e2592fa153c4bc4cc3817e330a711c14f0a0938862b38dfa9c3b19f41fd83fd01e6123a709ce1306160c0447f4e1391f60c144c64e0987f60ff4338848e9bff19c42434dfb832a4f3a6fbc78d091d37d607991ec9be30c7415a4deb831e051c0ed4de5a3b64f32411c82300ca0fec04b80951086039c0228ddd1eca17fc8ed9305059a426c3628dd29bbf3e9459e4ddda79a3ebc17e4ddb8ece1d7c3cd4dd38bb2364266ac3c119a934661c782b49047208c04b4bdf860a2f7a678cd190d192fce60a83729047019404a804727ee54b441193fd17e638ac6788ff1119e347e6d0884897e72fcc4118dd31a3e4ff46ed8dbd0cb21d2c34687831bba129460594e5170537761bb90e69bb72fcc252865e9ad70c741ba4d458a22141260ac5fb0de6514a5f9c065012a011442193f72a5a347c41193fd00e610241fd8dd3182a38ac2128cf10b4e16cc7f888cf1a8a37749518d6b1bb62fca6eec7bd0a25376e0ab86dd043e1eac6ee4d45919e308c5998bf10f56087c36e81571bb6351260ad5f117c6308c5998389043e1d2c32c8cff1716309460a83c319e2527c7f8815717e137767f98ddba6aa1ac4ac94dd380ca4fdca968d1f10464ff414c8cf11c5657c42934cf1872a1bcc6728cf11b930c7430d4dc7893e30026b5d489184d) (ReplayFast.packedGroup 6 0x5f41fe87f103124732207c527000b048c32c80050246147c509921f19de007c1fc801707f608b472c417d800a048c1fd83ff081e291431989e3129e0e0c32c87ad14b613144be817d0fce230c381860d143105f64a7821507f60ffc31989e302ae0fe40be80731432487c73041e9895a243a0c4c1891da228820c4c499096228da0aac3fb07fa3b2a002c00502aa07a44a74155800a048c4a080df095223ca06fc56f010f1edca1d40058bc2048c30583f907fe056436a800512f2085404387e31112037c2828139071205e206fc60b0a9615bc2c68a4e810f048c30585e1000a25e410a81590afe20b443880870f9606040c289fb29b2037c4ef831307064a32043c123000a141c06985270c1616b41fd83fd142a143c5178e8d091e2dacabf400582461b540ac85e10db615fc1fd83fd0312001404384750f560e24a4f817d19fe0eec3f187e5105a05543db856f2afe1dcc393873b113611dc3e580d308f6123c4fa83bd12e111de0c3869482ab25f448f818702aa1f2a043c0050312048c1c481590db615fc3a483ef0f56087c0be8ff319fe48343f187e50fce171c2f288711082507c1f684bd1eb222bc45888a7100e1f1404384770c2610b431b85a511da55bc4774637803e0fe400b83fd0e62226c31b86671f3645c46da8095053e43ea23bc5e507de0e0413a81bb11d22254398889b0cca283a043c7ab0db615fc1f7860d0d06227439888e90b4900162f086db0afe048c3a483ef08ee1f8c3f287e710e22104461941f286612f402b86a101ea0e243d5821f07da1c04381829b0b8e179421a83e10d7222bc45a88b10fa21f140438381000a198444a873111391a86438941f097a50cc36d874908ea1eac1c483ed0e021c0c14d85c7086a1ae445887c507020c3c487447782461b540ac850707f20ffc1c48e17027211dc2824695830206344b480df29b20c4ca03896487c3171c1f083f28c1715a46ea45e1824613162ba83f907fe1b5471144bf8452033408744778ade149a23ac215043a23da231c2212aed11261e2831d0689095618092b883770fec70e92f3172d04ee1c394e48247048c09d81bb12fa095452784118ad637ea12ac13b024606ec4be814f14c6297c4a7852904aa296c752841107a225f4358801f002e11240668463270e025402d4463845216fc01480cd27ea0d34a70832e8893247c7468e2c88230e24396840f0f3e1c046dc88bc84ab048c0dd8254881f0fec1ff86db0dba399212ac4a7143106ee09d81bb04aa17a2206c3c72795100e2bf857d14810e96a8e848e85cb0fe41fd83fd235509561fd83fd1d1a09541d288f7121e244c71085710a3e24641728916874b3a34ab88971092225b212ace8d0b7e16b42dd85b507f60ff412a892f1282251428f8e210ae2251c4a582e5881611042a991a884ab03d4746801f07de0fe400b83fb07fa0ffc048851f04aa3b0c4b88a2d11d6283c710814f00fe28bc2a98fab1f623e8c79a8f9d0892111c25f84bd081a103c01f84030fed09561fc83fd04aa25b475f8e21142a11042a991a31f5601f468290c884ab0fe41fd83fd00fe0b9420582551f323e8476084631f450b9628f83fd12ea38842b88a410882154c7d5425580fe08741c494e6837704ec00f83f9002e0fec1fe83ff12b629bc4c48e21029e15c452b85050d62147c5148a4b037629ac7469571147a24ac048840b00fe11047d041bb8db60fec1fe87a70c1a1bfc46188770a1e28f425a95dd125504ee09183f907f604ec531895b14de08541c487ab037629ac28f8a29243e292c3068e69241906ee7468a3d092228a20aac0db01b23b1209dc1230276147c0aa825507861e9410c855f05ca06ec0c393df0382510446980bb11e620ecaf88eba85cb0ff41ff83a51cee0b940928a072ada27e21d2c3c30f4a157c9ef88d311aa20ec42385e91d720794746838914710b9673b8a412ada294a12ac3c30f4a157c1fe83ff249e1fbc41f88d303ca4f7c0dd83891d6906ee1fe83ff1cf505563d2855f02aa1fbc4698bc682ab048c09d87a50432157c1728cc3027217a45e388cb11aa20cc423931f03ca0c4c1bb834b09e650f44798389124d04ee1e187a50432157c4a78a5f07120fa441f88b302762f1c4ff413b87fa0ffc09293df149d048e1fc83fd07fe162c091813b02aa068c0dd83a5024a15dc282813904aa55cc52943a5837604ec0aa855d0f46086c97d888b11660f0caba9445140d0b961e092c884ab15743d1821b25f6222c92788a0837704ec0aa81230aba1e8c10d92fb1116493c0d1858b07f20ff41ff825511e6330c05f893d024a252c2bb81870376141212ac3fb07fa0954aee894484ab15743d1821b25f6222c459888910f60ff41ff8eb9129604945e3893c82ab05540f4c4a5128105560aa84a5144906262c594b282ab088409d87a30246162c2bd83f907f60ff41ff81550fc61f94438888d25f6152c282814f0822389409293cf0a8213144b481ff0f1625c4a26851d08ea50cc4ba41558276048c1fd83ff02aa18cc436415592ae08843d1857b07de0fe41fd83ff04aa14142a592fb111a222445f818910f636ac0be896511ca054c0f4815902aa15ac4ed89df0a3a1cb498e92fd0db2226422383a50e021c0c2f084c70d6a50d212ac139029e05e40ab8964831308843d1857b07de0fe41ff882f0312))) (q (ReplayFast.packedGroup 6 0x248c0aa870314b612cc510417788163e0a0aac155000905b67c1842d1f1100a60dd816d000a0fe41fd8403005218a45d34029803e005c0b682ed012200a44a983fb07fa57740bb42ed83760bb40b6440387f605b400b801f012a06ec1fc8e6e85cf02547b041bb83760b9c014830b126106ee0dd840285cf06ec0028029082218a41bb801f002e0b9a208c8f3061e254a201c02911e506ee0148403037624c418089348377100c01481bb1e6624c418689528377100c0dd816d0052251424c894e880705b401484031c3a25141f184110936254a208d3091e6624f432c894f12b6156423a440380520ddc0028935060e254c31482a923aa055637486cf02a905de24d894482db2504014c0050a4a05b42d28377000a00a437486cf02ee0e1452d8155134505de1fd802902da05dc1bb83850806269c4cb92f309324aa2201c0050d9e1ba40aa85e9000a1ba4367815514061ec430584c514a226044a483d30fd505563dc86290e4900a60148377000a0dec201956313cd00a60b6837706f605dc2df8029003e005c04a8411055218dc381815529ba0cbc4f385e126221a56166834682ab001400f85b504e61ba42f087250f0a1ee40aa8a21146e1a0e24c8a5a8c6f1c0c0b686370b76286231bc16d09623b422f0c6cf0009104600b801f012a05b4002862908221c0c2d2c5a50b770fec1fe849b0962577451945a59da22862208c005144210442928a5a882316b42dd8499146e0554207c3d50cb9100e1bd838513210c265598a9482db05b4184838511f601fc4cb4309861205b400f8017012216b41fc85b507f6100c3168b97070a103a201c16d06124b4c00f801701220ddc00283fb07fe0dec1c28e131322265c7b786330cc2266c1038e08861305b470e8385255223ec24e899682db0ddc0b6837b0612387420189d7093a240a201c01f002e024474b43099c3a00144e9890f141e1ba49b184a3144105b60b68173921e1c0c31b8a1882db05b400f801701220c241bb80050e2e09d40b980050dee0fe41ff8f731eda3de479e90930d223ab2184c01f002e02441bb83f907f63d840b9c005056218a48e2416d82da23fc03f89b682db007c00b809102da05cc8e282ed87f20fec73742e58f1a1dca0b9c0050c5253fa0b6c2ed049205b40b983fb07fe0b94319817713e6243c50980d90afe0c24510840303e620746e593031d1a283a201c18d030a2854208896c86130364184866305d620740f984b7031a061450c8a151c4225b2176c377003e005c04882a685cb007c00b8091000a0fe41fd837b1206274c25a8e610c52279a0bbc37b02ee0b9448187030c6e278a172c37b02ee0e141bb847b13ae0b9498486a113cd0b964c88005003e16d413982e513ce18a415442e588f61ad20bbc177000a1ba434183ff07fa04941bb83fb1be256040a981ff03ee081c17287031d9a51e424789130b4a28bc519921312e10b960028377070a1a0c0bb82e50a4a0ffc1fe8125072e0bb452784991ced0bb6002831d1d5609641248df103fe054c3749581072e100c49588ff123e153c33585e125a223dc44483c710320bb41d84403800a1ba4ac08ecd1be207dc0ff815307fe0ff409283fb0c66100c10f849314c61cb42d2897d1c66061c1e187cb139116961e380cd27f10b960028377063a3aac6f881ff02a61ba4ac083fb07fe18cc1fe8125072e16944cf88fb135a1a543d282e50e52268a172ce1d0b5a16d400b8f331de2265c31682e482ef00143748683070a0ddc0bb8df1063a56040a981ff1d5609644d6872b0a4a268a395c7a507fe0ff4092899f0e53484c4af83c711b905de0bb868306ee087c38184a1000a1ba4ac08df102a603d41ff83fd024a0fec3198403149e316c531872b12fa053c22442e781220ac20bbc683070a0ddc34a800507f60ff46f882070e52001418e8eab049237c40ff81530dd256041ff83fd024a0fec3198403043e26ec5178a3d060a1cac4b883c707620acc173881b08921f9409c817700fe283a395c1871b9d1a560028e1d0e551a0e1c2837b06ee00143418e1d0d2a036c4eb872b9332096418e8eaa8e07149400246958d2a0dec1c2868312064c244f38e1d0d6b275c350c49b13a51a561bd83850d0638741bb8005063a3aac12c92a911f61a5479989970932268a34ac005063a3aac12c869485cb266c22082e48d2b12544d3468386ee001434186e90d42560434a46a181a60fec1fe80d901b61ca44dd46958d060ddc3508695000a1c0c35a898c8e07034c704800501c2266435ad47929a11a5634180d306ee0fec1fe86950e0623fc35a8729a8f2123a381c00508f61ad429289c08d6b0014070852514651a864e6892b01c21a8451e46958d060ddc34a84ab138a038451b86a1a8f2055234ac0050dd2034c1fd83fd238a23fc72a92b901c20eec4898df727711a0e1fd83fd1362036407089032bba275a2f0c92b1d3a1782330c6e906e518de25981e88bc30ff41ff8919024a242a2d2d2d3132a0c7446c458d8e561ca444b450f8dba0df4380447b87fa0fecaee44778f161dca23acbb525ba4b42207cf61132d06263078e9082fb0f4c1a741238f6e530a002c0050246249c0be8a391d1a299c25a8a2482fb0014ad94123800a048c0be8a5e8247037c091417d800a0fec1fe95dd092628e2002c1230cb20fec1ff840f000a) (q (ReplayFast.packedGroup 6 0x5dc0dc89dd131e258c18082190aae4daa1aac355038308f411d83b1032605dc4ce895d0f4a08640e0435582ee08f411d83b30e4e0ec40c981b906aa25dc18087a506f20f9c420883f105e22cc1af89730eae153c28f897a86ab08ec11e83b30e4e06e42af830104324daa0e1c23d047208ec1d983b10f1653520dcc1b9038654ac24f8355094216b4490435586aa08e411d92331469070e0e181b90b5a2964a95849e86af0e841ab835924d516b611c823b2465127e0e181b906aa16b424f891a8b5b070c0dc8355096e128c51845a592f60ef44fe449f893e24422cdcf231f6d16067388f151e2513ae1df91b086ab03cc33e84ea838708ec11c81b905ee511c0fc8785246616542b78616837308ec0e1896104320d540dc89cb0f4a0f0c16981c1017626f40bb941d1365070611d82d3017607021aac3bb0386258410c823d0472166c2d285ad137e0f4c4e587a5078a26cc0c282d1178e368caf8954b1196235406989b91066211c2c0931f07d21f2c1bb835506da26ba2d6c4a5136916962cd81c312c2086447e80bf0372272c3d283c5266e26ca0dcc6590371166e0e189610372157c2cd41c3837216944df81c30a964eba2d2c1c3037215642cdc6591395070e1e8849d1366120c47e81c3095a26fa260c72f26d5070e2b889b501ea08f400e823b002a24cc048807f1ec63e4c1cc8f7a837308f426081c3037225841eb859a8373070c1e489b30982270c3d7823d043206141de83d3069a0d1c09c837707d221143f781b8898b1ce43b941c3939616944b083c30432130411e84c5038621143f785ad069a04e42da89b302ee26f42ab8eb28b6b0f0c10c8185037306e405d86d68b5b272c2d28961098a270c1e289b30432070c397883f11660f0c3d78ac0898b08f411c837712660e241bd84c5138d1696260823d07a2166e0a7834c898b3aac4d744c18daa185a24ec23d04760f2c45c4483819a1b5a23dc23921b905d610e807d02e905de0cf8176879308f411d83c92585059e00280e907b6059c37995eb1c4e577c054811288eb1d6c3ba87588897085491d931e888b001456244439ada4e8a216c005090505e636e81570fca20bc45f8179280e1c0409c9418883319f4ac7440b8bea0a8c95944038a22056a1bfc03f0b9a0dfa1ffd5270bc650ca1fec7070e261e6a0e9c1d307f702b49a043f98ba2172485643ef8ce20bb63dc87230d190bae639914f08ba4512173c0050e7e1d0cadb4081810225aa0f4c9ab1252020451341bb8ce253220bbc23d04761d141dc417396a61b5a0b6cabf17c905560d8859a81c3059c37994b080f735f46c04029895e125453e40178ba61972002c0170052005c176800480ef0f54a8e401f843e4c2c70b4017802e12c400f4029802e001429284b50b76247a00fced103d1005e00b8155000a0e4c00f802914420aa4adc91d4805300a41fd83f9000a005c1c98b1f003f001400b839300520fe431487171442007c8bc807720ba0fe4002839300520ffc8b983fd22e20fec8b783ef089642d203bc005002e18a42928a5b003e0e4c01483f909ea053c8ba89811c8a15743058a6a803f001400b8629144205544f380290a4214945238a5b12a6088400f84390dc1007e00280170c5210ac5104017803e005c04a815500ee01ec0b980e102da007c2da82710b5a18b47bb416d82da243c00b801f02ed05b600f85b504e24b2c180816d136d03860dd817300f601dc00f81550b6a09c4070816d803e005c04a816c81c300a400283fb13a6243c97992cb141e26dc070866b04960bac40d8819105e20f41af88911426148c50c41bb8b5a16d43168a21003e0fe400b83fb05cd05ce0dd80f502e50bb62928a18837701dc00b801f01ea05de049816d805200141fc83fb1cc21c8c7c0842b1f0501ee03b89a700f623ec4cb849d1d1a266203dc3fb25e62664002801f07f2005c4cb80951cc21c8c176407782aa05dc03b816d00f6100c00f85b504e24b2c205842d07f64bcc0dd440b80520fe41fd90f3085e43c203dc01f0b6a09c4965899713a61dec4db407782ee007c0aa85b504e200141fd871b0e4611d451089971282274c965807b00ee26dc125840b22020a6c870440b94424b2c4db83fb25e6283c0aa89d3049623a41fc8443081643f42e38418881705544e9824b000a1bdc1ff85cd0832102c8844419849600a400286f70bca185414d889f26061f0c40d94490831110e00286f707de0fe41fe83ff220e442c88790ff088611142f285c90c2a227c260889488eb01cc002872307f20fec730442d810624d4125893883770014290899a82ab00141c7815482ef05dc4988475128105de0bb890f00fa265a0bbc08300fe23ea0aac15502ee05b64d389530052007c2d683f90b6a005c1fd8a21012a18b4041816d1f0105de0aa800507f60ffc319842d037619849698e1d02ed11d604088f28377081c70483fb07fe18cc0bbd2b500520fec23a8177126223ec4cb899b037505de01483fb0616245c479891302ee243a23ad2b500520fe41fd8c531ed2243c4cb807d128110b60aa801f002e02542168111000a198420892d2885b005c00f80952a991046167931082ef020c0bb440b8d22498a201c02907f20fec21c916e85db00a41fd83fd1f0611cc7c241bb80fe3e0a0aac155037611ec51b815514421c0c34141bb82aa) (ReplayFast.packedGroup 6 0x1ec41bb8393071a48e453281c313c906fe11e809310261b24391834682e724dc0e089e8804b05cc012822d19de024a0d1c5af0b6e18b2025c30103710096012823d0476024c96185a5093e127411e823b01264b0c01285a5093e0ef41ac40258126012c25080250cb212ac4f2402589420d6c1c581b90472068c01282db21b9009611e8239034643ac1c583a1073e128423d87b10472383c04482270af6024c0dc8307060205cc36b849f017626944bf80250ab606fc87b87e91cc6376a0d1c38b0942089c0d181b905c20b8c2bd839f0f620d5a250c04b071608f411d8093258606e411c89fd12f627840c281a3093e296410c87af0cc60c1c00190dd05c20d5a025c38b047a08ec04992c30372012c4fe897b093e296433183070f5e33144238ad1047a08e46728a430afe08ec04992c313fa30e42a58555149a1ce40f08a5d0db61dfc1d081a28097012c1c5835b073e068a025c0930cb2128424e87b10dae02ec02544a1812619642ad849c893f196404943e78aa223021c5c38b012606e411d83e712f60ef48888659060e29621f3c38b01261b5c32c80bb07ce0ef424ec4ab12fd0f9e3d881b904764444183897f030a156c025438b847a08ec04992c313fa0d6e11e823b01264b0c32c8359895628021aace1f1ad109563d291b1118e23d20e0c37b06fa25520bbc0332971024e0498177047a0d1427d834682ef0ddc11d86d7037208f41c6839303820d643d283c304aa0d6c975892d1306258c0bb83b30762055c36e8d1712ee1c9c0c0857d07160d544b7435b8dae0d641e18255077e1e940dc849d019a24ec4e78a0506b6241a1acc1b913da2564536821f02ae1eac36e8359019a24a41adc30503860fb21acc1b9047a08ec975817707660ec468b8a550e4e06042be838b14760d565a98ce90c2d07060e089ed12b229b410f87ab27b2070e0bc884083831b5c3d281c104aa49dc420883f06aa22cc0e1875286ab08f411d87270e5e0ecc49d89cf02f228120e1c6d70382070c12ac223043e23c4066892c838708f4358834d0382070c0a78962838749dc42087e5047a1ac41a68139029e502449641c18dae02ec0f28845107e1fbc459855f047a05fc2978474834706e411e82390476445c89182d721d5024e0d181c1037208e412a830101261b5c06692eb258e4be4343409384aa07040dc83010126070c49484a9144d070e1df81c28127007411c801521ba429413d80931ed509560e081b905aa08f411c823b1356264c2a787a504aa262c47c90dd1c82444489180d9044613ac171839f108a20f40f9944d02a60d6c36c8375131d095636b80bb0f4a03344ae82192839070e48384a913e1068e0e081a3038608e41ac825525d6153c24186d70c2e46dc93783e7094242a413d8f7084ab0d642c180230b7a16dc12a822d0dae38fc89d80cd08ae185c9799333093e50f212ac3590dae44ec68b8b5324de185a0e1c1c104aa070c53083bf13f9070e975823b09060b4c1aa83bf0385153e4d583bf132509560d18255130e298436b80cd06ab12b4494425583460d640dc82390f4a0d54422883f0fb222cc12a854f0dae02ec2d680cd0ab2246c06c8223020e437413d90a48b5b15644bd454f8ab226821acc1b905aa0c044c586d7019a25721aac3eb262a087c4a642558f4a068c0e0875704761cbc4fe896705a6070e06684ad120d068e0e081b903464bac0e1835906aa06144c989fd0aba09521aac1c103860d641aa884503721e9410c88c706021b5c4c989a1017650421aac1c103464bac0e183590fde08f42a788c7107e22cc1aa89fd0aba365c09c94171c050d563f783550a9f06e418086d718fe26821aac55f06a914be09c941686bf15fc9ea43598386070430b858303464bac0dc85bd0b6e0d7c4c983010abe14bc0b9822d06b21b5c71f913b25e6127c999452f847243dc85d943d04f646dc7c9435f83720b543d2821906be0c044c586d7287a02ec73e435f83460d542a5943d02e50d56463883f116607a63d28bb4838707040d192eb1412070c0c289ab03720c0411d81e906aa29820f4c35f0b1226ac0dc8301034616f42db81e901d208b430b943d19d24bcc71f86d7022a127ea408d4c83d326ac0dc8301236e07a47b5435f935606e418083598b7a1b5c925913a86ab1ec45688d8e8387152c0e189ed06aa156c530435584320d6451d83db135608f400e85af047216dc00a835503ee08b41ba836d011e1e2c6968f5286b308f411c8ce5149208644d581b906020d540fb822d06da24a44ac8377261a01f40ac8ccc86ab08f411c8ce5149226ac0dc82d50b6e16543c187bb0f7a553c5368a6906ee1b6c0c441c3935606e4180823929c507060dc823d047605dc1d983b103861c9c0c08193038226ac4f68a55130e0c041bc821904960d541ac85550a5d0d6643f8883105e211c1af923907da292453087ab0a4629b21aac1c11356070c4f683970372092c180823d047208ec3bd849f21b9070611e823b0762064c0e18397037208e40e0835506b2092c18086d70a9e1dec24fd08f21ae4364941863d014a202c40a880f207e209c3fd8341093e43a22a7c1b9060205dc12582390943345c871449f90ae22aa1f3c0050b8216bc2de85b7199d0d661e1896286ab0f0c4ae41c183720d641aa824b03810d6611e823b0762064c1d987270386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3adc1fa87771d62015c3fc48d58b5e1d5446a84f11a6523560fe8d0b08ca397c69e48b588760a5468244e98b5e1d546f085c908762d546f984e91d0a38044618dd6913b16bc27a875483fb36242d7875509e207f469e8eb71bda10e42e8889d07e214b408c82951ad2575c3fe84af291522760fe8d891a7a37b42d7875509e23adc21c87771da6015c45a8e4e83fb1e5c3c385830b1207f444e868d239922762d7875509e21ddc22e8d331bc23ac402b889d1c8e22d608191a083ab075445a48d38ffa1f141c048c19a5616bc3aa84f311812336019827b1aa9230e2e692e091833a542d787550f0e160c2c3879309be13d42938e891b4e13c437b87250d2239fc3bb8c55085e3a0a45ec7232b2922e62d784f10ea922d62d787550b0616147a648b19a9e3b3c2178ee4915f0a0478048ab8bea18b2450c03928b9227621584331a6522662c185870e46149a449c5cf1db119a634886930cd237ca441c5870b0a39ac6ba8ee68cd33a146eb46678c1a18445c745b597522efa2d7ce5f08be16bc284846d1af1046602a8057023116be2348eb68b4b201c65344c18d221a4c75e8e851ccd10b629a8dc286bf087c97843038cae144c30f87a883e30cfc0f84255877e48fa125d4d10c5254a4341410787a210b2040c5d10082355a025c32f06621f2200ec01d0372012c1818891004a08f411c8081078a0f4450488e712ce1e94463883d1032041c4e7877b049616d419e90d9211e4a74874903f0b9e19a433385a4820f00941dd823d047233944fb893b02b201f41c29354810300740dc804b06060364448802507760f44111835f130e1cbc12a88450fb20204083846d26d50d7e0258025044600740dc830307760d7c397855f26d50d7e00e84c1072e06e40258303047202fc7e78fe3049609e41af85ae898300941e88b528097224400e8275004a0eec02584c112510076012801d11060f4c4944883803a22640dc80d91106224c01283bb07a20f141e98a09130e088c0c284af14d219c400194d114da1eac8d8884503e622740ab8958913b00941e285af07120d7a44cc30503710076441889903720c1401283d1004a007400a88f50abe0f143d28907178e235442381e506ee0244aa94899913200941dd84c187a20f1447a89070abe086426048999132220a44dc6b10695226644988990ce2534401284a914460f441e2879f12d627c405f855f1871226601284af07a20f144bf88991401220e47c802507a20f4c1e2895d1356220c4c98899918e4d7c422488383720b54441457f82ae15fa44bc71b0551224e449849709522832449c91109222432448c3d30049220e180898a8097012c47c487f817e153a43ec20303f6556a036c06d1f4d21de0cf8745078a550a35ac6b503b121c6078802a90db033c063816490d74ff48f98f6490c70a3c2e5803300ae040c95587cc90c3190c2ed85f323c6003c0088425084e116423f87eb0fe248643cd862b0f661af242bc5cf0526529470d4001800200240a044c9823e132241dc7910f0a1c9241cc231296920b61eb81de905717dcaa444d789ae1a8c09b4005800a3522413c0051ae520760028d90903700146e94815800a4f42406c00519bd202e0028ce28257001409547f7800a21aa2eec0050bb9079e00281e68fe70014a6547f1800a218a3f5c00510c10666002819881ff001407f4513800a144a3f4c0052a45064600281908fcf0014a6947e3800a535a371c0050dc51f760028b048fab00149a847ad800a56da3d4c00526951df60028c608eeb00145a3475b800a2d023acc00529591d0e00295ce8e6f0014ad64731800a3732395c0052af11ca6002919e8e270014a1c4703800a4dc2380c00528551b8600293688daf0014a074677800a19da35ac00527591a8600293488d0f00144d44683800a4afa335c005240518f600291c08c6f00144664615800a49c2305c005242917e600287368bd300148f04165800a05922f1c00523ad00ae002802a8b8700142e145e1a3ee337461f959c8b7f4bb405c45bb807a51d22dac33f00490f9601e869328b90d7e01283bb037208f411c83d307a227b450489871252087c672818501b20f94524835f108916be01283d312b116b611e8239071e3aaa2d2c11d0d2620aa2bfc21f264115f63c6868c840b080c102457b8b5e16dc31743a184360e820bdc22302f50f361e6937c8a9f0f0c57f452f84ee2aca277c04109dd0b862e082e089d738bc59644a181e232ca24fc039115512762e887d48907172c71c447b844e1df218ac5830629114633a8450878f001416a81b925a900362be800c87431e8c9d5439f8b8256421c5c7a329f10d6e6658b9c86b3325c2b04357878e500a171c38929050b8637695ba85b70e24a4f42ad8bf24ba20c7c18f10f9070e1bd942e837f1eaca6f408f8612423c85182851e79009604784830049024e074885a811f024c32c808e82f70c141f6408f804a024c0bd808f03864a62047c1bf011d05ee0df817b011f023c47c84af1349023e00e8239002a023c7bb417b8f5606e411e823902f60c1c15688f1043e0e245d88841117e05e44808ce5071a2454a9c8346855b12bc0bdc025012606e44908305264e05ea0e1c093047a1b240e0c393068d05ee52c87b1012608f411c895103820ab41a3834500e61b2409c8a65071205ea0e0c951044e) (ReplayFast.packedGroup 6 0x134c2bb43a1932626ac4d083a112b9049e08481270bc50ee64af83b8931717d42c4498985e20a9a095c12b049a04ba4c3c6f30e85256e1ec81d506370c6c4ad4985829600aa4c1c82928bd260639f83b892fb1c342ee497b88ba408a4bcd2db0e4a1ba41394977a8da14124bad2e529e2431a4b9d21b02b515f63c0857c8ed71fe413541d9845207623b1c7630ed525c64a781d492df0e3c2ee872492db019c13849078032241a4b5c37306620dd2092c57709be04924b4ca7306f62a7a4b3c37b17ed259627f827086cf08bc1ca8367034925862b98ae692bf19044adc73f0b85241e007890692b3329437785c292af18542824955979a48fa26cc7f109b11dae3b581d492a7185409b49518eee10924a7c6f10dda170a4a5c64b03a9252629086de928f2c9409b49398d0a24e46344945825e14124a0c7610ed2075249ec70f0e42075249dc93b1f1a10ac7c5493b886610e48c2493983862d9249bcf7f0872459a49ac1fb041a0452499c6d5164a052c2824931822a08347cf492f9fe2149a496c5e30e0202e2495cd450a4d22169978884925300943ac83b6883f107c2934927864604da491cb251a39248649189211f29248e490843323192486218843d1f19247e3dc85dd12371b8c3924919a2ce11748b549178c0217e248ac0b51b41244e37487249223009410081f90fba075a487c2490112160c1b5870d0b8524362bb87f129f5242e1248089034a17a42c4419184e206442f481a4920f006c3f449038a42056a480c78b0f021c920e6c1cd1e8610f486141cd886e10e47a541c7839a071c0d248ff80ca3d946ee48fd8b9a160c1a648fb808a0d3a47cc6c5069d23de31584058dc6101247ac7650b9923ce14f932c91e3011c9c448ef871a3812476c5e71af523ae1b08e0491d301542f38c3491cf37bc39448e58d12230a471cb3f0712312246cc5830b9a0d1a46ac5dd1075233627f82729187009430f85d30d1614342e148c1825200aa22dc7f108b522e6563837d15d922c685490ab08ce3f3a456c3d5080922763f88540913322640308090913319841b985f10c55220e38c862f072a17c445648818b9e4d72430c37d18cd217655b83011545214e24d8bc088b7192c22d48518fe2151a427c73903410b9e1ec82e703a9213608992ed026e1c020cdc19b032e00aa425c5d328d520ae7fc846122811d065d387ed230d145628485db161d057e0af813689630e449d944998ac2540a247c48f09322a8c60285611b8d1266258849b15561584607448f980e308455684990ac23042226c44d0e8214542474825a7be4c6c97e42c7858e066c9b947938f260a341478fb68ff301ac03381a48fc300dc0d992168f3707140d247978d8a206a3c9d0af22aa0a547bc4743871a1d0a3c3c45708aa192c2a246378c6e005a036c09308490036006806c8eef003441546b5801a1ad23aac00d10c10ff600683fc8e1b00346d64705801a376a36fc00d10b91b1e00691fc8d4f003463a4579801a15e2352c00d1a991a7e00695aa8cd30034aa3463d801a561a30ac00d0d491736006869e8b5f0034aa84589801a470a2c3c00d2b811616006928e8b070034353452d801a4fc2097c00d025d1436006938e8a17003493d42f5801a0bd227fc00d256113a6006863c898300343864405801a18521f8c00d0e090dfe0069218863700343634211801a47fa093c00d024d0756006879a834b0034108411b86ee3bcc96f90f8823300340368424807f046c0d28142801b00346df803f1b1222740ea800d08ba36da01fc1d50b0a162471b845d1af1003672f81d5001a3b2422e8ef6801b075401f845d1cbe0034441403f83aa13a42c185870d223a1c62a400d83aa1734274803f080a213c45388530fc2212c08b83f10c06130408c80730b06161c2c28693118604741bf88810636315435c8825042a1e7c006920d0742335a1f8c1d507e2172429684e9007e1174202884d0f8a397c27f87c71c9d130626084ff83aa11742c285891c6e37b2260c4c109d316242c381191c560754215858508ba38dc76944c19a0a075225ec4bd0dbe1432217c7c31096343a1aac06305464caa0eac8b903a908c60d880c083ab075408c850b1d62397c75b84730b0616246658c9d0232142c7588e5f1d6e11cc0ea85890b06332c2558c9e83ab397c75b81d508c235ba0eac5af0eaa1e5c3c38e470d1a226473f83df03aa3a6a0fec5b30b5618b208ccec90b5e1d5427881191a6608c46a785cf03fa16bc3aa85830b0e149c26f86f71a861a4435b88b7100a3abc1458d24823308c40fe83770b5e1d543c385830b0e1e4c01982911d92046427884df0a4e1bdc39287771162173ca3384c10d2210bc76b41199d9207f411882910b5e1d5427a84f11a0a36bc767817103fa08c41488d050b5e1d542e79431119a002408c805728c60fc4428877709fe36ca040c691010108c668a81fd0b5e1d5476e823102e213c437b8de109d20fc43bb87171bce3804217866918a908c644e8d9283fb07f411888b91bc108c60fe8d1511823b7437b87230e360fc4700843b0cd2446a0fec8c111aa07f476e80330dee1c8c1f8852d052a10ec9c641fd83fa22e444e8dae83fb2354019823103fa16bc3aa85850b1238dc45c8d6f1d6e0fd404f84f309be3b3c75e85cf023e1fe41f8811906a91fe62c485851c6e)) (q (ReplayFast.packedGroup 6 0x27ba196c3ef1e66368c08892ed01c6217cab5857d0cde15fc01287a90b5e0b4c196861a8b5f044442f86571b46038c79983950b5e186a42fc2a524b915fe1f7943d022201ccaf88f3309e2217c152956b0726060c3a083bb06ee0cc42bf89278cae1caa2bfc9d10afe24fa42fc3ef0eb314941ca44d793e204949c2447d8432272a1f7c47d004a0fbc1c982d309ae0b0c0888527011a1d642f18165164a052c49344d788fa0fbc0ae885f02222c9c32b865305a6009414f9353259625dca42802509ae2cea42fca4508fb04441e8865707de0eec0ae8393067a0f14198833f0a4e249423e95350d0511f60ae83ef124a149c9a9829f054a11f42828511099e28ba23ec3ef054a149c0ae8925129a2c8c32b83770a96137c4bd808d011615dc0cc829f25960a94039815d06ee552c688868d09ae14743ce843f08120fa49aa884502ae217c618847d18e125ee5bb8b5b0e5e272a4a6d2f30a2e15f451c4925929a27841af8a5c87df04441f783950e361ee4648892507ba19cc98492cb0d4e25ea492d3f7072a0fbc391861b0cae16be01292ed15b200121f7ca3702220cc432b935307dd14e6486853904090fbe1ca8521289e210c9fb871b0e461ee437b815d0afa33f434683ef000a16bcac7872b0d1e24944ba87411d42228468489c093c70f4452249cb8f4a33ca0bfccbb177252340f2855f273a05fa4bbc759146125163d28e8b24ed24966228c0506021a62472c7f10d5d1d4612688fc82bb196451d8751148e0b3c329815d27522494472857d2a3124963a8954d275228ec52380cd146600942c58377083a4a544f182270b1654945ae87b1247e4b44a728255124a22340bc8ba0911725dc1a644d7921a27c430f857c883b149c32b8ce925e610744e58d170a2e1a843d487f102960c9c26b8a3c8ea328cc52382cf0ca6032c06280cd017628ec012815d0b160ddc152808b021604249a985e30a4e089c688857d0256052c0b28929049a06946d4851d13ae25146de8ce90d621a343ce8bcd25f6222c459952504aa36ec3a8872d175514e629c857693c7162c2a589e31799291e5198a4702ba28ec012858b02224bb49ab8515054a0a7c04585270afa0b4c965882713e24d1c5e68492948f28ec522c025020d0cb601282c3076a0cb42f147cf8f9e5212521c5b507860ef46434a3b85a228ea4a2c199005615dc4a24a3b82ba28ec1528110947728ec0884a41811a178c0b2812f0a3928f6abd86ae94770b340ae8a3307760ddc19e83d1067e0cc42c585271a2215f4976954b128e28f40118a3b1b424d1c4aa4a3b804615f43298ce925e611642888a3a947b194c2c58527011a24b451c845327f628ee2a2854b247d28e697989cb0a221abc3d44a37859a4c42519c39302bb19640ae4a3181660b224c6c98d1eea439413d90aa945f1bbc3d4495399fa4bb44a9415d82ba0e524f8d4fb0aed25ee77c834c892727c4945897a82bb0fbc0ae87230f72162c97b8ab51eee1294706415d87de0ddc39188430f724bdc34686530cde177429093f72b1e195c42186830afa041c0398a2f09260572517c54b2a662f32516d3f710861fc422c415d8f62089c97d8f09111a05746068301189905763f2815d27fe2d32514d2f70d1a285cac14a2584b24b2a510c313263d140616b850094330c8434144ff8492022411c87b9156a15f468889c709fe1c94351954e92b325640ea4a178492022403193a90ff128561938946942718649c58eae941f0c248518f3f05024242297c673255d0c26184852f051a0a2c7a84a0daab233f2505ce3d04ee3762504d0b504ee43c2503c0b508a928163fc826e8193137c27a815e8187030c064802a931b26347ad82771e91268eaf792f313464cca501c147029a00aa14ec01111750a4e5018293217a0a447ca429385260a747a04a03a2da42cc14a8f7e93ff13e427b909a93fb10cc85f49fba4ce3e024fcd3fd17e52356336866f11a927de04484fe8843483c9fe9423084127d614a827b220927ce1c2838716cd0a262e3828893e34a2c80e49efa26e117489d447388e644ea4f5c539111d27a64a78d6a93cf42ec7c98295232927962a6855b1711278e9fd8542937715644dd497d8d4e0d32384c70912f90ebe1d78131065d277e8b48f7f216632b48b642b7856e09324eec3db0bd200ac0d2813106e9276e7e9846d2175275e0cc8cf693a70e541978344939f14d43a349b7942e26dc7ea49cd869a4fd419747a38f464b9a4e5c41b25e5272602d81d8938f1ee468880050bb21c924dcc9b922a52716599837b17e1270e236845f08d2406a4e0c491181d26fe60d85551715046e08d9412937b27549b549bb8abe2e2a4dccf75086a452a377c6ef0c0126de50b8fd8936b11a4235901093672cc4609956118190b6e0ac82da936319cc8c749af9fee11ac89642e78dc60b9a4d6c8e11ed926ae0198e4a91d323a421e843922ed23a67c084371f110386070852685130a2447449a9a3123d1a4d3c43108663d2a4d2cf3b086642724d1c0652a59267e1ed85c3129e160caa747cf95b24ada1bec7cf16ce0df45a5499d8d560d1a4cdc3230bc520ae415846b08ba3fea4ccc10b024d265e2c187ac932b2bb40e18ac693271c8c15a49538b06254a4c8c20723f20bf24c7c88f27f614724abc5cd12ad262e4c582a6931b0a34140909892bb) (q (ReplayFast.packedGroup 6 0x1ea42fa83728c4b099490244ed847a049419087a9063a13b41b186570ca6253c130954b02220dcc13293f70c3513b627681108b4b0e145ba450198460e2459944ed86c60f4413093f71b424d4c16693110cb20494aa589f909cf0384a8a88490d3226dc1458a0889a30cc46b5861a86c704941b092cb06c6195c11e8653129e0cc46b5861b04c24fdc0884261824a0e341304411aa963444af54261824a194c32b84110196031416882e1004a1ea44a782610fa910460928a25022210440d6843f04c21ea4aa5944a887f289408894db0823195c32983552a960db41b9823d129d0f9eaa087d487431524273885084974be415841258cb20f9c09283a10496149c97c80cb018a02ec312861f065a194c16782d1262200943d481650fd6133c28e8e05054e022c08581090bc64fcc6748d1713ae490c6d4840b89ea09321f3c111024a0e84125832d2a9633f41f393530d161a2430f93790a4e1a7c181802302e6347a1f3c3a119fa04949a9868b0d12022c03986250c3e092c1968ce925e657bc3a5843f084e084c28b81d507ce008c012817319c20eec49289e1165246ec422923d298a27b4923896287cf1c9c3d487f10d8a160c1a383bb08162aec5e687a3159a4b44444887b07ce13b4675440b8aee0ede4da89e108da402a1d0c3a126220494073832d035a0afc32b86e1059a0ac404686730fd20c9ca8643a1824a0cb40d6824b0742031415482b10492381408581090112344452085268743049419682b1024a0234045954b1a220494125832d05523814a05824b024a3444aa592f3065a06b4293851d09a24fec2728701005638dc1a782cd0b7d0b9e51482a8849704941968629035a195c12541258cb2102c09292cb0742565c00d85f526220b2c98482e7065a322c317832f0baa0d1a092c3a10d120b9c4678124826304c40d2412588220e8420582cf05a20b9c066832d0a024a5497c85a50f9204941db917d08ba45d2280c68b26491046173841112522faa208c32d0742102c94f82d10d160b9c0668a0f28d233c428092f3252a1694234845d024a45f2173c40b08220b9a48cc089050a09fc69048d9811238f41408d2885cf0e84311861d0f72102c19686530d120b4401285c305ce24d446c45398b060d1a173c3a108164be432982d1004a0b9c08586230f721a24406861d019a268c94a853916760f7c17542e788160e8432986230f721a24168802505ce102c08583a105a24be4066832d13464a542d2c919083a25ec593440b8222169420588ce9253129463c45b585a628e430d440b874216d401286530d121a2c97694690cae102c965861d13be0b9c083890d1252107459d4929967624a434c49a1a01211ac8b34279811209e413f8dd0916b282c04445b587421a2ca3485a513424c945f585b5116a28da4d0c3a10b4a51a44ef8ce9116a4bb467e83d11c1a28b425289a0945b1874a3486570ca620341bf87f1121a28261db849293bf187467e86570ca616d49798a2d0dce0dfa45ac9b7051620aa2d2c3a128d21a2c19685a5264a21242dad3f71b4116961d08653065a33f432b94690c3a210c406837f145a2122280ca0922590e862da89df074216941d980cd065a0b3c08d87c9119e14242bb83b722ea3e1c85b88b523050ede5e689be87670334984832d0d0203d4a2782d1059e15f401283b318d60edc09886a100ca142451e88cf0a022c7c5184a3d804a34443dc8725250a271a2d2c5a5022128c65c183c3181516961d08a31119e0cb42d24a3b8f721c9251cc3ad068928c61d089df05a60b0c9a98a3093bf0f141d049678bca35622dac32d074216963dc83c512cd0e8651c85b5019a0e8419680f505a20b3c08d9311083a233c859916d223244ac4ef8f7f1ad238143fd85a521dd28e62da80cd07420cb434080f505a20b3c988944f18d610742808beb146f12949404501a23243bc8958501104645a2519d3f719220254293850b27d24fec0d0498f8a4e25643c5898e92f724a489684691e1124a64bd89288b6b28cc088441d8b6a1072519d3530742233c9fb8a318ca60cb4424845725e6208c4d74a2fa26a10dc89649e1936a45d24e9d2b30b663244778804513a5259e01288c391aa1a3242fc96716710e863dc832d25ee2ad434688d5004a31ac1dd83d107410cb632c815d82ba50f43de822d065a230c4e0885f275224d4aa6811513a3032c1688689004a0c0c38085830c2a13d409b49c18f7a08b4a1e80cb018a55ac51482d1004a0aac04581090efa249a4bdc30107860ef461e492986022e4c1df8b9e91871d640ae45b587860ef45ff4283850625d222dc3ef110a25d43a0841d05070a3c13b82830856440220ecb8117210fbe5c18b950b6a0c04963415d865a0b440ae80cd0ca624a41f782a527521a244618b272a9a24d434592f90e46187c0128657018a149c4ac87eb083a116c29c8b3a92530fbc19682cf05a215f44bd892927520eda4bdc32d05a205740668b270a2a0fbc01286530196031405d8b23129a22146328065021604246de85e329a21a34293878902ca06946d489d70aee2cea1f7d25d07dd25de19183b0929b32ec6408bb90f4a50722d7c7a504324cda1f7c57d065a0b3c98882d1004a195c06280cd02ba0e543dc80050d1a19c4ac7857f164e148428a95c907dd15fe19283b287df22146228c050602) (ReplayFast.packedGroup 6 0x268c39b8ff909be11b419549df910e07524eec2d3105647dc05b8d9913a2356c30d47379056268c6cc904f0a521cda093c331024e351c81990a126fe42ba4e8cde527d5270632a894f13692146428830d262526d61ea870493630f6c2ec87eb0eca1d744a783d503a9268e6a3846b1f9d267e84d834d279a37224cbcce103a917ae1d585eb065d14f629e850490170b0440549938dd20eca457c1a505de19823ebc7d7115e2cd23ebc3870fad263e2d885a90c5925ee9fb8ef107cd25be9fb8c910fd2197a4b1c039007a3f024a9cd991ab65212494c78d0d5e1cc244ec30717b60dec59544d389a62272336cc9127ee025c7788045068a0d3c35f866c924f2cc41bd8bec90a73164a27933d0d4d19b61698c590cda513c99e832e8cdb0b4c18e866d0c3502f605e8bb910a62f3a492c13f07aa33e445a893c92331914afb4135847604d4a3682c300551c56364833f0fd51c2638a87089037206c8a346678cce2f543098b8c91cf1cc424648d98cee0bf245ac73b0c35103e5eb840f262d17a664885e91de2544c3f448af8712309a444c9f3254d21ee27293e890c74f84381485d90a20f0c62f8301185121469898301173520a618e83b50f1635aa40ec5a70b62529a40dd0df04fa429a370c7ab0dc2305a336c2650cd92056a288063289e039c17d480b84ca170a3f5d5f70c8a0b4a3eac5b9189d1d6e2dc85ab294d19b6177866c8e7f001404b436f8b060dba39bcff9214e44dc0aa91428e5707dc0eb471380aa22ba370c3892a411b5e22a881c8cdb115440d40ff804a03fa31bc68911cd00fe3208636806f00dc01f450f8f56143a335c43d10c511161e484448c4b511c40a45bf88aa1c4a2dac5a9101506de1c481b687cb157c1f245af8de61d6a2bfc4550dc115ee22a866a8a03246446c44d18e7e15fa13cc2791169116e10d9246889b19d422642c781d60b1a22ad52b003910fe12489f68823155c5a14155807a05521f2c3c12b610eceaa086d6875f43ec2308fe686ab195c002801d0f521a0c300432d86420d12195d14505cf351c8554261829e4d020b9c2d7153905763e48d74824f452489290a707ca413a092c30b10b9001632c800481cb54b464881a10a150016002943d045a1ef4093956b0cae04940888115269a039401286a10a260c9c3954125800a049c32b956b0cda19bca1e815d05a2009409289c101161cdc4934125800a049c0ae82d1019a02ecab586710fda1454337943d0a963ccc11692f5024a0cb41d98c6b08b610744428c0b0b5e2fe2092c0051e6608b4093956b0cde4bd432b87bd02ba0b440128513021203140658d11064204920aec005024e08b43de815d02e60cb41734173800a368c07186570f7a104411e85130656178a0aec005024e55ac33686570cde34443de815d108625bc196891e82bb001411681272ad6368c02f92cd2a96195c68887bd1086144c0b98af502b905ce002822d2ad64b343368da31a62552c28a8d1106e60eba093c0050a4a0014a1e822d0f7a049c08a893502224ea4aa689d1000a049c08882cf269a4ea449a8657287a1ef4317858502e60ec42b1888e82e7001408880cb045a04540128701287a158c191888e824f001428a86891e6650f41aa82610c3e0a940b980bb0816098434480051e660d5430f82a502e6031416880250a2a11541168127068905ce00293570a2a194c6d1843f1a6213440b9884889a300146d1954b287a1ef43d4870109ea254a22ac0050f7a08f43d48583024202ec67e4261800a3ccc1aa8657045a15ec31785f104c2115406580c505a20424092832d000a50f427a834488ab195c31780051e660d54aa59423000a0cb432987bd264a350428a83af919e2122130c6570c5e17c464580051e660d5428a943d045a098405d80cb018a0424090837f08aa0ebc285952c88ab18bc2f8857b13ba17a46b589eb0a15098632b862f0be2001479983551b4633f4aa5805f01c60dfc9528261065a322c648832f078a16d2130c4d106e50496a3d89dc800b049422a86e9000a098406580c5071e1402130c455024a098400294151a3109862df812508aa1ba4002826128f654b409284550dd21ee400282610d1a552c4d883748b7f049413085bf02c65534a96954a8b7f11540928005132511ce239913888ab115406280cb000a098409286530cae0b3c1689311004a17a44a7837527fa4bcc2938ce51eca18cc70a84e52135169668688290d3914061b895410bd113fe2d2850088ab115408844ed80561c042df445584c24fdc2768455000a0494aa58d110ca64d4c1ba93fd25e6115c070c0e10927270c24944eda5960984778804526224b2c092826501ce54ac00282cd0f2e0d3222ac11104c2552c002812508aa0d54a1192c488ab098432b92c12595114e22984550b6209a600c826e800b09a4276812507b6194c20f8005059e4c44062823d019617a432b894f04c213fc1b944ed824a0e3c134441f8f7208f4344899684d3001409280c5047a032c2f486570ca6253c32c83db063e0c8418e86a10f521a0c134841f0d1617cc4c7441f883e18021b1c6890d1617d44cf4005800a0444aa580e925e6195c092823d0ca6253c1308321063a1ea42ff862527ee25ac30d40058cae049411e8653129e0d8c3ea84ed14761a8c00247d58cae08f4329894f07b61a2434585832a96)))) (q (q (ReplayFast.packedGroup 6 0x254a9680651c92025c044879907b6042c00280f5072a1bdc072946906b2395c13e848e81cb374405d809b0242093421580411c760d049bd8e5a80a30a0c27c8051012a025ca968065000a03940e282e7012a010c04b8005278e25ba0e2c09500863bc4a9683ef01ca025c3678065000a03d4635883b0a4a123a072c097000a014404a952d07de042c2858283038a01943188853085e039437043ef812e025400280512a5a2154032842f05cf149440d40518506025404b810b2a5a01840218065000a3bc49fb805107de1984173898f09ea0bac22c93c712e1105e25284a717490b9e5d392ad05cd0fbe0288095012e54b40218065000a3bc43188ba711120b9e3f4912c80a3215429288550e460254a968043012e0a0c08588550a16071459180650dee0d04849833d0666014477893f701762e9c27a82eb085a360c22c853f08ae067c0f0847107de253420b855b05cd215604b8283012a54b4199810b072a51ec3c1885509ea165244ec4a526b50a0e04a850905050d663dd8e1885070d64292828290bb16ac0254359812a54b4032809706b210bc002881b999612949f58be2885f025c04a800500863bc442e43598506025404b810b2a5a142c04b80952a5a0184032800500863bc4648835903fa1c8c38b866112110d660028ba706b231ac59e4359974e03340028377167a206c00280bb08d23c2465b8bb906b61ebc1ac8c39033e3202141c0950a1210bc04b8095019a0014318952d00ca010c778828310a603944678b1f10bb197c16793a281cb0254a968097021601840218ef127ee25ec1b687830b2a158c0724853812e025406680050c6254b4032810b00863bc42938ff1119e2c7c32f896f10a61e445194283812a54b404b8005021618c4217885500c2010c7788395019a019416782d125de217432f8595110a0a0c3c187b71ad6107242ac097012a033442a442f812a142404b8095000a18c4085952d0a1601945d38889085e44b4234845d226644c43218db0885f0e542178097012a54b403280cd02160b4442e82eb0b2a56d494a485d812a025c08593f709e6158c072834c885f0254a968065012e00143188ba7111203340218ef10a4e2154283912d226a436c897904b085e48c242ac527012a54b403280970216010c77893f7072a545467280e5863a03922f6c4ab164d105e89f90df229244942f6841710aa5152429c09500860af497748438332152240ad2a3061a0c045a24131805604b609681308fd331ac39fcd0521451b9e3ae843f0c1519b63ca87890e4907660ca81d88757186c1d582d283b315ac0ec4647851e34122f4c5e908b118b68528d05226d17a6323894a8b0f563c4ef45798e621582216c6470c9624f21e7ce2b28a619e404942f58af2516417a42998b0e2592057c489090e4fac0fc8207015d03861ed86e90e1902569a9873f01c2025c1e78095085a4fdc2f4866d0532263c2e994a70c5a1c7438b813f0c360b4c1a383ad0b090a6632f882305321b9a38ac65b12351b9e44e8b1e8cdb552c33044e7860e2f72216c09701ce0f3c070873f085a0bf498b82cd0cd90f3e27385e90e7e038404a865f0c62208c9fb83cf0c362c0c370c8cf163d0f3e31882990cbe01cc1e983d10dc2147c1e745e981c2210c04b873f1de24cb4a2780450b6220744d8834e89cf038464893f71086025c39f8bd709ce33e49d183d500ee0b3415e95f70b560d1c1a7832f008a17a2273c09701ce1b9c6d184e68dcf3bc4022809717ae0384421873f059a0af41a789b113a5139e04b80e1012a208c9fb82d3262e4c1440a83d307a2563c273432b8082258a093c55b177d0386070838f27ee025c39f871506560f543d986e7289e049a373cc9127ee025c1ee87e919f24c5c02282cd10a60d32195c0e10a4a0caa2a3c4a709223042221c98f002d0cae39f80950656197c1e7c4a517c50cae39f80e1071e0254648809717ae039c32e80170b4e4acc22182fd274634dc3c682cd057a0f3c976929709ea151c50440e1812e4fdc0708da12be222ec04a882306551b86428885d0dce2cd43708c2690bb214442e86e7860e2f9c5958be12ada2fa2070c0972a964bb404a88232bba1cfc31893f700e60e54070865f0dce34dc47988290c3523ce1ca837707760cc4672849113651b9e42180970e7e3be447985b1103a1b9c84d40e1872a039c6d180e092e3142c29f86c6924b1ecc48d442d8c7e10b2373c33f13620e52195d5150729049e1e98924812b4fdc04b873f105636843218127065602542b0842da78e0f54afb883a812b0cac09380972a9633f49fb882b1176324439f80650dce488c04a8045085a0f4c39c870503c113fe3d98772885b488c321946b2bee16ac1a78909059a4c5c4fc432b824e26bc04b873f09fd049e04b93f710563684321873f12e21bdc1c7842d0ac24f1c1ea8ba72bee049c16989dd06660caa093c33d024d10b69fb882b12e2025c67e88bb0e7e01949118095008a1c54216893c92e3025c9fb882b1b4257c445d83952a2a025caa593f7105636841ca864310861cfc0328c152446025402289711362267a4b8c2cd12d64c5c9fe47d787b625c227fc82b0c8634c46d187d7095613fa1bcc38506f22d5a413d1f70ac24fac3c68826913b2274a4d47379b06254a1e7c7eb0cba0f3c1a6464f8c9e0b246ad8d988657) (ReplayFast.packedGroup 6 0xd6c63e80bd0a965552068c3d52752033416884f509ca026468b809318fa02f41de8b3a81570d6c63e93e5169e578c05e40a78faa236c2ec84130749012e1bb84e702d20b44012804b11b61f548e6886108e24c144ec88ef146e2714639874f08d2104c8a4404b89ce05a416880251382029c84d804b272a15d4445404b89ce05a416880251382029c84d834d142234fc8e6930511de09ccac185b3090e012c68b40a78492022402484e9015603441178a11071e148405480a70dbd05a61558f77139902ae2749341014e02a41fd8d3f1422092404483330092196c1b3863d071a05a405589d904e657542fe870505d502ae9a080a7142202aca9a857e9483031c067802a8fd30a0c3f449c18eba1d9436189c089d3092404484e891df23bc9fe4a3d95460c3c6034a37a14a44f47b591391ad2015c9f3485182ca26d4387839489cf044451b430190a20ef42738bfb060230ea273c30d09cd15ee9828f650af6542c17b4a398fe617e43574a3786ee473498289d9145928ce7e78d051ff128b650989c494532764512482d8aea20b2512d30f142711b42348ff883af08040fc81d6941f0f1c8f74a0ba156454c14a8f7494132bbc65184a3197d281e65f83c31775281685e8d47231527365518c07096e30122f6c5ed175d063e0c789cc8d531aa40ea487181da21c24fec067091927ee24680ed11750b963c282e493cb04b435349bf93ca26fa39ac73508ee27ec1ac888a93f7139419986ae88ef1e0c23b49f988361bba4e0c43f0fe519fe3af87050eee19fa354c43f0cfd14ce3af86a90a65130626086688fd325643f4416587b6196c4e040b9817205924fbcfa904f6440a4e9c50b069927167848d4a936710dc21c8fac929311ac22e8fe8926f4694230901e882b179c20a492f804a196c2fc8772922f009432d87730f1a245a461c1b12059221e3c09018893b12742e785cb234d218657784af197d2176ab3943290ab30ac614484f89b20682360c6c10eba1ddc3f9415d869a14140ae888a90931e2c3c8879512b11dae6d0849284d709b421f873b04920224136826b0ed610fc00c801b109d0fe646a94c886e70c145be436f8fe21522162c861197109fe8958f7f01f640220a4c50d058a052208cc00d034a0464076802a833b080424641498a1a2152070c0e113fa3d0a070c42b08723d12058c005003a02c40a480e10f7a230a0a4c65701620abc0a480e10f7a001400e8d110a2654c4467414981620abc00288e91e7205240588f3911d20abc1fc4149a50e2a8a058c2a701c2149405880e10ba61a243de8005119e06742f885f306e622241038e6f04fe48140a4419d919e0f6c002801d0ca61ea44a7836e816303842e986890f7a001400e892f0c3a21746b38653101a075429187f101e2212445d888701621232078c19d084e006407888bb10b524be07087bd000a21744d792c51ace161432c8727250e466c1db89f70a962ac44f9847d1515217650780e1000a466c1688659059e48cc4e98937095227ca326c9b310b905260a4885c81c324bc07085018f72001400e88c289672ac41df8aa0850b0eb432640e1925e0a143dc8eab000a007419080e10f590a16497828501361404314800512924ab44e284b312d125261ee80051c7a34a421c8124850b24bc311861d000a007414286590ca6203420f85dd06fe1fc41a5814f045e15dc2498e371176006407680b512910a1630e8005003a194c168841f0bba0d1a13fce6f050a0a5c13f842b1ead26764ce899e925f0a9c4fc892f119d0fe60028681059e0fe4919812493f327e40028a0f054e27824fcc9f9250e00144d789f7054e2a8a4fcc005141e0b3c153923313c2274a1fcd12d21b644d485183f90bce284a4fbc9fb08d63c641408fe48e6f02dc39b49f395160f0c55849ed95da0e2453d49eba7f607b24f0c4a9094a2aaa4efd1bf157612cc1be49dd816206921a4c5830b9a0d2226ac4d5244d089610b8a828437089410d8a70930b13d4279834e80e30804038485f942209ba368c6c10da2170a31ec22f0c7a0342092c1251309052642f83890291274e4c2873e93670e141c38a86936319cc43142c5858a170a4cfc347293a0d3a142c28504fe0a5c7aa42859eda0a1486f498597be2a8a42fc305165513a60a384e882930c145f340ab809202ac06881490e0520c606c883080d301a40ce472b80361caa1bcc37910bd1d1e5518c010946301a326c64d0e8d25ee6059339180525c621f8a04821f08b4087496f829e0d3a4b2cd0522cd192611d86490bb9258e9a1845a86131234078932a811f023c5078309292d25362c285c29297253c1b948f3954612b460248df81fa2a8a42eca7307122aba42ad3830b85214e6828f3c903717d466c473f8e7e44b23f4c1d50eee1bd2395c01903421fe2370d54f253d1926324864d07e10bfe10082fe82a305444c2453f81063da2285c6a711be0cba173c2e7084d126e45d885d28d512661e1847c891f0f14a77442f8e1a005a216c78d0ac10fbe0cc8a0686b30c8461942e7911e1dda141c7650eba1f5a0e2d5f70f7e1c32072c1ff0e5502560e781c90349014604b800500a20f7407280952a5a197c03280430f32126405d85090112028413b854681cb0254a968065012e010c028879909320f6c00280e504f238f4956949b0936249a072c0511ba2)) (q (ReplayFast.packedGroup 6 0x108a1c8ce610722461a1abc2cf06ae186a1e3c57b1eca169ca5b439191de0aac0b641779f4a012a086c11d02ed012e02587230822012c9d0804b0e4604341fd87b70096381c2e9862b0be250ec49a8704821b012c391810d059e012c150827507f61edc2e9862b1c0e17c417c89d90bfa19a438287390721043602583fb0f6e174c34c822d24a6043caf8810d01c613043b083c68983174c012861b0c6e1cec260469987a6012c169801d05420fec2e987230c56381c2d985f10c9e27644158a25290e02dc17a464f8f6e0f7446c87050c7b07e42ca462d8206040478e43fb80960fec00b87230b2d17f605d809b09cf3414050442d8aaa339a057d485015d10462cb801687f70fec9d0804a87f7012c15082fb07f610441688025085a1b942f985f12a9a576449186a088a7174c222c75d0eca19a2216c7190e3e1884497441182220bea1fdc04b05f6174c3af8767126a0f1e3918668876335b4a42436195162a945588aad26722aa21adc3c705ed070e0e1905285f7472c25784ab15d109c62bd93fc83b747dc16941698e0a245a05ec2d10ee21a62054cb69017a3302025c04b05a204440544105997e0c1c62540a984e202a4209804b05a209ac4d18168815302a44ec82750492012c16883bb07260e340ae8a3301fa214c7b640a98152012c16682d1260a04141dd83d1078a218463e872f142626f2082c04b01520f44166930504b209241dd8393078a05744308bc327da31f408281011aed070e79a80fb1f8d05764ca8a7a817b070c63d830f15a5012e05e80a90096076c16782ab1eee057411680cd2746236c32f8c07146212544988a3684e30aac13841db822205760ae80bd04e1057605e82aa826327544e58c8d0e5a0c1c62140bd82ba02f417d81310bb202a4025946b03b603342b8816d05d5076e46d826f03b608b450b42fb8262176405e80a90096057417d80cd28d615c44ec82ea85f7057405e80a900960bec11688db071a285c13942fb91b62844a47415d826202a43f54131817a02a4025815d026208b446d92f4826302f40ae80a9009604c416782fb03b504c605e815d02da02a446d826d04de006416981312135057605e80a900960574116824901120e3446d93a90b11057605e838d0152012c0ae80bd0152012c16989d9071a092404488db04e6006400d8131069a17ac3fc8591145104c627a813085f70b4c274909b02b9076e46d885e82bb236c3ea82730036019c0358a11045613a42968ac882630ccc3278698817b05742ec80bd0152185c38d839506820d84132813082bb012c292815d017a02a430b839506c2076c98282d3252a0ec4062841305d5076e05e839506c202a430b82bf0761057602580bd0a4a0e5427a909a817b09740548617017a176419a8341026313cc48c930505a64a5436287970b8608040fc91df03b60d6a05ec25b0152185c02580bd045615c46f5813114820b4a098c2cf05e204c205ec25904b602a430b804b017a147c17d930505a6057494a833302a2205c1adca4316750bee15e82bf02a2222a05ec39304b209d412480a900961644936851f09ea158c410834d017a0b4c05d82fb0c5a281449c93ec85f7281c2578ae715de104454840bd859e013c05e42f58b1e265a054c3d3004a0d6c02587b701520bd4a1d827085eb0d6c17a893510a10bd61ad82719eee09ae60384af1545099e8fb9234826711141e640a9809600941ad87b70caa196c4e080a927fa197c09985950ee60b940fc8739091a114c1754133a7fa092404493270f6e16443af826b12e2253c1008db109121aa2054c249011200944e0835b00961edc0548595125e0b940fc85ff04ca099c17d848d059e0fea054c249011200944e093270f6e15942c8875f087e1fcc56b80a90e5609c2054c43f004a195432d894f06c21f5c17a8a3905e204cc0d080a905a5104e51e830b061a2baa1b3d3051b3237d21adc3d300960d6c1558367004a1edc4e0856f0ee650ec39c89d90723345c17543678cb60094155825d0bf2012c3db89c129d90d6e1ad804b022227642b78a2486b7012c3db83dd004a0aac169825b04ba0afc17883a50fe5012e02582cf02220d6c02582cf13b20ddc516435b86b60d9c1c843fba3ee124a1c8c38f13a247321b3c39306b70d9c1ad804b057e0af432282cf059a08ec32e95f7072235441d8c34d238e05421d2c15111f90d9e02582ab05de0bc412c825b06b61efc15f82bd0c8a0b3411d95f707ba05441a6888b13ca08bc2b588bb23e647321adc35b00960b3c15f839105de0bc432d823b138247348f9848d13a23664a97925b0a2e17fc1b343919eee360c51e882a86cf1364405435b80960afc15e83dd059a08ec155825b04ba0bc43f988f502a21cd43b388fc82ff0aac1c88e04826304c40ef4169a14e451c14a8f6c8263051c0a6870281a30c8c30d40bd8492022411d82ef04b60afc09840ab99260d6a025c4e70096033406282d106ee24d49d480d106ce05a4055817f06b6569c05e417f86c2236c98280e911de09cc244801b093505a606682d1004a02ec1bb8139066613d40a584e502fe0ec43508a4300de25542a18545085a4a52055c7d511b600941a683b10bb21c24209951d012602aa068c04b2752139c06682d10cb61b541ea929b081e03440b4836785563ddc59e416986ee23bc84d85611116) (q (ReplayFast.packedGroup 6 0x4bb4aa5894727f638dc2764135811a552c30b884d045a02ae66580aa81a30d34068852708160d34aa592ed05a604d441385050a3a1e2c4f840d1845a0f346d180e301a21c021e6c0bb07990ebe195838d009605dc14f806d075e0eec16682f9090a31b45d34485853e0be46d2939313b20bec41584538c8611642b18a24875f012c6d280230faa05dc036807306ee0d3416983130c8a0ebc2118ba7159e2f1462e8157280e087c9ee44239b4a4e4c4ec8a2905f620ac2b18458881702ec08583cd82121a84126812c875f241c15e809100260cba195c33d004a0ccc025829f0656022c27a814b0d420c04249432b8096011403693930122017c2468da1029e369427a849282ff4f340bf4241936e0cac12087fb100e0f341d788ed126d0f3622e894908d636d481043b187b2257c49e439985f20bf416781d686eb21c424643018e6e0b4a036c02300da18fcafb806d06ea008c02580510c2e0e4c3f6874b00a2023424285f728e2488c3cc878d053e0194180839907620b44062810b0efa0d321d8d5f125da562a1ccc051105605a6062899880db008c1ba816900961764032806c872f0f0cad08a0682d3012c011837502d2147c025806511b6109430b8051072605a428885170f7e0e5c2828107012615dc29a8a0d03a90e5e02580510c2e0a7c199833d02a2031440b82d30762024a1bac04b00ca008c46d84270a3e099a141c21f1fe5099e7d282fa838b3e944ec419983320dba0c7c2bf06b505fe133841882d3236ca29406d91b651ac03640bd87a2063a011c02307aa012c0bb80bc827f345c16940bd8046037c011804b00a2022c14f8527017a1bbc4488396817b012c0118051011602f467e80bb05a20314126802502a102f602585270a2e01444a083748047012c028839302d204fc0258051004605fc05e8ba70b7e060a05ec04b004604fc0b4817f0f0a014414f8ba7030602f43c6878529d905fe028829f27260194180840a82d33e94011413f809601441c981c50096014414f939307a605fc9938da5027e1b543db81690f1653b20bfc7b72726007432a865b00ca4884141813f07320e443ae817e873318f46ee41c5809601441c981c4872322d43b942838caa196c1c841c580a20a7c9c9801d0caa149c0e286ef0fe61bac26784db0a3a4fa40158209008a1c143688504838b4e4c03281c524420f4c09f417f91ea1fa2011c023009605de1c98050817b0b343b8863d05ed008e01180bd07aa012c6d2932705f502f601183d500964e4c17d80bd13b205da05ec02305f6012c9c98419017a164424940bd99de0bea040c5cb09b9008e01180df0096008c9c98081264e36940bb4081803a012c028829f00461edc040817f13b20f3417c82fd120e0b340fc80910506165400980450eda25f2011c0810096149c028829f0dde0bec0458561072e008c01282dd1b4202f21cbc7f30dd6136c26786a12a96147216ec1b9060e28720f3c01d1a7e079a040c04b00a20e4c04041cd8926366416940818096073404080510846012c16e83d5072d0b76211804b04ea08b4032820d0136374475783d30ff6009467e8e3f022e02ec16780c50d4209340908e2902560d0471d8e511cb60e6416e43918ee204fc1c84423809601949c9840ba44205de4158a250aca22ea040c04b00a20bec1ea82fb0096073403286550cb61d2420580bb05a203140858109004a178c09589330eda05dc72d809b1ba20204728440b8caa196c67e8a2507231dc40128176839b012c32a865b104609d414f81cd06020e441cb809b19fa02ec27343978f6e01941cb82d10ec257c44a843978caa196c0128177010d0e463db801d02fe27640bb863d05f907360258823053e0c040e683d306eb0a7c03286550cb600941ba80bb0d4224cc205817686eb009432a865b19fa0b4c0bb84930a4e0ec405b84cb117507360258823053e0734180c8230fda4f340c141cd82fe012c0e2c01d00ca149c04885170a22011438285050eca1b020bfc3dd13b105de3af876712b21ddca29404b82ee012c737839102ee461c025417782fe1c8c0bb811102fe174c22982d1004a24d4aa685970c56381c00b85f30be21c14aec86a1010e248a0bfc1770222033416882cf0096319473081cd17320f1c0e2817f0e364ff424e8f7704821fec407830111b6107449883970f9208b49418d170aee26fc4d991a286030f1c9d48300838b012c0bb8111059e39841e382d118ca033449a954d06ea236c498822d0a4e145c28881c5084614142bd88ef06664532211c5770f9217b21bac04b02ee04441678e61078e19541ba89352a9a4ea411687b71262389ca1d85fb0cfd0dd608882cf078e24d4aa685270a2e1444211839527fa1b544da837506661412211c2cf08450c0694d8300810b00cc04245a7878e38121c8c5f30e461b920bbc3910e460e442e98597294e05da229c2a11155108e1e3857a88431e7ca3f441199ca10820bbc3910e4605dc208839082ef0e4402581770e461edc9d082a10ba600743158e070b6617cc2f88e6f0c9e317421184530e0a19a42ca873903f2239c71b93270c060e345e284931a7e4b5c1a681390a3e06dc5d14423813610ac21c8d348723012c21183908af723bc15544c18e662b0a141c6550cb60f6c4a7828302d10f1e98283c6884705dc0258e610a3e0feea9780ef01e6) (ReplayFast.packedGroup 6 0x3d52296c2592799142e23584691afd13fe3c38542885310a434644eda05a3c8414a8fdc89cf08044f8436986d2073226dca970ab22a6a26ac43f04e5132e12090b322da0a3c895449b9376126c5c8419983322f345e985531791076e92581da898b349c4cf448989122c1c2a98b12893b2c2c58c8adf0ae62be224dc55b184904c62bb895d11c904060808130891315642a68b0c880b19542024485813a027c88f44738caa1d9c38a41e79422079a0ccc55b0331115611c89c0816702cc2f54077800a01da229c38f132510b63db94ec884719e44fc440b8c8214ca1fac56b09a90f3622a85b4879308f446043b1803a001453443af803a00144bf43a5803a001451a43a1803a00145004383803a001450e412b804e04aa0c8c239032105e61c18178872317544414361811a24b21acc7f107410d5e11c890a866b08f4487422187921fca05cc1ff040e02e2080c10302023c8210dc22104350cae3db856509890c0643289dd11750bee2d986ed2a9d0bce9f082630f220f9a150c783109109ae8598d4722cd09064b290b2839b253c3ba4047808e26a44fb89f5009906662af842c82bb2a3c57083bd1535043624384890f0a18f2054c5db014f101c41640a589e2012a009c08302ee0e3c053801d0096176c05487210e1e478c009815d0d7a547432e88db0faa0ec4322870d065e02247148d211c9a36746e88e3b07ea0294086415d871e012c1e9834d25ae13c427f40a981060e3c1c980a7003a012c2ed816d07ba02a43d983d30266478c009834d0d4e13c417240a98cba236c3ea85b52b5e1b5a041c0830c62012c041801d0bb60a8428491e30b2e18ac00880170b6617cc2f884f101520f4c0e640a99c0e176c4c8864f186d020e053804b0bb602a4028839503321af4a8e865d11b618d432086450a1246f416983bb07a20cc4120808309e2138423c8bc327da05745058fff0c26157c504415d86c212a43a34083a3c6003c212801d02da35c403d841305aa47bc10083a109e2057430980830b3505761b0815d00fe0bcc2cd4241a3c6003c8de8351260a05b41378f7719ca09ac21384f1048222c411f87fb022e26e4179915526ea449a179c6670abe2152120cf2b20aa10d4828419981520e54053801d0096176c32a83d3129e14248f1848f21360d6400887f30c3619ec9e6864f1c2102a60548199009507168a88461200102a6054838d0096176c8f18011001e1424053801d2b0609cc2d8881d11b607140e6c3910f6e099a0e2c24901121d7c3b38705087e23f44ac86f48153012c0548259033102a602580a903334d4c15540a980961424054829f0096176c16a8275014e46f40cc82d3260a529c5b5959f0c6a13c40e681c5101e1fec11f88b0839b444c7f784672229071615c8235013a3fea0ccc01d0096176c12d825d059a066413340a984b6097414f804b04ea099c28480a881ff1edc2fc94ec8153092416a80a7003a012c2ed80ff237a06641dd82cd07a60f143ad94a7260a1af436b86350c8208040fc83a1078e13c42ca879d015205740e28241101e1fec11f8283039a269c7eb428388da3ee2120c2b9046a027481284312041071678b89a5038a07360d98bc2838b410c823866b1e5105760ae81c5101e1fec11f89a72189057684f911d1ec619ac89040a9815205740e6821f0482154c2af830f179509065e18c7d02024cda0e6c4af16c9071615c8235013a408a0ccc3dd05a6191415f82f10cba170c3db83a482d332ac6cd8c2881ff012c6c683d105a61914a49875f0ece03fa098cf7501fa3ff207fc3d304920224466843f0fe60bc447e40d184b61c0a05ec473146d029e27c804b8096008c036c2a500a1008e0258051009605a4045808d017a0d0419f8023019a08a407f4023817a0cfc0128335009605a4045808d0bb20a7c036802306ee034405d82cf018a042c08486a102564e8c46d95f728d6029c0cc91df026222142538bae8263290c5e189ef020a157c0984169817a1ac4025829f00da008c039837702ee0e3419f817f02d22e9c3f58043059e0d6c5678c5d178a130436e81570f3e0a0a0b4c169009605fc05e83410bb20a7c01180d10176010c1679221049a0d6c030805f28d627640e382ea82d3012c6d280d1817a0cfc01187ea817b05a40688025017a1e643c68785071a012c0bb806d0046041c9c9817f038a060c5d3814f069a0bec285822b06ae4fba0e2c025020e05fc3cc878d0f0a2c740a789d282ff004ca5d4169867a0b3416880bd0f22012c0bb829f04ea01b4011951d0b8a05a40c18905174e20ac0bf954b2be252c4512417fa726114c17d4169a74619f40bf882b05aa090409ac4a7092212a457b40d1817a1e6402580d11b4a0094045810b02d20f341a640d180960b4c01280bd0c7e0e340bb806d004603441a68135120a0714046808b25da209caee41c582ee060c5d38422826b1f543cc87850f220af41798acb0a1607dc009801b0122368c49140d1817a012c14f833306021e3427284f50a82073205ec32b071a012c14f806d00461f5430b80d107a20d341cc8107272602f405d82cf2442093400d806100be126c19781c70a5a08ac0e282ea817b0f441c680bd03ae08ac24691cc81a3008c30b832b071a012c0bb829f00da0ebc0468cf90116158406882d1059a0cc409a84df0816368c071876a8817))))) (q (q (q (ReplayFast.packedGroup 6 0x176894805d007243b4858840f22b61744389846b1efa401c01384b8881f0174a34840f22be175c8fa8461200d103e2eb8e7523ea044400e875480bb42c401c90ed22ba01748948277081e456ca348f7d020610cc914440f88563412201c1030bed01be0258346807342c4894803922ca01bc8ad84370c8d08fe9fe82cf078d01be037912926a63df407d858680df08fc803806f1efa0e64451423f80de3df49a9846b22b501be039806f00720ac432790b122ca44a4656915d1ad21ffc40f828f010b0ac404282d511dd02161888681002501be858803922ca44a4656915d00de17fc2138d690ffe207c039828f27fa476c9e482d5078e1bcc18886810c8a08fc0428aa2847f17fc01c9165047210ec8ad85db2926100c51c4085a16244a401c9165051e12fc99e82cd2922456201cc6271efa103c8039129216200e41468085100608fa042c64b22b6175c894840f200e189c7be80fb21620a343e8865122ba015c04284f920b605c42de46518c96456c2079007047239d4230875522bd192e207846b200d103e168834d081e3df4313c2a300a1103e2e984f922b642c4894828d0ba2040c21c95d708d2117402b916322be45740e98005059e0d1c20788ee886b172c14a8d69086a234a2fcc5cb11a64d722fbc4332bad16f645e91568b3b1c8c962459782b6486c2d343d7804e025a1ccc399012e3ed4858829f22ca0f5c89490ed114a20142778ee122b6161e2849006873300141cc43d787ae43b42bac29f00a10f5e894828f0b96179c3e387cd086e4574478915a815325642e240a7804a21b4072409191f60242011c6d507ae196405480a7004625ba273c7b30dce2492197c02b04be0cba053c65907ae4c9c053876d04ce033401391d32b95031e0138110814f02a406380cf09ce029c06383d7008a0a941a740c787ae479c360896e814f19641eb8025014e15d406780c70cb6195436082cf272a07f431888ab0dc60f9c38b899e8aeb0f5c2ba8b7a814f4be42eb80a681531424054457b800a4b0404b80b08a6f175c960453385520142298c2750a33014408d45118f121e3c3b944e7829a013a26bc7b50baa1d74328868911ea2532070c533087210ac0708ec71cdd0c36186838507d9114610f86db07121672211cf09196d106e045805087570144088439f80a204521ccd35300950d061ed88ce864f20d4463402780a202341cc862723c6009a095c02512be2672013c027068217b2013c3990e2e0e6401387990755009e028808d07320c9c01386210216531c045802b05a20092013c05101d2022c193810b004202ec0958399011a189c013839f075715842908d52873f1e443be8928864f01441cc8627011602341d58021004e1c5c20d8731064e0e7a20dc051073233f41d580270042024c20d85b90d8e1cf422c441b99fa024c3fb864b0d8d0eae02883990c42189c1d585e308a21b8c67e8005115a19721d5c0250b7a0014a534399a8d200144098cdb0b2e0d0402882a50ba61b94703865d0be217cc1cc80051a021c143b894aa873301442b080050cba022ca53893303b61a8424943558c8a0b34497865c8683037c00280170a4a165a199c5d311ed0c06243848d040e0c0218ace0513fa09ca130c393071a012c2be8d1106660b3c13082ab0b4e0c542938341252a345c33889ea86830eac70843158f7a0c540ea88cd2baa284403381c7275d098619982d1059e012c688857d071a4e4c9108da5053e018402f80651612071c1aa82610d8a222a199c04b1a22194c1c9801d07320aac1a085271c2219c41d583330942013c4eb841b06ea2c940f6441b8726149c155857b0bfe14643818a150f510d061558d110afa195c1c9838d0f7a0c540ea88cd087e060c33880190b0e20aa199c65706820cf419982d312a6366412e93eb04b61ea426c8426875737fc8f9857a8733012c688857d0ca60e4c00e9393053e0e641d585270da220ac6d088bb0ce2108c9fd925f0f5207b411786c50a3212040d28db10bf10eae688857d0f7a07543388da110550e6614f93930096344432b8393003a344c34687bd0a4e1b441cc8331067e0f441d58da11176108c26c87a88757149c00e8e11084637fc29882010bed0e660258d110726344c34687bd0a4e0a7c00e83990d8a1ea41aa841b1c210e6602582d31a220e4c689868d0f7a149c368829f272615f432986570d820d3428884d707320eac16944d7a3ee360c29b84230f9d0e661cc84e724090eae1d584d703ae14c470846d190f64f5a360c65900951ab6625830515dd0f965fc8b8315460f9460546a98cf22efa34ccb3f060a29ea026cfb1009a3c8233fcae315aa25845774411a7fa104233cc55f0aa62eda335c5f3186d199e0028b6509562d8a327c1110c7b001431bc509009518d600286018a2a012a2fec5db009517ee5dd8cb10a9e32fa2fcc393125514461c985270a0a1ab42888600858f0b1c01545f78a2214143b1890c8bdb0014055444380620a22142c583050a07520d1c631131e068c2e993c708861b8c38245eb8b52239a2e2c777084d11ce3b684728b7f262c15845b5854214722cdc3fb06cd14f65dd84ab177114de6cc85370a7915de0029269015515ce5dd855f197d159644e8b3c8167069409680b28a933004603897b1705089610a822480e3152403888428a6726b44708f4304ee) (ReplayFast.packedGroup 6 0x14340802d211a40f421a8d6921021ffc40f80fb0109049e9a9907b000a1004093908100ca11ac9108fca824f40f483d80f1211a1a0482b81198082172c147824527162f42080c10108d63f2a080c6530cae04043408383000a0b3c81e90570ba2010408c8f37020605c41468b371546015c1219041005a42043ff881f010904660209057020203c4021908d051e10ac2ef85e50bce11742e190812082421411f85a7015a0a7c1704101887210dc79b908d01e340f4a34907b1b8a03c4235846908ba3f2c84590850c86345c29a83ff034503c6a34907b20ae0a8c82084ef0ff6201c4078275004e00746e2802d02023f2c167904905ae36d411a9081210a488c2f9864301e10406a34846b20f503fe24081c70d4903c62e983330cb902e62339084816f02dc2af8559177102de0938cba816b00140168d3b04c102569108da500be01840e3406784920224508806700d6071a034c68d0ce21d02016c68b0d1201a405d802d09e2001427a82d1003a1d441814069805a13d4344868b016a01a447e815c80e31bac26c4069800a007434583030d121a2c05a802d0ee213cc2e980b7000a007430f84f10b7218542c1809503fe08046d881c910b601a434f80b90f16253c1e28275136e0eec3148603000a00741a583771f6a5654027807101e102e634580b5012a07fc34485d30c3e00b43b884f30b0616e46d881c900d21a7c100885b016e001400e84f112b60dfc3f880b902fe4e4c0d040b9800a007430f87f104ea26dc0ff83bb0c52180c1a581cd06ee03c2034c20110b6001400e806925421bac8d6801912b6213a04ac02d0ee21a2405a868b0b06185431484f30ba60b3405b8005003a187c278809501fe02e4a408137081e013c08c81cf0b22243205cc583003a1a7c05c840f009d03fe30f8005003a0dbc4db83b9077618a4301827500d2121c1a583d106ee3ed41c680f181e212a4682862c81e3001470581d0812b174c04a40b7816a00b427886290c3e174c344868b000a007441586431b62170c05b80958ee2025407880ed8ac6149a04ac5830b9a18543758ca509b253d467081ed002200840769481023202542c88130816f1a2c05a8689000a007430f85d3005a13c4415864311fa170a05ac02d09e210b2016c02d0042004407f861f0ba61a24002801d23c6384472e80ed06ea216c05b82d3016a142c04d40b5816a52040108011000a007408c83d1045d02a6325824c805b174c344868b000a0074181802d0152003c8f1814f029102a6501814900f314246c6402d8d16001400e83030d1200b42849341093900b63458005003a0c0c329868901fe18a430f85d304ea00b424e80a908b201e40348e1109420712054c2050542149a016c6530ba61a243458005003a13848f1800f005a1e2c3ca80a900f2134c0ce854480f3194c344800508b2121c708402d8ba6478c016945709c213dc32986890cb21a2c002801d12b608140cc8459009a04047088dff10b247cc03489590c360b2439383bb0436247454b8b0716222a0c5898adb15d208940c380790f3e4cdc01a8825090a118408f88392191086e252821b0f462bba24ec957085b0934109c46b01350716002801d02a1052643e8956827f366409f40ff8cb21a24345859503f607d428f80ff02ba160c92185b9077605240fc81f7042618a430f85d30c06001400e82d1059a03c44c0885b039a1adc0809469092503fe28f868b0b2a07ec0fa861f0ba61a24002801d02ba173492185830a1a03fc36884f9275e1a24002849c82bb1a2c002801d06050526002801d0c521a2c2ca81fb0d561e2c0e2842d0a3e07d49d7861f0ba61a241818149248623f407884f902b910b6222842c838b0eec35586d90a3e1a2c2ca81fb03f207d410986290c3e174c3448603000a007432c865306060b44166894f0d1e1734921858313024c1c078885b038a1ade8df81d0838b0eec30186b706ee3a440e246b7869613e424941c59f6a0cf48de81c48d57147c345859503f607e40fb82130c52187c2e986890c06001400e870d12b607542e187e70fe21aac34785cd0d6e255c28486d707760b340e6945701e24c1c8de834b10b60ddc0e886dd038b547c18288b128ba071236ed3991d221b6c24b8c6e8daf1a2c2ca81fb0d121aac368c5cd06991ade2e98005003a187c345859503f61c342e184f90d161654344861f03ea490c28f86b705a203c44e146b78ba61a2c2ca8005003a13e40fd868903aa1f9c30f895b03ea490c28f93af093b03c40aecb3b148612a40ae41d183a21272102c7f1040a490a269c5b3248624542694371840e0dc44b64237846e5282357c16306d9192e16884fb09f2192c05d812100dd192e3cc87890d1a192c328c08904920f6c1eb84f924ba02c2325c61f000a007427d878f0f2a02ec28487a9024213943574627a442135e0318532888b176426b84448c0f039c1cf45f78f7a4bda1fdc3fb27d516f632782b08a730f5429c458783364a6a273c55f157112fe273865c897310f446f40f181e210ee4fd8e3687ff1a2c2e98005003a0dfc2c2880d0c5d0e6629885f5011d05c614695d680bb1a4408f8711114e3d640a086b70f3e05c41ff40398c624b040584033a16200e4876805d22ca09f42f383991efa00cc21e843a8733017401c83990a6510ee894842b8c0e1f1a207cfb50695)) (q (ReplayFast.packedGroup 6 0xd4c143860306ee09241ed8e5b0cda1bf41548bf480df0c4c1bb834b00b313dc000c0890002016404d8e3d050e084c050405980b201bc04dc04b0002180c69d406f8002180c04482490a660004301808904920f7415780b124a605b2000c09b07b20f74000806f00b236142328eed290a0b4a037c2130002048415b824d04a601ba02cc0bb0151000621680010c9601646b08253013611bc2328e531c9a1dc44254253805a194202cc64b00b20cdc04d83db07ba0cf412b8acf04a60f4c2e9946b09ea314212bc33d01120924058802d07ad094e044839b1ac901660139252800300041a180010112092419e82a91d1e00ee33683408003022404d8e571bf213bc40088a710061f7c3fd8117100e203c13b839d1b82095c01d8d0307a20f4c16f8f0d006e0b3471a809d05ae166415c800900b200042cf85a30c7218ec304821504a6228421086b885bf022472b8df904ee340c12483db0d620ce419f8e7305523a3c08e8353062e202418c8b7f17ee0b7c34b81b307c6235a12bc0a91b09028604485e70136048415b80a1049a0104122864b0ff6362c6b2880706a6095a15bc0a9056d0cbe2fa86e0864b08e4341867305f614ba186c02701c601440d685e2860f21546054303860606d40d990148607230c8ca42e196de2314a6642dd86160dca161c2191a0d06c60da81b1205d0a8e551849718010a862789070850313d49d2427b880e0d3a12bcde30012095a12ad463001226aa121c64b133108fe30392f4847716b411a423787ee08da117c5c917a1089e10f830c80e317040384197832e25da10dc6570bf904ae002812a8397072c325879a817b248405e421184720d8a0e0c0271131067e1ee88ae82f3073467840718b6601c20b8c23b101505960cf87452a3104c62578497193d0496a7482b0820b04944f18171024a001432f8165020a0844098959b0712569410f821b24ee0d7c42088bf02f207041c682b10c06147ca938c40838330bc6344179800a084403982db0a3e31020b8c125000a059408282110262566c1c4958d13c65394ad14165824a00141e9822702620494002865f02ca196c28486c102e1059609280050196197c0bc86d505ba009c04583d3000a04ac0b286350b0e131415441798daa0494002865f05ba04c41e985110256196c16980c50a121b041a7899902e300140d1413182621ecc092800505ba197c0bc839307a607041a782410252192c06580c5133214e415882a702e20cba0bcc6c902630494002810502f2563409886b1045e0e2c1084131824a001408281792b1a15641178211043e0b7432f8393047e0f441e284ab19062eec39781850262090ca57844b0626552c15a42438ab211f2098c0050176032c0628235295e4e7c098423f824a001432f8393045e084413a82dd03820d3c0948241019603142f18235049608fa120c005044d08be09280050776086c066822782560b4a10dc125000a0e5c0824179843604940028179004e197c310822d054e089c06580c5275208ba11fc241295e0dec61742358dd21d0a117c249011216243fc8452844f092404480270f7608b4002805b0b121ba4217421b8e4605e609280050cbe0e4c0bc4211967e0c1c5b241798f760494002865f0562022c15486cf12f104964ec812502f218a400e839311aa53420bcc1ff147e12b40ff8a3f13b208443da86ad0ab2086c3c0822725121eac54883d10d320e242318255111a2b540bc9545158d086e4ec82110f6a1ab40ff8a3f04364a22112c5af0a4d086eab986988423276409282059a2607320ffc9d9024a344c0e8c7bd0399073e1c68448839b00b434641c98c520e4c46a41c58ce206860028e10833b06748bd84331f110676218843d1f0505ceaab9406825704ac0d082cf248104ae01381a126a604ac17881728257068407382fd0aea01440d082bf059a0f740ce823b069e0d1c09485e305620a9c4c485d304ba09640958210834319140d082cd038a524c0258984838b0b3c1d582cd03920b3c0ce8111068e0d3c0e284f9290a124a0e4c1a10c8a17f432e41c584760b0c4cd41a3aa220ac20d0c2cf02220b3432d819d0c8a08ec013805126a6022c0258173069e0d1c0a882c306d213120cec6d5123105ce025853282e311542fa8347064a1fca0aec4550551052627b804a826f17cc016859c826357b48dd8cb681f72d8c53d84b716c903c6834843720e502e60888aea810b021405c804b20f611ac93e8fca817302e409880fb01e24be404281111f4904c607d80f11e6e40f409b85d723c6003c042813100ae42042f984270a4218aa09bc0fb01e23cdc2eb808504ea09ec4559040826303ec0788f3725f23f2c07e92292079049e2928630817303ec2eb91e300224be47e580851b8a13c4292908b0c5654fc2f888db12820cac45d80b881f703ec9a98f36820309d402840fba0ae03ec2848fca81f7423407d80bb00e60214088843d0d0a2baa042d057010a09d40938f3705020a6c14b9041211a419c2fa859c810b02147e58509020241ea042c127010a04c401682aa826302140938f3720ae03ec0028aa3026e0b3483a813107be4234833868b0d121c8c6788433210104de8209057000a41249198172810b021432b8005003a3714098908d0bea1a2c34492c10f52160c391834a8263049c79b8005097102160938f3720ae) (q (ReplayFast.packedGroup 6 0xf8c058909b0baa15ea0a6c38707122ce2027c2b7028e00b4028837707c602c42fa814d05c209b41318325057e013c0c843258f721ba431185f5005a47bc19a837084db1ba4016826d065d0b860a6862306ee00b402883e30162001400e868306420c9215bc623005a01441bb83e30162001400e81f7029a0ad450c826d8c461ee42fa8334829b188c3dc814706ee00b402883e3016217d4002801d04da14bc40d82c107a20b842e14147805a01441bb83e30162051c2fa92c4828f00b4028837707c602c42fa87b9028e053434383f104da14bc40d82b726b20f4412b834687e300b4028837707c602c4374814d028e17d401684e913620f44137832f003237221f1c4f909e24be46c6425f84be1aba0bac07d042a210442287e50fb207cc664817487bf1f8c0c743dd82564c5a1edca99162e2bac542956d16010f663068aa28773193c153403f800a00fc647439d908e0bba0e5c1cb1b490e6e2af8892809f033c0274397807a220440187df0ff6219c36592110aae485a1c5c489244e0e0e26d855b0abe2c4a1bfc4f70e2e1754016857a86d70c3c546436586ca0dac1534375887e09ba1b9c005003a1a0a0dcc2d5037219da1b4c2a90562018c26a40038006513207bc00301ed07ce00181f28633000c3e542fb80061fd2177c0030efd018603093d683230bbc0c842ed89560e0a0e3c6712b1e00647d780110d1219cc32b91e305da398408281c685db00149c941c78d1219c43a0866f0ce600140e382610561071e1378318837719cc17d92af016101a603481bb000a007438b83f883771ee4002801d0ca60b4432b86e300d21c94150834680d3001428487b90e460bb40e381bb25ee19bc034872307263a9c18cc0f10545071e00285090f7253240dd92f70cde0c6408280951cc252042129585038e284218cc7b90376532497b8509038a53240028523275e57240828da51cc1072e0e593d6841b0c643b7820d004a1ca218cc61711b60da2106c3190eba08321b4c7290baa1b941b485c286df00b431543698c8208320e5c06100be072a1b1c4730d9211dc5a4407780ae100a01fc027000a174c284804b054e17d401f86e500ee063a1adc6d30d8615fa1a9d43300620d021a4c7a128390d0e095930485ef039c12c838d29ba33e417b802713110d066af80570fa50c663b7802506310cce35c85c70b9e43447ef903b0fc2433a18dcaeb162a2a146fe8b0085570aac47782b080030004a7543198002111204ac00101290c060008300862f00042e2426180020982142c00105090c2600085be8167000405942f580021012173c00105e9071e00081c685c300041a442df80020b9a15cc001085d0ade0008648855f00042f4412d800204b214cc00105310a86000841e851f00044a04287800225420c8c00103210036000800c84fb000435a427980021d5213bc00107f9096e000870c84af00043534253800219a2126c0010b1109260008da8846f00042c242138002160a097c001025d083600083f0841300041bf41d5800207520d2c0010349080e1e8860483f708b43df41a1843e32ba0c7c0010d8d062e3c5831a81570684055417384860142090c2ed2581008600880208233172c20a40218042063a068c0d10c49045e062874281ff00041c986c907aa195432d84050c42246a078c27500a23dda05cc67127d60c22050c4f70109026e34280b880830284797935320d201042349070808340dc0508f2f26a641a4020809b0002028479780270129010682690730d0a41cc0508f2f26a641a4826811920d6026c000904d01423cbc9a99073051e41a402080f108ba10ac83685df0c864a54a4080fe8143028415080a10a1211b47df40a1a0d20284167904d087211748368113a52a0376982810481530b5408240a1a0d2026e2358fbe81131b3c4b7406f8e5e1e9401a8377139500d6a228035119604e44198a210695017612d835a80b3151c73c403b9456385a000c001041a07ec02c803b0a12044a02cc0010f1207ec70c403b8f3200ec3c481cd0002022412484f700b2004c15440598f3200ec3c481cd0002022412482090f2a175c02c82a70e4619ac3154059a8d2000201dc3dd0076041400081fb00a213ac02c816d09e24db44f0405980a224d201dc03b00b2396a01dc00100761384728403b8112374401d8e5704fa01bc6ce803d048a200c3ef87fb10ce000434886cb0992485c2ab84f11ca500ee6e8806f1b3a173c01e803b1c7a0224301809b28fa220469087fb1002201c43388a7014238eca378e510d22047c3658f5f098e518c3cf805d02e63a62050cdd100de367404d88811002229c40187df0ff6219c08b8807011200ec71e947d1a42015430185cf007a33ec08e869326ea028472886cb046e1324a2f92171ebe518c3cf818b00ba085417080dd1b690286270800081370004a3484ea80df13e4000403b80020ddc01d8e5700de026c72d800106ee13e46ce86f70112374413c85cf11021fec4008117114e3d7c728946f1a3638ea04dc03b1cae1c5c01d8e5700020ddc037c08904920d04a3482a680770ddc000808904920f640fd82030c060a1c0378e3b0076026c19c82a91c7e13f420e86c90681026e301806f1c7600ec6ce946f1ca2396c2e386fd1ebe22dc40284831ba100ee1bb808904920cec154803a80df000403785030112) (ReplayFast.packedGroup 6 0x2ac0eb80b9131a196405b84a9070500be005804d005a142406385d709e20024292936d24ea1ef4960810303f208dc902872703fe00bc32c84910c9a2bec549855f093101360058509018e175ca3484f704ce149431881030bea044a005c4f109c200240058053009a015435e809903ea33ba02ac543110e1502029c57d0a82151410092651229002e004800b00a6176c05591e3053a37fa029c00b009b1454133400b89e2147c292800b01be196429284f109ee00242ed935323c6004445d810d009a020c158404d8826151c009811a8017002c00285f72afa1ef4082802f040a124457d8a930c9a2bcc2af872d0931002e284800b0952129c02695f107b62c52005c009020a002c1b385e10262014c23091af2352259c86440538a1240b49a9809a809b2f0c01bc4a70922331c6688b6d2ada334a019c4e90fba0bf2005c00b0aaa1aa2005c6791969002628484f10322176c9a991e3001e002c004804d059a00cc01b83c700aa1ef4029405584ea4ff47d94053800a0aac0eb40338bb6478c007800b009a00cc0c8925903223ebc34640098bb6478c007800b001201363b48761062e0a1c28b828f0ce22daa004c5db23c6003c0c88009006610a42ed91e3001e00240198015032213e427b851f009a16cc289404d884a1ea4338821300e236340cc403391b61974213851704b500262ed91e3001e002c16683c700121384019803791b6109c28f85210f7d00ce3c080050f7a0e2c017846d1f9d00be2548104801313dc27c802f001600242ed9353237a064401982cd08da1e4c792903120023fd47f6805505ae0462019c15b1eca141c01b82b1059a4c142d388eb06a20284019402f801600242ed8191005e0e5c13a80f1006f0b34138402f89f211b40c89353001600bc22f8fc2805f3f2478885db23c600443218457087a0b3406e8fba801700242ed91e3002213e49a991bd0322138427b800b005e00dc02685cf10de1d3c7b388b70d96201424f8f11052a3f22026c0850362047c0a187111002510c0268155048e14a445d852a809b3c9414a9030806f13dc27c819126a60024270800b005e010408f8037202e46647cb81b30b960a54304403783220e5c13a8f5313fe476a017c037005e276a01bc46d1fc100be8de82831ece171c2368fde80170fdc2ed91e3002246f4026800b1fba42ec81c90d321a237a408f86910b8e1f6c4339211098e14a428388bb02b6432484c809f088e08ca005d1bd0812002c02089e7232e465408f88810d961a442e787fb1002518c43388a72422131c7af872d28661bec94888728017002c04291b9205e047c040400ba37a10242e7802f023e002c26e8711205a20046b4402f8b9e1a440ef91bd1f8e422424f82951142215c3fd86cb0df61be4407874d005e0efc01b9045013a0aec94980c10c720e740bd40378e9204ac0e18a8f13e60af4155402f87861b2a005c69107ee047c90b8de9034e050418181af09da05ac6b487fb10ce517490884c70a5250cc45d88792046028c17d40098bb6478c9a9819109f2138427b8251236a43348d9804d210e171c004800b232500262708251204e13e484384f7236a43349a985db23c601340c891b31ad2200c3ef80371002229c3e882950b8e03f421e8255041e00bc0b7816b230200240298609063220f40f290cd11260cc48b0400ba04e137400580fd046109469a9819109f2138427b846d20563f147ed90291e3e171c6b48295100620043fe87df114e1f1421e825120261d3c0da83330c1216840048619095e575a128c4e126a63c7c0c8902909f23f147ed820f201e094427084f91f8a3f6c0c8902909ee40ac2e393531e3e0a54107900f04c635a440088a70735098e304811d04a1028e02980a3107108ce11993ba84a30cc480241d793c223ca0c8c5d70be6479c081800f0a4251820a3c2d100b5040e1b7862e815f175c081802d2582094497c8e070cb21a2c96284f109f2478c27082370be20b4c1a68011075a02bc9c28285240a080427f41038206175c318862b0bea51a4089c083054d040e2eb8005004e18c431585f5077100a60148b6d092e2a12057d3eb015d03960ad82a6814f0ea44e740a193061a7204ac18503e620dc1d34077814e41742ed80771f7a029c8fa905c80ef01dc04a8f2c80ef40d4053905d00ee173c0504077a0960a3407290650176031c00e80a720ba01dc230905f04f24182072c0a720ba180c072904a814f412c04a8f2d087240d40538d04815302a41884095a6a6417404a9065086e11ac22e904b1f7a41841678112812b4d4c82e802708d211ac83180951f790396832843d02060a6c039851505622a8a053c28d052e40d2027c1472336149c1bb80e5000a013c092857d1a22051c00e819103262c741e583b505520ac4031832927ae1ea405381df0bfe52c20c8c37701ca00140278125128603943298377000a013c0928657059a0aa4158806327ae4e4c0eb82c911f215fa0a3c147000a00741bb804f0b5616e42d9891e828f013c002801d06ee271a072c377009e14040288377119e051c05885db000a00741e886530a12101c072894a828f051c9fe804f07a2195c444837700a2398427b827a828f0ddc467826304ca001400e83d1028e0afc501832d0f51051e3398005003a47bc103944b0f51013e0168377009e0f44467814700a2)))) (q (q (ReplayFast.packedGroup 6 0x147c1df8c17025a0b6a06cc52501ae06640c88aa90a3e2a9c1ec80d8832312d40c8419994e612bc59a419182ee300a0c5d19b00fd05de0a7820282cf053403f854b1562059c0bb93af185105de25a8c0a82cf053455884ad184905364f1807e81b31b6c10f8389036e3a44043c1390776181203fc07f000a021c2af8b8d094e2e0a043c087093601fc0028b9118522ce43d7821501b2149406b86db029a0c1c74881b52ac901fe04381671722154c03f8b8882cf021c2af8555183e01fe043849b00fe2c6c29281671516147c06b8389170637f4a87817705b901fe043855f09362ac406c818b16722ac429280d705b601fc605418b842e0eec20e81ab24e6356c43b8be906262fdc1bc8830810f021c0bd86591bbd05ee0028564810f152c043817b0aaa062c0c4c6d50311062e6018aa9096a196460e418987a60caa0bdc17b1716037c5c18a8b096a19645c6417b8ab619642558b8c82ef0fec5c241678a3e2e1a024c3c5063a073cb03825f0092066c43483b282c3157c0f283c3273d057e19e833f0a09051600782f282631e040c5405d801e017207ac4a90261030e07a8050816700140fd40718f5e089a030c5ab00e1017e108929e80a7196c17a4045808a014c02883d327ae018c299802d0ba6017c40e810280bf0144016870b0e3a0ae2022c4fb008a4f5c031805100a614cc01685d3038213d49c9806101860d1c02f871d0c420d5202fc5d300a200b402f864516f2040c16480b30be20eb4129859310f6149a061c1cb05a5014e02884f900da0982006c05308f257da000c58b02be00140b0815f000a00342c580ab01d205142a581950452062422780010ac21e341fa80c308360452006c58b1aba0bb2000c1450b1602ac2a5815f01d206242278195000208a400681670e7215b41fa851b0b6e030a0b3c58b0156152c0a2815f01d206241148195001a113c00281671aba05da0b3c54b0b1602ac0a2815f01d206240b3817a8313216c3c6932282f708a40ca800d0156113c0bbca03019a07620b3c559144d030e061822904fa33d20b0c55b094a14f20afc58b04ce19642568559094a2bba0a2c4a5095a12ac2a68ae7000a32c206bc0d7000a2abc2548c0881af309c2538c0881ab1fec06b80d50f8104b659a8aad00fe301a056c3d116f502a61e995f32b021bc4110407781561584133404380a201dc1bb8027035a02a402180c5048502a61bb8027035a042c0458109025a1a82021c14500ed00ae02180ad03ce009c084808b021603d40d682a90056090c0af8d9923ee02a4124816107f5057e2cb815f083247ba0afc15f0b6216e41ab85eb07dd057e015845713ae15840af82ac80ef01440b381e70c6a01da07ac10b047a0262054c2cb12a501de085802701ea02b413a81ad0552026412181770a1201dc408935d0ffe207c0548b1f094e056c2ff8f6508fe0c4490d82d5062902a603b881126ba1ffc40f80a90d0a34148bb417784ea1424517873e82cf36942848167004e18f4697917682eb0a7c9d1810482cf01446d286030a1205d4085863501162c7c15483cf1eca024c8f981672b0505d66d2850902ea05dc31e845d225905de2848175000a180c342845d08be18dc002917505a20a0450384ca82eb01442848175053e44c4323917082eb014400286030c6e0aa20b7c9731d5505ae550830f17f905563dd89128287003c00a801102a105062e98038827715842f641358ce619bc33882692b1d046600286370481044e8ed886327f904368ec82bd05fd03f637483e681bb099c6ff8e1080b300141cf80e900b1036628f8c188183025ca4a8063055102e62f980a081470a2c1488f6a8143174c081409f95da0c3c65e409d807e044204dcc690956319a04cc5e3021204b2042c60b1075020e1068cdb0d761f5200fc01f0dc902062fa8c8e80f3036c04a40738b6216a4081405b911e08da01bc18f006308dc081401f98ae18c2005c4e109e2002c00f80310156147c292936d03ea00dc00280ab275e196402a805b15c62b9c5778a9108820f0c6cf405b892e2ecc64d887f19450156254849115f22bc453e8afb2ada2a4a01bc03709fd00c600f84f109c200243389275091a0804018844d2486014c10085450f16081c002801d00121eb461b404d95da2bbc574813b152100c600f8009005f37fc338843a803f00bc00f8266805f007c05580090ac21e44284802f0a1213842788009003e02acaee85610f221e143c680310cea13dc41d817700b6151422c8037802256a2018d46923ce016c0088545055d00beaa58c36803f002c27885090012147c292802f003e50ec06f879d0f0a15845e180f5006e013464f8cbd16ca32a42b98a0713aa0e241f6845102b21b6c9aa82e3049e20f40398031051220640879303188d013624a8ca319322d7c650855f118e0f0c0ac86db042a0e24420935505c6093c0c4887506a5007e01785250a3e002c27885090012382c026847127d6015403c831b15222bb453d8ae50f4e05641c483ed003e210409e87e510ea22fc99494332a4e183c1a04079895e311c65e8b6519522eecad2838907da03640ac80bf108221140ba803b10ea22fc0f994332a4e06a42fc8fdc80ab12a4253831a809b149428f800b026a04c457184950635002e005802f89f213c403c400b89e21424004800b28d2031c026802d005e) (q (ReplayFast.packedGroup 6 0x4a40a188a901a1011e209810500de2bbc1e9800f0502011c1a3834f05ca04a40a180d080df048403383bd020604d4397855f00de12643678389013d04862098105003a048409b8ad4824330b40678120826f003c0a7802315de0efc39783d102062bac3d781350826041471883450d620c4c3a9894511960e241bd8833013e2b1c1d182b3096104d610f810282430af41e2819700ba0b1a08cc313077a06149cd942681eb04149d880f4821f0c3c6414017802e0aa2048c00f0cb2041401685f7020a0244339802d078a05f2048c10f020a00b400e83d105620aa403193d704ba02441a286a30f51043e016810529ba290cadc810f005a02ac98282cd05620b3c9a989a0821f22e425682c482072d941878a7a81db4be42de40e1818a030c0288027001e0b440d680dd82e60d1200fc00f003d02f600092b8816b0014676838916e502be33e933c807f003c01f40ad800a2dcc1c9838d19da0d7c63b40a58c1a184406b4031912200c201fc2b1054e17d401f40a182860f22041d3c7059e174c0a082f900d222aa021c0cd008501fe9d4924d061101b6007853280cf2eec1878a9080c3003c158405b8db62d8202bc4c10abe041a029c083001e0dfa025c7e510ea22fc009c1912652015c00940478d921b4c02984550a66068a018c3d306c5004e3d295272866114436d85c707021794359889f0f8a1f0c44a858d07e619941774011997212b4576400f8022003c00580b4802305243008012801f003c00880130292004600c804700221ef409b81210e46028432c82cd05a20cfc64a8395091e25ac01881f726d9011e00887bd001e007400c85d3026e0484391806d0cb2194c1ca804b09e6011c018c5d30062040c02d840b0c6603b2023c395008e581c247816302a1012e1ca8659275e4db493a81f503ee07e40ed88290722481405782eb03fe24ec070841c808f27a41ca4011808e00440a440478022003c009401595162aac2ae8ab0802300640bc93a0801f001410d800f0e1e1c8412d94a70231003e002804b001e0e5429380092851003e0238061000a012c29280d7072a18c40288637221a086c8f180111b420054007807f0316043c1bb80ad02320eec0a38331103a0f4ca0a8359082209bc2a4896b1372183436c94831029011e0308051000a18dc886810f0096086c8f18407001e00446d093a109ee149427080471eba207413740479f661604233804680c30014052405582f6075a00ccd11000a0074028801900aa271ca648a3b0d4613dc0dd405580aa0184444800b02b90186030805500320144002819d03ae55f415140618032146202ac01900a2018400480b08033006405e81c50eb2006603380550d1a1ef406e801927d602aa06ec0550d1a1ef400281d680ab0e3c03386570cb20014338867306e6006419082a302ba142420384f12a6a363402a40bda9920e52033c06101e2195c002801d00ce144c3de81d680cf16cca408afc80c3195c9fe91db04e2056c43582bf02e2337419086c500c100660788019156a1ee41ca401981e24ff4002838f00321e143de80dd2a2a10ea00cc01901e201449fe86570afa1a341ba8135001e478c0ae8105017a0b444154019871e03c49fe86570ca619642be8005003a0eec09f87bd2afa144c1ba81db001e478c0ae810500321344167882a803300641dd80050c36290c03393ae827f0374a8a813e82fb4ddc34640e5805a005a039cd5301c9014e0168082802f009c028804501060a942e9801702fa547200bc01700a20664013801d0f76188438580530571005e0138051008a020c15280730142005c147834e8333009c133418b83162ab42548c068323087c42e8d0682bb00345d3410786d6361a071d1cf18760c1456e400d810a398400692210322135c730400d8322398426b80851cc24f5c0c880e30c8a0034166834f00a20574afb400d83223984280865900a20b34689834f130a138c249800d0875038e0428e6127ae064400e82d300a2038c3c2810703920812083c63f00a20f4c3ad8b6b2bee50840c194dd0335038e0c88e6100a20aa416983d307a202149eb80e3020e09cc9f5959f23de124c10081990eb613cc0cdc17f121106662be85f713e1041e0c88b1f05a6398402882a901c6021400e85b3103a271c0e889de81c739840288191163e021412c80e3020e074462e83891789041e730805100ee195c329822481c70644280852500ed02167308051011a022c0c881ad0332041c4ba82a90086552c1208085033608ec15a80e30672368c41d813a83370904002881d04e506667308051032206b4002810712ea0aa402192ed048206640cd822d24f2207412641a7a7d6060c2b04085800a0f745eb867b010906861e282408337066473092ed1b4657c418680e31b42124c18f80c8833339845d3812b0a4e552c9768051035a0664491851d06c2138c27284cd099e2424a7b8183087506663c1878b0f221bcc1ee836883233984028804b000a09820bcc005003a00b43918c8b0156174c34580b911ce07e43388179014208241808dff0a4e14ec0f6418b800a159402cc22d00b102862f880a082cf0e2465e414d8b9616ea096c38902ae06fc28781a1280a110c70b41218ba61a2409040d9817e0d2203fc07f004605340eb81670aa6053403f854b0316149406b822b029e10340cc80d917fa) (ReplayFast.packedGroup 6 0x20407e4037804e0442017c00d004e461a015c4a50169009e007851501c2009c299800d00562e9c7b295f102b626bc25384a50a4202d2015c027001a03844d78533005620ac3218d311b46002441d8903027500ae007802f00a250fc20d8109021603340068027008606b485386a1025e00ac783402f89ee00342798a24805b00dc9a9918b005e00dc9a9918b005a11a422e8007232a46440f38d170ace099a01bd0bd001e002c149918b18ca3412017c46b202900b6006913c803303941eb4011800e574a004c0032b7a00241c48011000a2eb2004c0030cce000c00380fa800700641c48003000e2d92001c0090032000c1c484af14f5000e1c48b69127e22241be8377000600b45ac4003871200145b2837d11120bdc47186630f560ddc00b83bf13c6275459083eb064e20f418980032436016a00cc009002e2d9c660821f00322bb40178c85077e1cbc9b5855f13c62ef2017c37d1112288c1bb802d8092068200ccb67095e001c0b340098012037c4f64009800e12bcae94007801e195c329800b000e00b4344868b00a600dc028878b016200e402f85f505420dc434a9306800f002c00480050d02003c0ae804d015611c4338802f0032001ca64951513bd013600780050032049400c87bd039a0024005815d002e071c415402f801200ba003c275002e44b489a912f045e227c45287c3100a001c12290a28013003c0268f65001202c49f98532809b013c0288061005a056c2ff800500ca4f5c00e800f0cae194c3d485af009a23e2030c04f00a200b400782a8809f013c0168060809f19c400c800f0ba61a2c01b80b90c820a840b791db001602c2026c00f0552011e16685a6804b057400b400d804a00340738da3068617b2006c025068600940738017015649b401388ff0a120032012c0250482009408880c7002e011c036935312060212023c0250756060c08880c7002e011c049806d26a63d940424047802e12940078033004a0eac0c192ed2a9604440638005025601b49a98643010a34c47028c150b2e06946d1828f016602d43ea81d5014e0eda019c4a7002d00960028025002e00cc253803f0315009600b84a7008e033401283af009900960238027000a00cc00b84a7031602ec01283c507a6013410c81ad07620e841bb818502c101360028033002e129c0c580250596042c06280c3004e03a406685e3025e0134154802b0b2e5772026c10b01d200140198017094e062c06285e3025e022c01283d3078a0eec2528393015a060c0d3848b0a12057c2b1858f05be145c1734025818a030c0128173009d011e0028033002e129c0c58491018a033405d8ccb17860e94116804702e60264026804f801e0d12026c21907760f141e98c8919a6061439787a50abe058403784c2808f005c00284a70066062c1dc80ed1eca02142fa809c8067001400b827500a2129424884a717c64cd499f4017802e04ac00b8033004a0414073931727464c14055822d24da368c3038a1702ea0234062877d01b900ce1668017020a039c98280ab05a2368a00bc00f002e02440288017012200cc02680f1020a48cc15982bd008e0f9490281f90402007405887dd07a213f4718404d820a005c0488033079a01449028207003a02c404785d725f22a8c597894b259e4a1a023c659002d00ce00b80470cb200ca023c04700ce005c048804f111201a4029804d0616539403c8b82809b1d24551804d00f3053c7184069802e024400c4067802e024403c8ae8809f005c0488019020a005c02386730122007430e8623031e0f7c098803300ce013c04f806900f1027e551838514f501e61858c0480d3005c048830b1706258c5fc4067802e0414339818f003a188c30e81310fe20f7c04880970a42166c03492870cfd011e29280170122025c00c8537028100ce00b809118160c2c5774023857a358c58e4017803a0414209804704460c3c068810f01ea008c65f8079002e20cc41e927701aa0b0409a8102802f01e4023830f0826041404f803301aa26241788016806700740828413008e0c3c0338079013e034408780f5004632fc01980d5a76652ba019c72f05660b2c9b783a317760c4c0198344813f011c068810f061e008c65f872f01ea041404f83a705664c1464f80db020a104c03c804701a2043c18780f5004632fc397809f04461e941f4884501aa040a04fc047061e027c07bc4ad196d03560f983a702ae0acc9d98c68813f011c18780d1021e06140c68bbb02ee32c203cc04701a2043c18780f508260e341c9810318d20d7c04f4067801e011c18781050826088c068810f01ea008c65f872f0266019c08c807918d204840c287a5143e286c13a8103295e055c1f490031fa203dc422811d288604f406a81f280f3096429693b306da327c159815300f104ce02380d1021e0c3c0118cbf0e5e03d42098105003a0f444a18103001e0b040998135a95e059ca6e941b0fed04ce11189cb04fe152c9a983b6824302fc023406f86ee226a011c04701a2043c0118067030a0f4c18780f500de0b4c1598121196215549de93308243011c18783d3095a32dc39c812280df104c082800f00dd03d61df83bd197e008c5dd40d181ea011e0828aeb026a1ebc0908067008e2b540998b71185a2bbc57380bb157901be037835b0da61b240779221034501be1e98347069e))) (q (ReplayFast.packedGroup 6 0x16e02d800f001601ac7374081814a004a003c007012d015e003805680fb001ca9d4029800e00a203dc007011901ce003807c80e3001c0384069800e01a2033c00700cd01be003863080c3001c030401f800e014c00f406b800e174c00094bf00e6148c00f405fa8d2026202ec2b10236004a02dc00b230d014e2928000804b1c74012403f801e0a0200dc01b00b900d600388da80630f0401a4025800e1c2c15c4001800e0002010c00700dd0046003801100dd0056187805e8023003c00a80110d7e1b340dc8276802b004427b8007002a4f3402980f10f1a0bf410081f905f2081c0cf818b00a2005c4748927094601ea00ac053002213dc481802480230084003807100a2014c018808b107614c40c5803f068e0d3c1898139028604a40898863141e1c0c15982c1057a01ac049899f28da095c2d580870f762fbc04280890e5e107402d8011012a4f6c07c8014807f001c029853103160084018808b107624041e283d10126016c04091ef05660b64292803e8103001c07780f305321eec1054021800e01c40298031011620ec480802101e20be417e810d03160acc069820701de024c330872f01020eec1e8805b0122025416c815717de148c5f84081868e02841a74053800e02740298143025202042f78a0e8103027402983370676001c15f82bd014205140fe899e80a7014c02892f9010500fe187803e80a7001c04080531c6202440288007069e0f4c0458c2d011e062c02d809f05664f1c17c409f800e024c16c809f024e00fa04fc007012603640c5409d813a014c1a5409d800e050c2e993c71156052c312405b861e016a04dc4af0099000600082668133000406040978002038a02bc00100ad00560008014808b00040224093800205aa014c001005102460008e0a800b0014501408d8002041a045c00102d1021e00285b4810b000423d407f800205fa03ec001098101ee000896880f300044f94077800212ca03ac0050bb901c6000807a80df00040b6406d800246fa034c0011789019e0008c5c80cb00049c9406180022a1202fc001154d016e0008a8a80b3000453c4055800229f2027c001151101360008aa2807f00045554037800229d2017c001150500ae0008a7e804f000453b401d80022a1a006c00114e100260008a80800b0074000c00f0002009c004802f001a23a400286210139001601388e9000a01346ca80ab0ba600aa006c02f000a0004253804d094a2dcc0068027006e14fc02a4037804e00da017c0050002129c02684a516e6009c20b8385005e159401bc24b022100ae00281fd297e15e2004c005009a000400487ab01561d2c591800d004e129c252802b16e60fb4005884111d200bc45f8603299a31da004c005094e5812000c04d006e013c0048005009a000425580cd0a7a00fc0268055000a0f5403b83d30156003489583bd190202bc0548c4527fa1dec04d403f804e00fa004c0051b2a199c00483850f6603fc2b2404f809a001401b8d950cce0314065804f00b200241bd8235013501660278037004e092c13a800d0e7d013e0268005000200dc066804f0cce01541c28071108a1fbc02c92f90a610166002804d0002033405d84ab016e2d441e2826a809f12aca46404d845a013c013807f009a4d5c08a82390e024ea402c878306ca0324a1d4059845a013c013807f006e013411c9357022d013e026822d004e08fc1cc8058809b013402c8027054d0136013808e8097009c3134049804e3692021c027012e00743dd80530e361c1c02180070bb2096c25f404380a6225a01ecd5302b60aa201cc007003d00467a0800b1f160044007800708d211747c98f8f0502212a008c00b0021004e003818a80233e2c0078f7f08d611a422e8f1b1f263e3c00881d3001a3daa008c041014600f401682451002229c2e584f31f2e1bf47af84df1f2100060088267004e48b401c8b650002004c0218cbf177600449db8cb70f62005c61c8c8302565092009c027002208a406685768023012465f856f009232fc3db943b15d6149465e801700262eec02480110586210445f88750fca20f45b28219000232c40c395a50a3e32a40ac845103224ca425e9527063201d406d83e08093004c026403b8aae00ea009c57100262bac0138049027203344e440138a4a32f45b2801700224c9c65f8a1b143e004c28f8ca880934c9c65f85710456053c20683d119060efc0204013843e341c42088bf10ea1f94423932900fa004a01dc21907861a6a000c0490a4a01240008cbf0e72158c0088123001e0b4400583b68003012428f8ca9000201342928b65197a1e7c0ac80170712012c043803a809b010c5b2404b997a1e7c5b2821d1436287c00b801123620b6c420884700fa012a024c0f700032bac0248cbf01be0002024caeb16ca010c0ca856b03b9000665b80170ad21ce402483bb03c200240008422809332dc00b80bc8087087c3d280170e92281c1f58845247a2eec021845b196d010e5dd80170086153c3a485fb043e1e9450383eb107a20cc42088bf105e21d43f288471436287c28f85631952149465e816705b6004ca0f807d097604b4a1685a5263e320a021c0bb177602fc01b8aea8073009c9d4402f805e001401c88130c6200340139357022239bc062898700e500e601b8039018a032c11d4039806e00bc00280c50196) (q (ReplayFast.packedGroup 4 0x1dc016400581ae00a400e8005009a00241c48001043e004c03c8bd90a3e0052010c01d0042014402d804c800b001400984b5165d00762578012801b009401c40098dee00fa002c0010016013c030802700460024002800d078600ec99c8069003a0152013c0230012001400685510aae00bc005804e804700a40278005001a008c03488c7107e22cc41e8819108a1fbc420882f0786024403087a1006e198c015805902ca0f1443b8d5b0566009c18982e903d607bc2af8475037a1d5c35881390ef20d3c1bb835c805700a40278005001a008c03488c7107e22cc1e184e700c1008e011804f0053002c0004023800a0034014855f003b19f407980610f420014006930526760acc66a8058800b0114005804f0a4a007402283d1029e01843d0822b0ae2181428f840d001200ac02c85530db60efc0f490bb00820014468811f029a232445f86fe8037064c9f1878d11ba0c8c15e9359141e033c488400580c21e84024800d0e5a20940f18181031a1a6c4e5805900d201c41bb82bd00464d649d983cb00364e0c12e80eb00da01d40028e3080930f0c0c38824808b0184255802e807f184c040400b8016196c029800f00fa00ca005c00b03124c9c0248065007e22ec249401f808a007c019c00f0562046c02e806b001e00cc02e406b8136) (ReplayFast.packedGroup 3 0x800b000600340198003803e003c02f800100160064080800500fe0194299804b00c6002400383d10002002c0808005003214cc0258063000600260e78c2d006a09ca001c0190096019403f8101000a000c003c61b29ba541a001c0010122006402585330202002403280050006057400380468007005c00189ae800f53dc005815d007a30540f8801100e601ec003806700ae1e7c018401182ba2894415922305cd002603f8043069e0f141a5883b0f76055412b4005803a0014028804d0022016a002c02901ae0074010805100de01340048013000a016a009c3d10036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37160 : (runProg 6 (evenMask 217) (s37160,get4 s37160 0) p37160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h76 h82 h86 h88 h90 h100 h102 h104 h106 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z6958 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4502,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5269 u100 100),Z1712,Z1712⟩,⟨Z2645,(R Z6232 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z160,Z3739,Z7144,Z160⟩,⟨Z976,(R Z4746 u76 76),Z976,Z976⟩,⟨Z2016,(R Z5668 u100 100),Z2016,Z2016⟩,⟨Z2859,Z6458,Z2859,Z2859⟩⟩,⟨⟨(R u40 Z369 40),Z3998,Z7367,(R u40 Z369 40)⟩,⟨(R u32 Z1187 32),Z4891,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2181 106),Z5931,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3094 u44 44),Z6670,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4180,Z7674,Z618⟩,⟨Z1403,Z5061,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z6819,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z7001,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4580 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),Z5307,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,Z6279,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R (R Z7202 u82 82) u88 88),(R u1 Z206 1)⟩,⟨Z1005,Z4772,Z1005,Z1005⟩,⟨(R u40 Z2039 40),(R Z5766 u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2943 113),Z6510,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4038,Z7483,(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),(R (R Z4911 u76 76) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5974 u88 88),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),Z6727,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z669,Z4238,Z7740,Z669⟩,⟨Z1465,Z5115,Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6118,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z6848,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7067,(R u1 Z45 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4676,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1873 38),(R Z5467 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6359 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3861,(R Z7249 u82 82),(R Z268 u22 22)⟩,⟨(R u86 Z1053 86),Z4811,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2099,(R Z5788 u100 100),Z2099,Z2099⟩,⟨(R u106 Z2997 106),Z6555,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4084 u76 76) u100 100),(R Z7523 u88 88),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1330 90),(R Z4958 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2342,Z6007,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6753 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4356,Z696,Z696⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6158,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,Z7110,(R u65 Z116 65)⟩,⟨Z952,Z4718,Z952,Z952⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5508,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u63 Z2814 63),Z6406,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R Z7311 u88 88),(R u15 Z320 15)⟩,⟨Z1141,Z4848,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5859,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),Z6598,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4130,Z7619,(R u79 Z551 79)⟩,⟨Z1369,(R (R Z5015 u76 76) u100 100),Z1369,Z1369⟩,⟨(R Z2371 u42 42),(R Z6046 u88 88),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u118 Z3212 118),Z6783,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z723,Z4454,Z723,Z723⟩,⟨(R u32 Z1621 32),Z5216,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u49 Z2595 49),(R Z6196 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3420,(R Z6916 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z6971,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4510,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5275 u100 100),Z1765,Z1765⟩,⟨Z2657,Z6246,Z2657,Z2657⟩⟩,⟨⟨Z165,Z3758,Z7167,Z165⟩,⟨Z980,(R Z4750 u76 76),Z980,Z980⟩,⟨(R Z2025 u104 104),Z5684,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2886 118),Z6472,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z380,Z4003,Z7385,Z380⟩,⟨Z1192,Z4895,Z1192,Z1192⟩,⟨Z2203,Z5955,Z2203,Z2203⟩,⟨Z3101,Z6698,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z632 15),Z4188,Z7693,(R u15 Z632 15)⟩,⟨(R u32 Z1413 32),Z5068,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6092,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z6826,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,Z7024,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4588 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5311,Z1817,Z1817⟩,⟨Z2691,(R Z6294 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R (R Z7207 u82 82) u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4779,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5776 u100 100),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u113 Z2955 113),Z6530,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4046,(R Z7500 u88 88),(R u65 Z440 65)⟩,⟨Z1274,(R Z4920 u76 76),Z1274,Z1274⟩,⟨Z2295,Z5982,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6733,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z678,Z4248,Z7772,Z678⟩,⟨Z1480,(R Z5128 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6126,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6857,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7081,(R u65 Z66 65)⟩,⟨Z917,Z4690,Z917,Z917⟩,⟨(R u38 Z1880 38),(R Z5471 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2739 113),(R Z6366 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3868,(R Z7268 u82 82),Z284⟩,⟨Z1075,Z4830,Z1075,Z1075⟩,⟨(R Z2108 u42 42),Z5828,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z3004 90),Z6560,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4100 u76 76),(R Z7530 u88 88),(R u106 Z492 106)⟩,⟨(R u90 Z1337 90),(R Z4965 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2347,Z6019,Z2347,Z2347⟩,⟨Z3177,(R Z6760 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z707,Z4364,Z707,Z707⟩,⟨(R u90 Z1533 90),Z5183,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2544 49),Z6168,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7118,(R u65 Z127 65)⟩,⟨Z963,Z4726,Z963,Z963⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5614 u100 100),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u63 Z2824 63),Z6416,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3934 u100 100),(R Z7319 u88 88),(R u79 Z335 79)⟩,⟨(R Z1153 u31 31),(R Z4864 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2168 106),Z5866,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),Z6614,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4144,Z7634,(R Z562 u76 76)⟩,⟨Z1381,(R (R Z5020 u76 76) u100 100),Z1381,Z1381⟩,⟨(R u106 Z2380 106),Z6058,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u118 Z3218 118),(R Z6794 u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4462,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5221,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2606 49),(R Z6202 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3451,Z6924,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z6978,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4566 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1785,Z5289,Z1785,Z1785⟩,⟨Z2666,Z6254,Z2666,Z2666⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3763,(R Z7176 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z984,(R Z4758 u100 100),Z984,Z984⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5703,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u49 Z2920 49),Z6490,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4018,(R Z7400 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1205 u22 22),Z4899,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2217 108),(R Z5962 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,Z6713,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4204,Z7709,(R u79 Z646 79)⟩,⟨Z1429,Z5072,Z1429,Z1429⟩,⟨(R u108 Z2493 108),(R Z6103 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),Z6833,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7035,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4634,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1824 40),Z5439,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2698 u100 100),Z6334,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R Z7226 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4783,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u40 Z2047 40),(R Z5780 u100 100),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4056 u76 76),(R Z7504 u88 88),(R u65 Z449 65)⟩,⟨(R u90 Z1315 90),(R Z4929 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2326,Z5991,Z2326,Z2326⟩,⟨(R u63 Z3138 63),Z6739,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z688,Z4320,Z7816,Z688⟩,⟨Z1494,Z5136,Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6134,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6870,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7086 u88 88),Z88⟩,⟨Z938,Z4700,Z938,Z938⟩,⟨Z1913,Z5485,Z1913,Z1913⟩,⟨(R u118 Z2781 118),(R Z6378 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3876,(R Z7287 u82 82),(R Z295 u102 102)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4836,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u106 Z2113 106),Z5835,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3008 106),Z6570,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4110 u76 76),(R Z7545 u88 88),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1341,(R Z4987 u76 76),Z1341,Z1341⟩,⟨Z2352,Z6030,Z2352,Z2352⟩,⟨(R Z3198 u54 54),Z6767,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z714,(R Z4430 u100 100),Z714,Z714⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5188,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2551 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z6905 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z7124,Z139⟩,⟨Z967,(R Z4733 u76 76),Z967,Z967⟩,⟨Z1977,Z5628,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6435,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3974 u76 76),Z7333,(R u79 Z344 79)⟩,⟨Z1168,Z4877,Z1168,Z1168⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5871,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4160,Z7644,Z579⟩,⟨Z1390,(R Z5047 u76 76),Z1390,Z1390⟩,⟨(R u106 Z2387 106),Z6066,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u118 Z3223 118),(R Z6798 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4474 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5243,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6211 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,Z6937,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6992,(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4576 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1789,Z5302,Z1789,Z1789⟩,⟨Z2670,Z6262,Z2670,Z2670⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3771,(R Z7184 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z988,Z4765,Z988,Z988⟩,⟨(R u40 Z2035 40),(R Z5762 u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2929 49),Z6495,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z4032,Z7423,Z406⟩,⟨(R Z1259 u26 26),Z4903,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2224 108),Z5967,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3112,Z6719,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),Z4224,Z7731,(R u79 Z657 79)⟩,⟨Z1452,Z5096,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6110,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z6839,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7049 u82 82),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4644,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1831 40),Z5448,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2713 49),Z6347,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z244,Z3854,(R Z7235 u82 82),Z244⟩,⟨(R Z1046 u22 22),Z4805,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2055 40),(R Z5784 u100 100),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6546,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z459,(R Z4072 u76 76),(R Z7513 u88 88),Z459⟩,⟨(R u90 Z1321 90),(R Z4936 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2331,Z5996,Z2331,Z2331⟩,⟨(R u127 Z3153 127),(R Z6748 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4338,Z7850,Z692⟩,⟨Z1499,(R Z5153 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6146,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z6884 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,Z7103,(R u1 Z100 1)⟩,⟨Z948,Z4710,Z948,Z948⟩,⟨(R Z1922 u102 102),Z5503,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6391 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7307 u88 88),(R u15 Z308 15)⟩,⟨Z1132,Z4843,Z1132,Z1132⟩,⟨Z2121,Z5854,Z2121,Z2121⟩,⟨Z3018,Z6586,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R Z4118 u76 76),Z7587,(R u15 Z519 15)⟩,⟨Z1356,(R (R Z4992 u76 76) u100 100),Z1356,Z1356⟩,⟨(R u38 Z2362 38),(R Z6035 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3202 u54 54),Z6771,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z719,Z4446,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6186 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3397,(R Z6909 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z150,Z3724,Z7133,Z150⟩,⟨Z972,(R Z4739 u76 76),Z972,Z972⟩,⟨Z1990,Z5648,Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6450,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z359,Z3982,Z7350,Z359⟩,⟨(R Z1177 u88 88),Z4881,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5887 u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3073,Z6658,Z3073,Z3073⟩⟩,⟨⟨(R Z588 u44 44),Z4172,Z7651,(R Z588 u44 44)⟩,⟨(R u32 Z1399 32),(R Z5054 u76 76),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6805 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6222 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z6949 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6959,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4504,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1724 38),(R Z5272 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2647,(R Z6238 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z161,Z3741,Z7148,Z161⟩,⟨Z977,(R Z4747 u76 76),Z977,Z977⟩,⟨Z2019,(R Z5669 u100 100),Z2019,Z2019⟩,⟨Z2866,Z6460,Z2866,Z2866⟩⟩,⟨⟨(R u40 Z372 40),Z4000,Z7371,(R u40 Z372 40)⟩,⟨Z1188,Z4892,Z1188,Z1188⟩,⟨(R u106 Z2182 106),Z5943,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3096 u44 44),Z6671,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4182,Z7682,(R u15 Z619 15)⟩,⟨Z1404,(R Z5063 u100 100),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z6820,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z7012,(R u65 Z29 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4582 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1813 u100 100),Z5308,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,Z6290,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z207 1),Z3799,(R (R Z7203 u82 82) u88 88),(R u1 Z207 1)⟩,⟨Z1006,(R Z4774 u100 100),Z1006,Z1006⟩,⟨(R u40 Z2040 40),(R Z5767 u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2947 113),Z6518,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,(R Z7490 u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R Z4917 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2274 108),(R Z5975 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3117 108),Z6728,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z671,Z4240,Z7744,Z671⟩,⟨(R Z1469 u31 31),(R Z5117 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2518 49),Z6120,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z6852,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7073,(R u65 Z62 65)⟩,⟨(R Z887 u22 22),Z4678,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1874 38),(R Z5468 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6362 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z275,Z3863,(R Z7254 u82 82),Z275⟩,⟨(R u86 Z1057 86),Z4812,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),Z5823,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u90 Z2998 90),Z6556,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4090 u76 76),(R Z7525 u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1333 90),(R Z4962 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6754 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4358,Z697,Z697⟩,⟨(R u32 Z1516 32),Z5169,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2540 113),Z6159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,Z7114,(R u65 Z117 65)⟩,⟨Z960,Z4720,Z960,Z960⟩,⟨(R u38 Z1929 38),Z5596,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3902,(R Z7312 u88 88),(R u79 Z328 79)⟩,⟨Z1142,(R Z4860 u100 100),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5863,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3045 127),Z6599,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4138,Z7629,(R u79 Z555 79)⟩,⟨Z1370,(R (R Z5017 u76 76) u100 100),Z1370,Z1370⟩,⟨(R u106 Z2375 106),(R Z6047 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3213,Z6789,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4456,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1624 32),Z5218,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2596 49),(R Z6198 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,(R Z6918 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z6972,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z4512,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,(R Z5276 u100 100),Z1770,Z1770⟩,⟨Z2661,Z6248,Z2661,Z2661⟩⟩,⟨⟨Z173,Z3759,Z7169,Z173⟩,⟨Z981,Z4751,Z981,Z981⟩,⟨(R Z2027 u104 104),Z5698,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 Z2896 118),Z6478,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z390,Z4004,Z7387,Z390⟩,⟨(R u32 Z1199 32),Z4896,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2204,Z5956,Z2204,Z2204⟩,⟨(R u108 Z3105 108),Z6699,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4194,Z7694,(R u15 Z633 15)⟩,⟨Z1414,Z5069,Z1414,Z1414⟩,⟨Z2454,Z6098,Z2454,Z2454⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,Z7026,(R u65 Z34 65)⟩,⟨(R u79 Z788 79),Z4626,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1819 40),Z5312,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2694 u100 100),Z6306,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R (R Z7211 u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4780,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5777 u100 100),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u113 Z2956 113),Z6531,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R Z7501 u88 88),(R u65 Z441 65)⟩,⟨Z1277,(R Z4922 u76 76),Z1277,Z1277⟩,⟨Z2300,Z5984,Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6734 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z681,Z4250,Z7773,Z681⟩,⟨Z1490,Z5133,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6130,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6859,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7083 u88 88),(R u65 Z68 65)⟩,⟨Z922,Z4692,Z922,Z922⟩,⟨Z1891,(R Z5472 u100 100),Z1891,Z1891⟩,⟨(R u113 Z2743 113),(R Z6368 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3873,(R Z7269 u82 82),(R u86 Z285 86)⟩,⟨(R u86 Z1110 86),Z4832,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2109,Z5832,Z2109,Z2109⟩,⟨(R u106 Z3005 106),Z6566,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4104 u76 76),(R Z7535 u88 88),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4981 u76 76) u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2348,Z6026,Z2348,Z2348⟩,⟨Z3183,(R Z6761 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z708,Z4366,Z708,Z708⟩,⟨(R u86 Z1534 86),Z5184,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2545 49),(R Z6170 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z6900,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z7119,(R u65 Z128 65)⟩,⟨Z964,Z4728,Z964,Z964⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5615 u100 100),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u63 Z2826 63),Z6420,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3942,Z7321,(R u79 Z340 79)⟩,⟨(R Z1154 u31 31),(R Z4865 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 Z2169 106),Z5868,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),Z6616,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,(R Z4150 u100 100),Z7635,Z567⟩,⟨Z1382,(R Z5032 u76 76),Z1382,Z1382⟩,⟨(R u106 Z2381 106),Z6062,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3219,(R Z6795 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z732 15),Z4464,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5237 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2608 49),(R Z6203 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,Z6929,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z6986,(R u65 Z21 65)⟩,⟨Z758,(R Z4568 u100 100),Z758,Z758⟩,⟨Z1786,Z5290,Z1786,Z1786⟩,⟨Z2667,Z6255,Z2667,Z2667⟩⟩,⟨⟨(R Z190 u100 100),Z3764,(R Z7177 u82 82),(R Z190 u100 100)⟩,⟨Z985,Z4760,Z985,Z985⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5704,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u49 Z2921 49),Z6491,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4020,(R Z7403 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,Z4900,Z1235,Z1235⟩,⟨(R u108 Z2218 108),(R Z5963 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R Z6714 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4206,Z7719,(R u79 Z647 79)⟩,⟨(R u90 Z1435 90),Z5090,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u108 Z2499 108),(R Z6104 u82 82),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3258 127),Z6835,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R (R Z7039 u82 82) u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4636,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1825 40),Z5440,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2699 u100 100),Z6335,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7227 u82 82),(R u65 Z237 65)⟩,⟨Z1023,Z4800,Z1023,Z1023⟩,⟨(R u40 Z2048 40),(R Z5781 u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2966,Z6538,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),(R Z4062 u76 76),(R Z7508 u88 88),(R u65 Z450 65)⟩,⟨(R u90 Z1317 90),(R Z4933 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2327,Z5992,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6740,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4322,Z7837,Z689⟩,⟨Z1495,(R Z5149 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6878,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7091 u88 88),(R u1 Z89 1)⟩,⟨Z939,Z4704,Z939,Z939⟩,⟨(R Z1918 u102 102),Z5486,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6386 u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨Z300,Z3878,(R Z7289 u82 82),Z300⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4837,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u106 Z2115 106),Z5836,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u90 Z3009 90),Z6572,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z512,(R Z4112 u76 76),(R Z7561 u88 88),Z512⟩,⟨Z1343,(R Z4988 u76 76),Z1343,Z1343⟩,⟨(R u38 Z2356 38),Z6031,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3199 u54 54),Z6768,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z715,(R Z4432 u100 100),Z715,Z715⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5189,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6179 u82 82) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3359,(R Z6906 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7125,Z141⟩,⟨Z969,(R Z4734 u76 76),Z969,Z969⟩,⟨(R u40 Z1978 40),Z5630,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2841 127),Z6438,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3976 u76 76),Z7334,(R u79 Z346 79)⟩,⟨Z1171,Z4878,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5875,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3063 127),Z6626,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z582,Z4166,Z7646,Z582⟩,⟨Z1392,(R Z5051 u76 76),Z1392,Z1392⟩,⟨Z2390,Z6067,Z2390,Z2390⟩,⟨Z3226,(R Z6800 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4476 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6212 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z6943,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z6993,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4577 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5303,Z1808,Z1808⟩,⟨Z2671,Z6270,Z2671,Z2671⟩⟩,⟨⟨Z194,Z3773,(R Z7185 u82 82),Z194⟩,⟨Z989,Z4767,Z989,Z989⟩,⟨(R u40 Z2036 40),(R Z5763 u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2930 49),Z6496,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4034,Z7450,(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),(R Z4904 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R u108 Z3113 108),Z6720,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4232,Z7733,(R u79 Z658 79)⟩,⟨Z1455,Z5099,Z1455,Z1455⟩,⟨(R u49 Z2511 49),Z6112,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6840,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7050 u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4646,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z5451,Z1834,Z1834⟩,⟨(R u49 Z2718 49),(R Z6350 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z247,Z3858,(R Z7244 u82 82),Z247⟩,⟨(R Z1048 u22 22),Z4807,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z5785 u100 100),Z2083,Z2083⟩,⟨Z2992,Z6547,Z2992,Z2992⟩⟩,⟨⟨Z460,(R Z4074 u76 76),(R Z7514 u88 88),Z460⟩,⟨(R u90 Z1324 90),(R Z4953 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,Z5998,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z6749 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4340,Z693,Z693⟩,⟨Z1500,(R Z5154 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6148,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),(R Z6887 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7106,(R u1 Z101 1)⟩,⟨Z949,Z4712,Z949,Z949⟩,⟨Z1923,Z5504,Z1923,Z1923⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6398 u88 88),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7308 u88 88),(R u15 Z309 15)⟩,⟨Z1133,Z4845,Z1133,Z1133⟩,⟨Z2125,Z5855,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6587,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4120 u76 76),Z7596,(R u15 Z530 15)⟩,⟨Z1357,(R Z4998 u76 76),Z1357,Z1357⟩,⟨(R u38 Z2363 38),Z6038,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3203 u54 54),Z6775,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z720,Z4448,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5209,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6190 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3412,(R Z6911 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z155,Z3733,Z7136,Z155⟩,⟨Z973,(R (R Z4741 u76 76) u100 100),Z973,Z973⟩,⟨Z1996,Z5651,Z1996,Z1996⟩,⟨(R u127 Z2850 127),Z6454,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z365,Z3984,Z7354,Z365⟩,⟨(R Z1179 u88 88),Z4882,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5899 u88 88),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3082,Z6659,Z3082,Z3082⟩⟩,⟨⟨(R Z589 u44 44),Z4174,Z7657,(R Z589 u44 44)⟩,⟨(R u32 Z1400 32),(R Z5055 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6078,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z6814,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5254,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6223 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z6951 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,Z6965,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4506,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u42 42),(R Z5273 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,Z6242,Z2655,Z2655⟩⟩,⟨⟨Z162,Z3749,Z7151,Z162⟩,⟨Z978,(R Z4748 u76 76),Z978,Z978⟩,⟨Z2022,(R Z5670 u100 100),Z2022,Z2022⟩,⟨(R u40 Z2878 40),Z6462,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u40 Z373 40),Z4001,Z7374,(R u40 Z373 40)⟩,⟨(R u32 Z1190 32),Z4893,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2187 106),Z5951,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3099,Z6691,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4184,Z7688,(R u15 Z621 15)⟩,⟨(R u32 Z1411 32),Z5065,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6090,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z6821,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z7013,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z4584 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),Z5309,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,Z6291,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R (R Z7204 u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z1016,Z4776,Z1016,Z1016⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5774 u100 100),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2952 113),Z6519,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4042,(R Z7491 u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1268 90),(R Z4918 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5976 u88 88),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3119,Z6730,Z3119,Z3119⟩⟩,⟨⟨Z676,Z4242,Z7745,Z676⟩,⟨(R Z1470 u31 31),Z5124,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6853,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,Z7078,(R u65 Z63 65)⟩,⟨(R Z888 u26 26),Z4680,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1875 38),(R Z5469 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6363 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3864,(R Z7261 u82 82),(R u86 Z276 86)⟩,⟨(R u86 Z1058 86),Z4826,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),Z5824,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6558,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4092 u76 76),(R Z7527 u88 88),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4963 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2344,Z6015,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6755 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4360,Z702,Z702⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5170,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2541,Z6166,Z2541,Z2541⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3694,Z7115,(R u65 Z118 65)⟩,⟨Z961,Z4722,Z961,Z961⟩,⟨(R u38 Z1931 38),(R Z5611 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2820 63),Z6411,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3922,(R Z7316 u88 88),(R u79 Z331 79)⟩,⟨Z1148,(R Z4862 u100 100),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5864,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3049 127),Z6600,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4140,Z7631,(R u79 Z556 79)⟩,⟨Z1371,(R (R Z5018 u76 76) u100 100),Z1371,Z1371⟩,⟨Z2377,Z6050,Z2377,Z2377⟩,⟨(R u118 Z3214 118),Z6790,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4458,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5219,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2597 49),(R Z6199 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z6920,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z6974,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R Z4558 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1773,Z5286,Z1773,Z1773⟩,⟨Z2664,Z6250,Z2664,Z2664⟩⟩,⟨⟨Z179,Z3760,Z7171,Z179⟩,⟨Z982,Z4753,Z982,Z982⟩,⟨(R Z2028 u104 104),Z5699,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6479,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4010 u100 100),Z7392,(R Z400 u88 88)⟩,⟨(R u32 Z1200 32),Z4897,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2212 u44 44),Z5958,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,Z6706,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4196,Z7702,(R u15 Z634 15)⟩,⟨(R u90 Z1422 90),Z5070,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2477 u44 44),Z6099,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),Z6830,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7031,Z35⟩,⟨(R u79 Z793 79),Z4628,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨(R Z2696 u100 100),Z6310,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R (R Z7212 u82 82) u88 88),(R u65 Z227 65)⟩,⟨(R Z1020 u82 82),Z4781,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5778 u100 100),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4050 u76 76),(R Z7502 u88 88),(R u65 Z446 65)⟩,⟨Z1280,(R Z4924 u76 76),Z1280,Z1280⟩,⟨Z2318,Z5986,Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6736,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z682,Z4252,Z7795,Z682⟩,⟨Z1491,Z5134,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6860,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7084 u88 88),(R u65 Z70 65)⟩,⟨Z934,Z4694,Z934,Z934⟩,⟨Z1911,Z5482,Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z6370 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3874,(R Z7279 u82 82),(R u86 Z287 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4834,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u106 Z2110 106),Z5833,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u90 Z3006 90),Z6567,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4106 u76 76),(R Z7536 u88 88),(R u90 Z502 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4983 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u38 Z2350 38),Z6027,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3184,(R Z6763 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z712,Z4368,Z712,Z712⟩,⟨(R u86 Z1535 86),Z5186,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2549 49),(R Z6172 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z6901 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,Z7120,(R u65 Z129 65)⟩,⟨Z965,Z4730,Z965,Z965⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5616 u100 100),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z2834 127),Z6426,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3958,Z7331,(R u79 Z341 79)⟩,⟨(R Z1155 u31 31),(R Z4866 u100 100),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2170 106),Z5869,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),Z6618,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z573,(R Z4152 u100 100),Z7640,Z573⟩,⟨Z1388,(R Z5033 u76 76),Z1388,Z1388⟩,⟨Z2384,Z6063,Z2384,Z2384⟩,⟨(R u118 Z3220 118),(R Z6796 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4466,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5239,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2610 49),(R Z6204 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z6931,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z6989,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4572 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,Z5299,Z1787,Z1787⟩,⟨Z2668,Z6256,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3765,(R Z7178 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z986,Z4762,Z986,Z986⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5706,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u49 Z2926 49),Z6492,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4026,(R Z7407 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1247,Z4901,Z1247,Z1247⟩,⟨(R u108 Z2219 108),(R Z5964 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3110,Z6715,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),Z4208,Z7727,(R u79 Z648 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5092 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2504 u104 104),Z6106,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3259 127),Z6836,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7041 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4638,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,Z5441,Z1828,Z1828⟩,⟨Z2700,Z6338,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z7228 u82 82),(R u65 Z238 65)⟩,⟨(R Z1044 u22 22),Z4801,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2049 40),(R Z5782 u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2976,Z6539,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4064 u76 76),(R Z7509 u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1318 90),(R Z4934 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z6744,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4330 u100 100),Z7839,Z690⟩,⟨Z1496,(R Z5151 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6138,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6880,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7092 u88 88),(R u1 Z91 1)⟩,⟨Z940,Z4706,Z940,Z940⟩,⟨(R Z1919 u102 102),Z5487,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6387 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R Z7291 u82 82),(R u15 Z302 15)⟩,⟨Z1129,(R Z4839 u100 100),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z5837,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6579,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4114 u76 76),(R Z7565 u88 88),(R u15 Z513 15)⟩,⟨Z1344,(R Z4989 u76 76),Z1344,Z1344⟩,⟨(R u38 Z2357 38),Z6032,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z6769,Z3200,Z3200⟩⟩,⟨⟨Z717,Z4438,Z717,Z717⟩,⟨(R u90 Z1545 90),Z5190,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2569 113),(R Z6182 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z6907 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3719,Z7127,Z146⟩,⟨Z970,(R Z4736 u76 76),Z970,Z970⟩,⟨(R u40 Z1983 40),Z5643,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3978,Z7340,Z353⟩,⟨Z1174,Z4879,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5879,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3068,Z6627,Z3068,Z3068⟩⟩,⟨⟨Z586,Z4168,Z7648,Z586⟩,⟨Z1393,(R Z5052 u76 76),Z1393,Z1393⟩,⟨(R u106 Z2393 106),Z6068,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3232 63),(R Z6802 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4484,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5245,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6218 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,Z6945,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,Z6997,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4578 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,Z5304,Z1809,Z1809⟩,⟨Z2678,Z6272,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7193 u82 82),(R u1 Z200 1)⟩,⟨Z990,Z4769,Z990,Z990⟩,⟨(R u40 Z2037 40),(R Z5764 u100 100),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2932 49),Z6498,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4035,Z7457,(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),(R Z4906 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u108 Z3114 108),Z6721,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4234,Z7735,(R u79 Z659 79)⟩,⟨Z1456,Z5100,Z1456,Z1456⟩,⟨(R u49 Z2512 49),(R Z6114 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3264,Z6844,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7052 u82 82),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1837 40),Z5453,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2719 49),(R Z6354 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3859,(R Z7245 u82 82),(R u38 Z256 38)⟩,⟨(R u86 Z1051 86),Z4809,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2095,(R Z5786 u100 100),Z2095,Z2095⟩,⟨(R u106 Z2994 106),Z6548,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z470,(R Z4076 u76 76),(R Z7519 u88 88),Z470⟩,⟨(R u90 Z1326 90),(R Z4954 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4350,Z694,Z694⟩,⟨(R u32 Z1503 32),(R Z5155 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2536 113),Z6155,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z6889,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7108,(R u1 Z104 1)⟩,⟨Z950,Z4714,Z950,Z950⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5506,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6399 u88 88),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3883,(R Z7309 u88 88),(R u15 Z314 15)⟩,⟨Z1135,Z4846,Z1135,Z1135⟩,⟨Z2135,Z5857,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6590,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4122,Z7604,(R u15 Z531 15)⟩,⟨(R Z1364 u31 31),(R Z4999 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2364,Z6040,Z2364,Z2364⟩,⟨(R u118 Z3208 118),Z6776,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z721,Z4450,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5210,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6194 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z6913 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3735,Z7139,Z158⟩,⟨Z974,(R Z4743 u76 76),Z974,Z974⟩,⟨Z2003,(R Z5664 u100 100),Z2003,Z2003⟩,⟨(R u127 Z2852 127),Z6455,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3990,Z7359,(R u40 Z366 40)⟩,⟨(R Z1180 u88 88),Z4889,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2179 106),Z5907,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3086,Z6662,Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),Z4176,Z7663,(R Z590 u44 44)⟩,⟨(R u32 Z1401 32),Z5058,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6079,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z6817,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4498,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5255,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6230 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R Z6955 u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,Z6970,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z4508,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5274 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2656,Z6244,Z2656,Z2656⟩⟩,⟨⟨Z164,Z3756,Z7159,Z164⟩,⟨Z979,(R Z4749 u76 76),Z979,Z979⟩,⟨(R Z2024 u104 104),(R Z5671 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u54 54),Z6470,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z374,Z4002,Z7376,Z374⟩,⟨(R u32 Z1191 32),Z4894,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u108 Z3100 108),Z6692,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4186,Z7689,(R u15 Z622 15)⟩,⟨(R u32 Z1412 32),Z5067,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6091,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z6825,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z7023,(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4586 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1815 u100 100),Z5310,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,Z6292,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R (R Z7205 u82 82) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4778,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5775 u100 100),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u113 Z2953 113),Z6522,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4044,(R Z7498 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1271 90),(R Z4919 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5978,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3124,(R Z6731 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z677,Z4244,Z7767,Z677⟩,⟨(R Z1471 u31 31),Z5125,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2525 113),Z6124,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6855,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7079,(R u65 Z65 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4684,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1879 38),(R Z5470 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2738 113),(R Z6364 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3866,(R Z7262 u82 82),(R u86 Z281 86)⟩,⟨Z1063,(R Z4828 u100 100),Z1063,Z1063⟩,⟨(R Z2107 u42 42),Z5825,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),Z6559,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4098 u76 76),(R Z7528 u88 88),(R u90 Z491 90)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4964 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2345,Z6018,Z2345,Z2345⟩,⟨Z3175,(R Z6756 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z706,Z4362,Z706,Z706⟩,⟨(R u90 Z1532 90),Z5179,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),Z6167,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,Z7117,(R u65 Z126 65)⟩,⟨Z962,Z4724,Z962,Z962⟩,⟨(R u38 Z1933 38),(R Z5613 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2821 63),Z6412,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3927,(R Z7317 u88 88),(R u79 Z334 79)⟩,⟨(R Z1150 u31 31),(R Z4863 u100 100),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u106 Z2167 106),Z5865,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4142,Z7633,(R u79 Z557 79)⟩,⟨Z1375,(R (R Z5019 u76 76) u100 100),Z1375,Z1375⟩,⟨Z2378,Z6054,Z2378,Z2378⟩,⟨(R u118 Z3217 118),Z6792,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4460,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5220,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2598 49),(R Z6200 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,Z6922,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z6976,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z4560 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1774,Z5288,Z1774,Z1774⟩,⟨Z2665,Z6252,Z2665,Z2665⟩⟩,⟨⟨(R Z188 u76 76),Z3762,(R (R Z7174 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z983,Z4756,Z983,Z983⟩,⟨Z2029,Z5702,Z2029,Z2029⟩,⟨Z2912,Z6482,Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),(R Z4012 u100 100),Z7396,(R Z401 u104 104)⟩,⟨(R u32 Z1202 32),Z4898,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2214 u44 44),Z5960,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),Z6707,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4202,Z7708,(R u79 Z645 79)⟩,⟨(R u90 Z1424 90),Z5071,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2492 108),(R Z6102 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3256 127),Z6831,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7033,(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4632,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1822,(R Z5433 u100 100),Z1822,Z1822⟩,⟨(R Z2697 u100 100),Z6316,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7214 u82 82) u88 88),(R u65 Z232 65)⟩,⟨(R Z1021 u88 88),Z4782,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5779 u100 100),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R Z4052 u76 76),(R Z7503 u88 88),(R u65 Z447 65)⟩,⟨Z1287,(R (R Z4927 u76 76) u100 100),Z1287,Z1287⟩,⟨Z2319,Z5990,Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6737,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z683,Z4318,Z7812,Z683⟩,⟨Z1492,Z5135,Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z6132,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6862,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3637,(R Z7085 u88 88),(R Z87 u82 82)⟩,⟨Z935,Z4696,Z935,Z935⟩,⟨Z1912,Z5484,Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R Z6372 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3875,(R Z7280 u82 82),(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4835,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u106 Z2112 106),Z5834,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6568,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4108 u76 76),(R Z7542 u88 88),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z4986 u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨Z3196,(R Z6765 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z713,Z4422,Z713,Z713⟩,⟨Z1536,Z5187,Z1536,Z1536⟩,⟨(R u49 Z2550 49),(R Z6174 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,(R (R Z6903 u82 82) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z7122,(R u65 Z130 65)⟩,⟨Z966,Z4732,Z966,Z966⟩,⟨(R u38 Z1942 38),Z5626,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2837 127),Z6434,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3962,Z7332,(R u79 Z343 79)⟩,⟨Z1167,(R Z4867 u100 100),Z1167,Z1167⟩,⟨(R u106 Z2172 106),Z5870,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z576,Z4158,Z7643,Z576⟩,⟨Z1389,(R Z5042 u76 76),Z1389,Z1389⟩,⟨(R u106 Z2386 106),Z6064,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u118 Z3221 118),(R Z6797 u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4468,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6210 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z6932 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z6991,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4574 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5300,Z1788,Z1788⟩,⟨Z2669,Z6260,Z2669,Z2669⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3767,(R Z7180 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z987,Z4764,Z987,Z987⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5707,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u49 Z2927 49),Z6494,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4028,Z7412,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z4902,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2223 108),Z5966,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3111 108),Z6716,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4216 u100 100),Z7729,(R u79 Z656 79)⟩,⟨Z1447,Z5094,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6108,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z6838,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7042 u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4640,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1830 40),Z5446,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2712 49),Z6346,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7234 u82 82),(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),(R Z4803 u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2050 40),(R Z5783 u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6540,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z455,(R Z4070 u76 76),(R Z7512 u88 88),Z455⟩,⟨(R u90 Z1320 90),(R Z4935 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2330,Z5995,Z2330,Z2330⟩,⟨(R u127 Z3152 127),Z6747,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R Z4332 u100 100),Z7841,Z691⟩,⟨Z1497,(R Z5152 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z6882,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7094 u88 88),(R u1 Z92 1)⟩,⟨Z941,Z4708,Z941,Z941⟩,⟨(R Z1920 u102 102),Z5496,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6390 u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R Z7293 u88 88),(R u15 Z305 15)⟩,⟨Z1130,Z4841,Z1130,Z1130⟩,⟨(R u106 Z2119 106),Z5853,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6580,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4116 u76 76),Z7577,(R u15 Z518 15)⟩,⟨Z1355,(R Z4990 u76 76),Z1355,Z1355⟩,⟨Z2358,(R Z6034 u82 82),Z2358,Z2358⟩,⟨(R Z3201 u54 54),Z6770,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z718,Z4440,Z718,Z718⟩,⟨(R u86 Z1546 86),Z5191,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),(R Z6184 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z6908 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z149,Z3722,Z7131,Z149⟩,⟨Z971,(R Z4738 u76 76),Z971,Z971⟩,⟨Z1989,Z5647,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6447,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z356,Z3980,Z7349,Z356⟩,⟨(R Z1176 u88 88),Z4880,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5883,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),Z4170,Z7649,(R Z587 u44 44)⟩,⟨Z1394,(R Z5053 u76 76),Z1394,Z1394⟩,⟨(R Z2398 u102 102),Z6070,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),(R Z6803 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4490,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5246,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6219 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z6947 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z6998,(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4579 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1811,Z5306,Z1811,Z1811⟩,⟨Z2680,Z6278,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R Z7198 u82 82),(R u1 Z201 1)⟩,⟨Z1004,Z4771,Z1004,Z1004⟩,⟨(R u40 Z2038 40),(R Z5765 u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2940 113),Z6500,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4036,Z7464,(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),(R Z4908 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5971,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3115,Z6725,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z660 79),Z4236,Z7738,(R u79 Z660 79)⟩,⟨Z1464,Z5101,Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z6116 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z6845,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7054 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4674,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1871,(R Z5465 u100 100),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6358 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3860,(R Z7248 u82 82),(R u38 Z262 38)⟩,⟨(R u86 Z1052 86),Z4810,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2096,(R Z5787 u100 100),Z2096,Z2096⟩,⟨(R u90 Z2995 90),Z6554,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4082 u76 76) u100 100),(R Z7522 u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1327 90),(R (R Z4956 u76 76) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2341,Z6006,Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R Z6752 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4354,Z695,Z695⟩,⟨(R u32 Z1504 32),(R Z5156 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2537 113),Z6156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u96 96),Z6890,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,Z7109,(R u65 Z115 65)⟩,⟨Z951,Z4716,Z951,Z951⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5507,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2806,Z6402,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R Z7310 u88 88),(R u15 Z317 15)⟩,⟨Z1136,Z4847,Z1136,Z1136⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5858,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3030 63),Z6591,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4124,Z7611,(R u79 Z550 79)⟩,⟨(R Z1366 u31 31),(R (R Z5013 u76 76) u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2368 38),Z6042,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u118 Z3211 118),Z6778,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z722,Z4452,Z722,Z722⟩,⟨(R u32 Z1617 32),(R Z5212 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2594,(R Z6195 u82 82),Z2594,Z2594⟩,⟨Z3418,(R Z6914 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z159,Z3737,Z7141,Z159⟩,⟨Z975,(R Z4745 u76 76),Z975,Z975⟩,⟨Z2015,(R Z5666 u100 100),Z2015,Z2015⟩,⟨Z2855,Z6456,Z2855,Z2855⟩⟩,⟨⟨Z367,Z3992,Z7361,Z367⟩,⟨Z1181,Z4890,Z1181,Z1181⟩,⟨(R u106 Z2180 106),Z5915,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3092 u44 44),Z6663,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),Z4178,Z7664,(R Z591 u44 44)⟩,⟨Z1402,Z5060,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6086,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6818,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4500,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5257,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6231 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z6956 u88 88),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37160 ok37160)
