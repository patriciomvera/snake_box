import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s36345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 14764703824) (lf 57349)) (node (lf 1826959) (lf 136352529055788) (lf 1826959) (lf 1826959)) (node (lf 59928820162629) (lf 1080962874132037672) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 122607492530226) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907719) (lf 3342667) (lf 1044936275599687736) (lf 9731907719)) (node (lf 1071952929991475342) (lf 112163272949836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089990970752647314) (lf 1080976068271767596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 127552476479496) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 3195253) (lf 1044943972449714246) (lf 7600842263877932630150)) (node (lf 1107986675685179542) (lf 1134986279256424464) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765696388745191374922) (lf 9150566944242804670516) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643749955258445950943288) (lf 93468420816916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14563860629) (lf 819744752848519196) (lf 14563860629) (lf 14563860629)) (node (lf 97926681115943859833552900) (lf 1116978477548273692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 9298140915524447191126) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 107763548586026) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1138823) (lf 3211559) (lf 15570141288) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1116999921649516590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 1135020364117164072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016382146554406048989228) (lf 122608700719172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 3424597) (lf 972888576092618812) (lf 11476885643)) (node (lf 102816619585683) (lf 117660831105108) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 1117012562409111596) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306044981) (lf 9002677717688710758412) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422724115) (lf 3506557) (lf 990907372917112912) (lf 3422724115)) (node (lf 2039993) (lf 837748701165731856) (lf 2039993) (lf 2039993)) (node (lf 9224371956382669815962) (lf 918836584202731578) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185305) (lf 9002758786880050085908) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 9297978754052024352796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 1004423672310235144) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 115460666966066) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 9002956955159259398182) (lf 9463472261)) (node (lf 58827831894059) (lf 1116991674574110772) (lf 58827831894059) (lf 58827831894059)) (node (lf 999912930287337614) (lf 918829986595848236) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 122610311200848) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 7748524331441874059332) (lf 81000834017453136398098442)) (node (lf 64325524332597) (lf 1135043458626453624) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104419557713788998) (lf 1135002771931168814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135043461982863540) (lf 8560036924712169029644) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 29139004465171) (lf 79167521841168) (lf 9003056058540317540434) (lf 29139004465171)) (node (lf 33539064504365) (lf 981863889644453904) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369885) (lf 963882476215369804) (lf 8389369885) (lf 8389369885)) (node (lf 8255332411) (lf 9002902902068126203924) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129505521677) (lf 5637472291) (lf 51129505521677) (lf 51129505521677)) (node (lf 127557845942408) (lf 963856087936303132) (lf 127557845942408) (lf 127557845942408)) (node (lf 15638257831) (lf 1004411578487455764) (lf 15638257831) (lf 15638257831)) (node (lf 2105597) (lf 134152767569976) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 945853783786258482) (lf 11208302727)) (node (lf 1351139264859291660) (lf 1116999922186387510) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 50033618231379) (lf 837769590141796396) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188991568) (lf 6567707497755597504520) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1171471) (lf 3260777) (lf 8117513256112264724548) (lf 1171471)) (node (lf 31339772796967) (lf 918813493921382416) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 9298077846437966217268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 909804095912099852) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 927827290380107804) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 8855401038958056620110) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 93469628776486) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990878240020267148) (lf 107214597963820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8043708269824413548682) (lf 113254932512808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196222757368004648) (lf 655423) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3375389) (lf 118761349382226) (lf 548869)) (node (lf 270353) (lf 878300895061114926) (lf 270353) (lf 270353)) (node (lf 59928820162573) (lf 1116992771199516712) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3408207) (lf 990893080339775544) (lf 1138699)) (node (lf 1974417) (lf 1117004870861127756) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 981897974504865836) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 3277175) (lf 111057922818122) (lf 44531361882121)) (node (lf 66524279136309) (lf 6862999522521609830416) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 9298276004821570879540) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 107762072190996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416360585) (lf 918820090991108124) (lf 12416360585) (lf 12416360585)) (node (lf 1630279) (lf 783712102706954268) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 9298276037806919712880) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 115460130095146) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1204363) (lf 3408169) (lf 9002776811174164250662) (lf 1204363)) (node (lf 1035927981531652258) (lf 878301994975412276) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960037978252) (lf 136347495596072) (lf 120960037978252) (lf 120960037978252)) (node (lf 1957999) (lf 122608834707526) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3424599) (lf 7248412732) (lf 15944059559947)) (node (lf 8929061901273753084066) (lf 136352529055828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045589) (lf 1135043453861691436) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389300) (lf 9395732492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 3408255) (lf 118754504278096) (lf 5570453523)) (node (lf 67624059232299) (lf 7600977371862391160848) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369947) (lf 981886979388637242) (lf 8389369947) (lf 8389369947)) (node (lf 9445854497302812360920) (lf 81369229656084) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361547) (lf 13086588968) (lf 10537361547) (lf 10537361547)) (node (lf 15638143175) (lf 7600977378459460927516) (lf 15638143175) (lf 15638143175)) (node (lf 7852564549) (lf 1004410478438940684) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 11946262578) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 7231925411090868355114) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1135006070465912884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465229) (lf 1080959575597105196) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 3473761) (lf 909834882237677636) (lf 112709673787531)) (node (lf 11363716799950764785684) (lf 6862891436130552741904) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104419007622332438) (lf 9150404814656219037748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 828739302619283468) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 783715955024183312) (lf 1044956067077619804) (lf 10182836931262867980292)) (node (lf 68723570860077) (lf 8855401004873196158992) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718491165) (lf 1135019264605585484) (lf 68725718491165) (lf 68725718491165)) (node (lf 114248065300118170422165562) (lf 972858889278717972) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 51131384569869) (lf 131948911853603) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829979639883) (lf 1134992876326518812) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 1004421474092253204) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 655420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 9003001997752602951730) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 918841538850160698) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227623530515) (lf 1080963973643681836) (lf 63227623530515) (lf 63227623530515)) (node (lf 1990771) (lf 91268592222216) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3244397) (lf 972885278900027460) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 1080943082922639376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 9150512901047276126260) (lf 8120901719) (lf 8120901719)) (node (lf 16577650871) (lf 9002920912068589207564) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 1134986279256350736) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 1116978477548240924) (lf 680003) (lf 680003)) (node (lf 1585337443753328720) (lf 9150666037728258162766) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 68727329366077) (lf 107763280150566) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 112163272884268) (lf 270363) (lf 270363)) (node (lf 1679437) (lf 131948911886376) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 14967079004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 115462009143366) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 134154512400466) (lf 155659)) (node (lf 1368227) (lf 918841538044854318) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 1135009369000722472) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930661) (lf 1004421476508172344) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3211601) (lf 107757508788284) (lf 5033517067)) (node (lf 30240126951443) (lf 963883583041880142) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995624981) (lf 117653516222508) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159701) (lf 9002893888271801679880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035389081661512728588) (lf 3506553) (lf 972888577434910794) (lf 10035389081661512728588)) (node (lf 12416639157) (lf 7896017190651223769104) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 9298086854736732602422) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 118757188632596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165137297544) (lf 89620667334684) (lf 101165137297544) (lf 101165137297544)) (node (lf 12027664488512300269574) (lf 810733700471226396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990891) (lf 1004379691844468744) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 11409391658) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7969822193439333613606) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 918841538447507508) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322785372643846045710) (lf 1135024762163740712) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584210991) (lf 122609103142986) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3277145) (lf 990910671452045372) (lf 24740957921293)) (node (lf 1482805) (lf 1117010368419266646) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9297969756748374245422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187076642734132) (lf 115458116829196) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 3539327) (lf 1098999263142838352) (lf 14161191059)) (node (lf 138001260109995) (lf 9298077826646756917264) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 8855419042361449857082) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302006923448) (lf 7305793440084505690132) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111123) (lf 107214463729704) (lf 14698111123) (lf 14698111123)) (node (lf 14564237449) (lf 8855355975473992138780) (lf 14564237449) (lf 14564237449)) (node (lf 134155989721284) (lf 1004418175020449804) (lf 134155989721284) (lf 134155989721284)) (node (lf 8658067577) (lf 108863999754296) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3326265) (lf 972870983906623530) (lf 1006706695)) (node (lf 1053944579064422562) (lf 918841538581725238) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465169) (lf 918833285130780716) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 122610042896472) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 3162467) (lf 909834884116725828) (lf 112710479126669)) (node (lf 134702322573461) (lf 7895909104260166680592) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 9150422829054728552500) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 972854491232043020) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 878300893047848976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810909) (lf 9150666003643397701648) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 9298140910026889052236) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 8117513229723985657876) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 136347495235619) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233316286277107722) (lf 9150666010240467468316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642343) (lf 14966636582) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227907) (lf 15570108476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1044936275599523896) (lf 1122313)) (node (lf 11745452175) (lf 981891933633462330) (lf 11745452175) (lf 11745452175)) (node (lf 102158438002440724053245970) (lf 927843783054671916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 9127297032) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 3375473) (lf 1098986069003436100) (lf 9731956871)) (node (lf 135802102669491) (lf 837748699420786704) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777879) (lf 1080962874132299828) (lf 1777879) (lf 1777879)) (node (lf 66528440295513) (lf 8117513225325939146764) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1761431) (lf 85764860043292) (lf 1761431) (lf 1761431)) (node (lf 1728707) (lf 819740897712635932) (lf 1728707) (lf 1728707)) (node (lf 1585337443484827680) (lf 1117010363385823316) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 114852675792889672658419772) (lf 115459861659686) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 117660831105068) (lf 221199) (lf 221199)) (node (lf 44535388921869) (lf 1080959575597105192) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465828) (lf 1004413778718703654) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 13556645962) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 134154915053656) (lf 1138821)) (node (lf 30239724216359) (lf 981891932828155950) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 1117004865827602472) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1004413780731969604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3277139) (lf 1044942872669356092) (lf 11476770955)) (node (lf 102816619602099) (lf 1080977173353726030) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076869) (lf 138546787287084) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 1044909887589253128) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940489) (lf 3375485) (lf 1044946171472969802) (lf 9731940489)) (node (lf 16711622839) (lf 9297969740255699828752) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 8855401025763917086774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 134150351650836) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 118759605043336) (lf 981891931620196380) (lf 118759605043336) (lf 118759605043336)) (node (lf 15503843527) (lf 9297969746852769595420) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 1004413776705437704) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 107764085456946) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 9002893904764476096550) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 981883680853491747) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 1135039055815114792) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 122609103372362) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 3391835) (lf 1099005860212703292) (lf 42334217805837)) (node (lf 33538661834773) (lf 1135026965952036954) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 918829987132964910) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 9396125708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 13086916643) (lf 8117540285406610391122) (lf 14161240211)) (node (lf 137451504287914) (lf 8855364976076177129488) (lf 137451504287914) (lf 137451504287914)) (node (lf 8389369941) (lf 7896134317226884448332) (lf 8389369941) (lf 8389369941)) (node (lf 8389615723) (lf 7969876226739257507860) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 107214866432040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118760544960648) (lf 7896134290838605381660) (lf 118760544960648) (lf 118760544960648)) (node (lf 6912794663) (lf 14966489108) (lf 6912794663) (lf 6912794663)) (node (lf 1056889) (lf 118759604551736) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 1044928579286925354) (lf 4764917767)) (node (lf 33538124898317) (lf 981891933365026870) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 981883680853491756) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 76974940848136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 3309923) (lf 990899676335702084) (lf 918813498284261508)) (node (lf 1098979476296319124) (lf 9297861653864642740240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 7896125296833490157620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130803) (lf 7969876222341210996748) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 927831143100301328) (lf 10537312389) (lf 10537312389)) (node (lf 516151) (lf 783712100156768284) (lf 516151) (lf 516151)) (node (lf 138553297944732) (lf 981897974504915022) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250171) (lf 9002983966861419020308) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 95668450738220) (lf 121506572230805) (lf 121506572230805)) (node (lf 129207314784459) (lf 98959536521256) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500738601) (lf 1826876) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 13153992772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 3162443) (lf 7748515317645549535288) (lf 9740061023700435124228)) (node (lf 16040452239) (lf 1116999922454822970) (lf 16040452239) (lf 16040452239)) (node (lf 133605092909203) (lf 927853678659469356) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 9127460872) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3482023) (lf 8117513257211776352326) (lf 13892706443)) (node (lf 135801968418983) (lf 963849490866208784) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 8855401024664405458996) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 990868891083964428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565911115702338) (lf 85767544471580) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942183) (lf 1135026961187029076) (lf 942183) (lf 942183)) (node (lf 139105067245789) (lf 11140956198) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 131952334995500) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 918833285130780712) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 1004410480452206634) (lf 7315742763) (lf 7315742763)) (node (lf 3408145) (lf 13556875338) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 15570108496) (lf 90117)) (node (lf 122056126677134) (lf 138549404860460) (lf 122056126677134) (lf 122056126677134)) (node (lf 44535388872717) (lf 1116991671687872552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1004418177570586674) (lf 16040943787) (lf 16040943787))) (node (node (lf 1122439) (lf 3391821) (lf 101162318168120) (lf 1122439)) (node (lf 1433745) (lf 963882483530252364) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 1117004865827602476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 9127690248) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 3277173) (lf 945866977925791818) (lf 1187857)) (node (lf 1107986125593821334) (lf 6641611572038928285712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765561280206010400794) (lf 9298140896832749518900) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955258445950812216) (lf 97866467393556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416376969) (lf 878301993364799516) (lf 12416376969) (lf 12416376969)) (node (lf 15369609413) (lf 1134992876326191132) (lf 15369609413) (lf 15369609413)) (node (lf 1990885) (lf 9150666042126304673878) (lf 1990885) (lf 1990885)) (node (lf 140754468946140) (lf 108863060230186) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1204359) (lf 3309863) (lf 134155988795496) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1135002774548742190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713499443340) (lf 117653516222504) (lf 112713499443340) (lf 112713499443340)) (node (lf 110016824881924623630434348) (lf 1098986069003108415) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624369291) (lf 3490133) (lf 118753162035260) (lf 13624369291)) (node (lf 133603213631667) (lf 119857706909780) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 1135026961187029036) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 91268860657676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570207763) (lf 3539325) (lf 1098993765584617552) (lf 5570207763)) (node (lf 1531963) (lf 8855274904083629555728) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 8855355991966666555450) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 7231952420594004721684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 2953117731) (lf 6107144219) (lf 6107144219)) (node (lf 14564253893) (lf 837755298235498524) (lf 14564253893) (lf 14564253893)) (node (lf 7047258181) (lf 122604674187272) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 118759201898546) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 9003001991155533185062) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 1116999922052169780) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071978770998050958) (lf 95663149137964) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 14966161488) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 7969885260326791331908) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 702640709391581200) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617969311018801217558) (lf 7527091336166825705524) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1117027414004498612) (lf 7231889365801174908940) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190509587) (lf 89619861667856) (lf 1098993765584830546) (lf 46731190509587)) (node (lf 33539064504349) (lf 1080943082922999824) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556749) (lf 981896874993287244) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255266907) (lf 7748542319452104507412) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537050976269) (lf 117660831105064) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 981870486714220572) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 13153894460) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 972875381953134642) (lf 13355786375)) (node (lf 1351139265865949196) (lf 1135007172595253302) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 63227757764691) (lf 918834384642424876) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194345) (lf 7231790284410349322248) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973579) (lf 3309929) (lf 8560235113882099269700) (lf 1140973579)) (node (lf 65424633258023) (lf 927820693310341136) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 927840484922605620) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 7969903243938975268876) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 1080953530431176720) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 85767544438812) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 9150548944137946316878) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 97867675353126) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120956816408724) (lf 102265520603180) (lf 120956816408724) (lf 120956816408724)) (node (lf 8634004080183119200394) (lf 5637505064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 1826896) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 13154222148) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 120960372670546) (lf 90119)) (node (lf 319523) (lf 819750800632234030) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 1135007169977434152) (lf 59929625468997) (lf 59929625468997)) (node (lf 1126030764498567338) (lf 1004413779926663224) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812045835) (lf 3440975) (lf 9003002001051137835064) (lf 1812045835)) (node (lf 16107552912) (lf 1135019264605519907) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369429) (lf 1080977167783411756) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 74772159889416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 3375481) (lf 1098989367538090058) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 7527082309176361648144) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 8855274924974350483510) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 108861583835156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14563844233) (lf 918820090991370268) (lf 14563844233) (lf 14563844233)) (node (lf 56630687948871) (lf 9297942725255005323292) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 122605479125012) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 118758665027626) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335435) (lf 3506473) (lf 801731997163995174) (lf 1335435)) (node (lf 1035923583015338118) (lf 837768497676632116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 138546787287080) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 1004418178912763974) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740957888523) (lf 3490135) (lf 972892974139195452) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 138551552344148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 7527082325669036064814) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582258228) (lf 107761535320076) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659219) (lf 3441023) (lf 1098997064119550032) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 918813494458548240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 1080966172667183162) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302812360888) (lf 972858889278554132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 95668450738216) (lf 12550643867) (lf 12550643867)) (node (lf 14564253833) (lf 918820091528314908) (lf 14564253833) (lf 14564253833)) (node (lf 16443580645) (lf 1004411577950584844) (lf 16443580645) (lf 16443580645)) (node (lf 1958111) (lf 134152364916786) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 7748434245155675324458) (lf 13221666949)) (node (lf 102816082649227) (lf 1135014320561684532) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 1116988373152940076) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 122609640243282) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 3490145) (lf 7748542345840383574084) (lf 112710479093899)) (node (lf 11363716799950966136852) (lf 7526974222785304559632) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441748167) (lf 9297978767246163886132) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 828739304498331660) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981046450943836164) (lf 878297594512916496) (lf 9003056064037875679324) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 9150548910053085855760) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121517887267174711324) (lf 8855401037858544992332) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599027) (lf 990873288056635412) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 131952334995496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233317385855918146) (lf 8855401011470265925660) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15503777959) (lf 1004423673115541524) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 14093533244) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 1044932977333436466) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 927848738104918074) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 1116992771199516716) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 93467615510536) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3309933) (lf 9002983993249698086980) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 1116971880478474256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 9298086853637220974644) (lf 8120901717) (lf 8120901717)) (node (lf 9150697582724241866934) (lf 972854491232206860) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 1135014318145765392) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 1134992876326158364) (lf 1614019) (lf 1614019)) (node (lf 1585317652275527712) (lf 9298239990318203011150) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 68727329235005) (lf 108862791794726) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 113260637044780) (lf 270359) (lf 270359)) (node (lf 44535388921925) (lf 136347495268392) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145189) (lf 15571083368) (lf 16175145189) (lf 16175145189)) (node (lf 3326217) (lf 118760544075846) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 120960775323736) (lf 286739)) (node (lf 1400995) (lf 927848737299611694) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947084) (lf 927853678659469352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722662957) (lf 122607895412792) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 80396297311661228071944203) (lf 3162451) (lf 945863679390810172) (lf 80396297311661228071944203)) (node (lf 63225610018867) (lf 981897981551394894) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135158341) (lf 119852807913516) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159669) (lf 945830694042075144) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10035389081661512728584) (lf 3187075) (lf 9002983996548232970314) (lf 10035389081661512728584)) (node (lf 12416639157) (lf 8043591143241168617488) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 963870381587464246) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775325369) (lf 120956211920916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118757323341960) (lf 107212853379100) (lf 118757323341960) (lf 118757323341960)) (node (lf 12027736546106338197510) (lf 8043591149838238384156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925315) (lf 1004384089891045384) (lf 1925315) (lf 1925315)) (node (lf 1007679) (lf 134151828045866) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1089541) (lf 3326251) (lf 972868784883204134) (lf 1089541)) (node (lf 57728185999399) (lf 927848737702264884) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920481182758551566) (lf 1080983764853276712) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449960527) (lf 1004418179181199434) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143965709) (lf 3293529) (lf 1044953867785797692) (lf 42333143965709)) (node (lf 33538930286643) (lf 1135024766928781398) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400518164) (lf 819750795330633774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028083) (lf 118756651761676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 107214061027363) (lf 127550597431376) (lf 12013723795)) (node (lf 138001260109979) (lf 927820693713305616) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605901) (lf 9298239979323086733370) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854496202495295672) (lf 7453367392674450538516) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627467) (lf 100066497314856) (lf 12550627467) (lf 12550627467)) (node (lf 15637979273) (lf 9150503880653881835548) (lf 15637979273) (lf 15637979273)) (node (lf 7986815079) (lf 1004421473555382284) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 111063023042616) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 8117513241818613563434) (lf 1543577607)) (node (lf 1053937981793255562) (lf 927848737836482614) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 927840484519739436) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 1099000919121363032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093893) (lf 3195235) (lf 9002920942854914785348) (lf 112710479093893)) (node (lf 134702591025301) (lf 8043483056850111528976) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 9297996781644673400884) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 990868890009960460) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645553156100) (lf 878301992559493136) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 68723570745373) (lf 9298239956233342550032) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053652125) (lf 9150666036628746534988) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846315739) (lf 8560235087493820203028) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 136350381572136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 120410416455883) (lf 9298239962830412316700) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500754985) (lf 14966669354) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 884796) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541129293831) (lf 3260743) (lf 101162318004280) (lf 22541129293831)) (node (lf 16040452267) (lf 1080966176089964602) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020455122562727954) (lf 102260219002924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 107761266884616) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 3408241) (lf 945864778902536262) (lf 11745239183)) (node (lf 101717107859607) (lf 918813493921415184) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 1116991671688134708) (lf 16711885015) (lf 16711885015)) (node (lf 66528440295481) (lf 9002956940865608237068) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159251) (lf 89620667007004) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 837755296490553372) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1135024762163740756) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 118758396592166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 119857706909740) (lf 188431) (lf 188431)) (node (lf 51132458688581) (lf 1116988373152940072) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 122606687223846) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 118760812511306) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 127558113624156) (lf 1204357)) (node (lf 30239321546759) (lf 1080959579020197934) (lf 30239321546759) (lf 30239321546759)) (node (lf 121509793849485) (lf 1135019264605519912) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 122608700489796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3293523) (lf 107759387836476) (lf 13624254603)) (node (lf 133602945179827) (lf 1117005970372755534) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672078421) (lf 1080981565829988396) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 81373255860236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724123619464) (lf 3391869) (lf 9003056054142271029322) (lf 79724123619464)) (node (lf 1515701) (lf 7896026197850478526480) (lf 1515701) (lf 1515701)) (node (lf 8191345281055680184474) (lf 9150666024534118629430) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238745) (lf 7231871355800711905300) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 1080953531236483100) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 7527091322972686172188) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 122604673957896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 108863597101106) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3440943) (lf 891803991053746214) (lf 1409392645)) (node (lf 1333122668064743432) (lf 981891933230809140) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 113813078204559) (lf 1135043453861691432) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 134148204101692) (lf 80999653353768227677749252)) (node (lf 64325524299827) (lf 1117024662070427760) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254343) (lf 927837186387722286) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 134149814779916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 117660831105059) (lf 9002984000946279481426) (lf 14161436819)) (node (lf 137451504287898) (lf 9150512881256066826256) (lf 137451504287898) (lf 137451504287898)) (node (lf 6241820701) (lf 8043708269816829296716) (lf 6241820701) (lf 6241820701)) (node (lf 8389615707) (lf 8117450179329202356244) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 112163272884264) (lf 1286173) (lf 1286173)) (node (lf 127556637982856) (lf 8043708243428550230044) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040927463) (lf 1004393986301149204) (lf 16040927463) (lf 16040927463)) (node (lf 1056881) (lf 120958627840056) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4765048839) (lf 3309885) (lf 97861904072754) (lf 4765048839)) (node (lf 59927477723179) (lf 1080963977066709046) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 1080962874132037676) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 6124949611188743929864) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918820095555379338) (lf 3342691) (lf 107759387934788) (lf 918820095555379338)) (node (lf 134152566751380) (lf 79167790317584) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191327264458147414166) (lf 8043699249423435006004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8117450174931155845132) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147990677) (lf 927848735286345744) (lf 12147990677) (lf 12147990677)) (node (lf 516143) (lf 810733698323644444) (lf 516143) (lf 516143)) (node (lf 1135028616763637916) (lf 1080977167783460942) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16846119099) (lf 9003001981259928535060) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 98966985670700) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410282221707) (lf 100059182366760) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 14966882372) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 115461874925636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972292462395396) (lf 3195211) (lf 882806689282687032) (lf 1188972292462395396)) (node (lf 96218744414351) (lf 1135009371618508858) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 112155823800364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 115457848393736) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3506545) (lf 9002956972751445442630) (lf 11745222791)) (node (lf 828762948696850582) (lf 981863889644126224) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398278171) (lf 9150548929844295155764) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528305946681) (lf 9003001976861882023948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 14429905047) (lf 14429905047)) (node (lf 11953868503918561476612) (lf 963856087935975452) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 942187) (lf 1117024657037197396) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 134151559610406) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826971) (lf 131948912074796) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 98961684070440) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960523) (lf 1004421475568648234) (lf 7449960523) (lf 7449960523)) (node (lf 3457297) (lf 134153975529546) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 884816) (lf 155653)) (node (lf 2214830097) (lf 138551552344108) (lf 2214830097) (lf 2214830097)) (node (lf 59929625501773) (lf 1135006070465789992) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187))) (node (node (lf 1122437) (lf 3457357) (lf 1098979471933440056) (lf 1122437)) (node (lf 1974447) (lf 981896882039767116) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 1135019264605519916) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 134149546344456) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 3309941) (lf 972888576092667978) (lf 44531361898505)) (node (lf 1515577) (lf 783705505637187600) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 9150666023434607001652) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643491687329514818043960) (lf 101165002326036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563860617) (lf 837759151358033948) (lf 14563860617) (lf 14563860617)) (node (lf 13758931077) (lf 6641611578635998052380) (lf 13758931077) (lf 13758931077)) (node (lf 1876163) (lf 9298239994716249522262) (lf 1876163) (lf 1876163)) (node (lf 139105000128732) (lf 111062083518506) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1335431) (lf 3326247) (lf 16375513196) (lf 1335431)) (node (lf 100617059360903) (lf 1135014320159031342) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960038027404) (lf 119852807913512) (lf 120960038027404) (lf 120960038027404)) (node (lf 110016824868412175078228012) (lf 1099000917779185732) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624500363) (lf 3359063) (lf 120952453726268) (lf 13624500363)) (node (lf 133603213598867) (lf 119859854393428) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 1117024657037197356) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 93467883945996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570224147) (lf 3359103) (lf 990910671452045392) (lf 5570224147)) (node (lf 33539064487979) (lf 9150422809263519252496) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869909) (lf 8855364999165921312826) (lf 6241869909) (lf 6241869909)) (node (lf 141303956054201) (lf 7748461254658811691028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107389979) (lf 10939105320) (lf 6107389979) (lf 6107389979)) (node (lf 15637995717) (lf 8855274910680699322396) (lf 15637995717) (lf 15637995717)) (node (lf 7852630117) (lf 1099000913752653832) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 120958225186866) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 1044926380263669798) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1135006070465789987) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 963865983540641836) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 134155384815696) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 8117459212916736180292) (lf 81000834017453136398098436)) (node (lf 64325524299797) (lf 702640709660016656) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713788950) (lf 819754093865517108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135041812513980596) (lf 765688907835981836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004465157) (lf 107212047712272) (lf 990910672525819992) (lf 29139004465157)) (node (lf 68723570860085) (lf 1116971880478834704) (lf 68723570860085) (lf 68723570860085)) (node (lf 51132995575837) (lf 1080976068271833164) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255266875) (lf 9002920916466635718676) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237020685) (lf 119857706909736) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081294923) (lf 1080949679992766492) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 122605479264276) (lf 16040911015) (lf 16040911015)) (node (lf 2105593) (lf 13288128572) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 990889780731052082) (lf 11208351879)) (node (lf 1433647) (lf 1135014320695902262) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 100061195714604) (lf 47834460741651) (lf 47834460741651)) (node (lf 17248952553) (lf 7748299118475156291592) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973575) (lf 3342697) (lf 9002956971651933814852) (lf 1140973575)) (node (lf 65424633258007) (lf 79170474672144) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 8043708256622689763380) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 8117477196528920117260) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 981870486713860124) (lf 581699) (lf 581699)) (node (lf 6241853521) (lf 8855419053356566134862) (lf 6241853521) (lf 6241853521)) (node (lf 70926889558125) (lf 101166210285606) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 120956816408716) (lf 107214866432044) (lf 120956816408716) (lf 120956816408716)) (node (lf 8634058123378647646346) (lf 117653515894824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175145191) (lf 14966997074) (lf 16175145191) (lf 16175145191)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 127557442535506) (lf 155655)) (node (lf 352291) (lf 878301994572759086) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 1080966172666970152) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 122607895183416) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885787659) (lf 3457359) (lf 1098979471933669432) (lf 2885787659)) (node (lf 1466419) (lf 1135019269370642508) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1117005965339246636) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 990866690986704904) (lf 2007157) (lf 2007157))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 8117513259410799607882) (lf 82209907356971112272592904)) (node (lf 66524279119913) (lf 7600869285471334072336) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 918834385179476022) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 9932767252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14564139157) (lf 918841536836894748) (lf 14564139157) (lf 14564139157)) (node (lf 47834057990151) (lf 7527082315773431414812) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 1826879) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 120957688315946) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597579) (lf 3162411) (lf 8117369124431514189862) (lf 1597579)) (node (lf 1035927981061849222) (lf 878304193998700596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 1080981565829988392) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 1004421477447696454) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3178841) (lf 990907372917112892) (lf 15944059559941)) (node (lf 8929061900174174208146) (lf 981902379597906006) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 810743596075876398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434528969722038816768052) (lf 108861046964236) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 3473791) (lf 1044956066809086032) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 8855355968876922372112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 1135009369000935482) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445854497302812229816) (lf 81371108704276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698127515) (lf 107214061027368) (lf 14698127515) (lf 14698127515)) (node (lf 15637995657) (lf 7896125283639350624284) (lf 15637995657) (lf 15637995657)) (node (lf 15638241477) (lf 1004413776973873164) (lf 15638241477) (lf 15638241477)) (node (lf 1153058960071049438) (lf 12348522552) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 882786900221427845) (lf 3424567) (lf 9002812842170206535722) (lf 882786900221427845)) (node (lf 129205167055019) (lf 837769597188259894) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523155985) (lf 819754091852234796) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 3514795) (lf 7969903274725300846660) (lf 86321394720901)) (node (lf 101716973740181) (lf 7600761199080276983824) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 7527109350565335220276) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 882782497342455820) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645553156114) (lf 810727101253836816) (lf 1098999263142969436) (lf 10182981059645553156114)) (node (lf 33538661785629) (lf 9298122862643030704144) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766861) (lf 9150548943038434689100) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599019) (lf 1098959680724140052) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 131948912074792) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99739700883462732043010058) (lf 8855419025868775440412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 122605479493652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 14496235580) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 972878680487854136) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 107214866645050) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222141603906) (lf 1135007169977434156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 97865662087176) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3342701) (lf 990899677409542212) (lf 5301985295)) (node (lf 101717107957927) (lf 1134986279256391696) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 963869282075836468) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2039929) (lf 990868890010124300) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 89620666974236) (lf 1237127) (lf 1237127)) (node (lf 1630403) (lf 783712100156801052) (lf 1630403) (lf 1630403)) (node (lf 1585337443753328672) (lf 981902372551442516) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 68726792364093) (lf 111061815083046) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 113262784528428) (lf 270351) (lf 270351)) (node (lf 51132727140427) (lf 138546786959400) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712016101) (lf 1826924) (lf 16712016101) (lf 16712016101)) (node (lf 3457291) (lf 13288439878) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 107214061338670) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114897932) (lf 112155823800360) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 14965932092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3195219) (lf 972885277557686332) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 1080977167783411747) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 131948912214060) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 8117513223126915891208) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035389081661512712200) (lf 3219847) (lf 990902975944425546) (lf 10035389081661512712200)) (node (lf 1515703) (lf 8855247882485865283600) (lf 1515703) (lf 1515703)) (node (lf 138003407855771) (lf 1080963973643927606) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 127553281785876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118759605059732) (lf 963877533110681628) (lf 118759605059732) (lf 118759605059732)) (node (lf 12027736550504384708614) (lf 8855247889082935050268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 14966390792) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 101167015591986) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3391789) (lf 91266713354278) (lf 872488965)) (node (lf 57727112241161) (lf 107214463991860) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758518798) (lf 1117012562409111592) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449960495) (lf 1004421477716131914) (lf 7449960495) (lf 7449960495))) (node (node (lf 42334217707533) (lf 3342681) (lf 1098997064119550012) (lf 42334217707533)) (node (lf 31339638579221) (lf 1080983770423492698) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 837765193840148526) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 120955675049996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 107214866432035) (lf 1099005860212703312) (lf 14161207443)) (node (lf 138001260044443) (lf 7896134284241535614992) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605853) (lf 9298276008120105762874) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 882786896194338836) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 107214597963816) (lf 14698111115) (lf 14698111115)) (node (lf 15638143113) (lf 9298077833243826683932) (lf 15638143113) (lf 15638143113)) (node (lf 7047274567) (lf 122604942622732) (lf 7047274567) (lf 7047274567)) (node (lf 1056893) (lf 12348686392) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 9002956957358282653738) (lf 2617319431)) (node (lf 1053944578863022218) (lf 107214598209590) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965261) (lf 98961684070444) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 122610311331932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 702640716170477700) (lf 3228003) (lf 945863679390908484) (lf 702640716170477700)) (node (lf 101167217918100) (lf 8855139796094808195088) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116164759) (lf 7600977391653600460852) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 878304191582781456) (lf 10537312403) (lf 10537312403)) (node (lf 95509714816837451367415836) (lf 9298275985030361579536) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138553297944780) (lf 9298276018015710412876) (lf 138553297944780) (lf 138553297944780)) (node (lf 16846315707) (lf 9002956945263654748180) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 138549404860456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129206509478091) (lf 9298275991627431346204) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642341) (lf 14966734898) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 16375513148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 1098979471933276216) (lf 22541129293829)) (node (lf 11745419407) (lf 1080971125435793466) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222074355730) (lf 1080966172666970156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 108860778528776) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 3441009) (lf 1098987168514834502) (lf 13892722831)) (node (lf 135802102669479) (lf 927820693310373904) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 1135006070466052148) (lf 2040025) (lf 2040025)) (node (lf 70926621122665) (lf 8117540246923703418892) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642899) (lf 85766403620892) (lf 14429642899) (lf 14429642899)) (node (lf 55531042086981) (lf 918820090991181852) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 1080983764853276756) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 120957419880486) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551816850932691550222) (lf 119859854393388) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 59928551710789) (lf 819754091852234792) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 1004421475300212774) (lf 8255283307) (lf 8255283307)) (node (lf 3326221) (lf 120959835799626) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 14764834908) (lf 1335429)) (node (lf 56628540153895) (lf 1080971124630487086) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1080977167783411752) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 1004418178778546244) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3342675) (lf 1098986069003108412) (lf 11476787339)) (node (lf 102816485367955) (lf 1135020368882270286) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076821) (lf 1117010363385823276) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 666609716033650700) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 3416479) (lf 1098989367538319434) (lf 1204243)) (node (lf 16711622837) (lf 9150404794865009737744) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 9298239977124063477814) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 7748380189865518874644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378259) (lf 1080971123422527516) (lf 1946378259) (lf 1946378259)) (node (lf 15503909063) (lf 819740899725983772) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 1004418174752014344) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 111062620389426) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 972868784883367974) (lf 4630618117)) (node (lf 1400875) (lf 1080962877555081268) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 810743593928343596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 122609640030288) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 7453376426261984362564) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 1135039058432458864) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 963865983540953134) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 747674507984289804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 119859854393379) (lf 990907373990936658) (lf 7748434236364146507923)) (node (lf 137451504222362) (lf 9298086833846011674640) (lf 137451504222362) (lf 137451504222362)) (node (lf 8389369933) (lf 8855365009061525962828) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 9002893894868871446548) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 113260637044776) (lf 51129237069845) (lf 51129237069845)) (node (lf 1044953874094915720) (lf 8855364982673246896156) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577798375) (lf 1004400583371014164) (lf 16577798375) (lf 16577798375)) (node (lf 17249050873) (lf 127555697705016) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 97863783120946) (lf 9597689991)) (node (lf 59926403964941) (lf 1080971125167358006) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226540220432) (lf 1116991671687872556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577380161132323242064) (lf 8559919828922833928200) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 918820095354028164) (lf 3178857) (lf 1098986069003206724) (lf 918820095354028164)) (node (lf 134152768102548) (lf 810727101253877776) (lf 134152768102548) (lf 134152768102548)) (node (lf 9076798002144061571222) (lf 8855355988668131672116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 882782500026875916) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925125) (lf 107212048072720) (lf 12147925125) (lf 12147925125)) (node (lf 2105529) (lf 837755296490520604) (lf 2105529) (lf 2105529)) (node (lf 138553297830044) (lf 1117005965339295822) (lf 138553297830044) (lf 138553297830044)) (node (lf 9298289549712696230074) (lf 1044916484659019796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 107214463729708) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 102258474057768) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 14966898758) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 118760409858116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972292932182022) (lf 3244363) (lf 9002893914660080746552) (lf 1188972292932182022)) (node (lf 131403384971407) (lf 1135014320964337722) (lf 131403384971407) (lf 131403384971407)) (node (lf 981902380672499858) (lf 963882476215304236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 118756383326216) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3539313) (lf 9002983994349209714758) (lf 13892706439)) (node (lf 1107986675685277862) (lf 1080943082922672144) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626206978123) (lf 9298122882434240004148) (lf 67626206978123) (lf 67626206978123)) (node (lf 66527500640313) (lf 1098955282677858316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659209) (lf 810737553593761820) (lf 10134659209) (lf 10134659209)) (node (lf 11953940561512599404548) (lf 981870486713892892) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 106994141370981130044981282) (lf 1135039055815114836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975708) (lf 101166478721066) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 131954482479148) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 963869282075574312) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266891) (lf 1099000916034355242) (lf 8255266891) (lf 8255266891)) (node (lf 3490065) (lf 14093533264) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 16375513168) (lf 286725)) (node (lf 270365) (lf 810743601377476654) (lf 270365) (lf 270365)) (node (lf 51132727140365) (lf 1080963973643681832) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250155) (lf 1004410481391730744) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187977) (lf 3359055) (lf 9002956965054864048184) (lf 1187977)) (node (lf 16174669969) (lf 1080976073842098252) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369477) (lf 113255335444524) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 747672312182259720) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 3252619) (lf 990902974870585418) (lf 18143082815497)) (node (lf 31339772813353) (lf 6715425569931664982032) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191309338) (lf 9298239976024551850036) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643749955258445145505848) (lf 9932603412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14564139159) (lf 878304192388087836) (lf 14564139159) (lf 14564139159)) (node (lf 1026932878448541828) (lf 7527055294175667142684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 9298239996915272777818) (lf 1876131) (lf 1876131)) (node (lf 140754468896988) (lf 11409162282) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1597575) (lf 3375401) (lf 765703200144965670) (lf 1597575)) (node (lf 819750800901554310) (lf 819754099167117364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 131948912214056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623227781164) (lf 1004413780866187334) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 3408215) (lf 127550328799292) (lf 1155085)) (node (lf 6863008549520194945170) (lf 131954482479188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995510293) (lf 1135039055815114796) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 101164465455116) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 3383707) (lf 1044953867785797712) (lf 5570256915)) (node (lf 67624059232307) (lf 9297996761853464100880) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241869901) (lf 9298086856935755857978) (lf 6241869901) (lf 6241869901)) (node (lf 136904835801273) (lf 9002839851673342902292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537361555) (lf 4496654376) (lf 10537361555) (lf 10537361555)) (node (lf 13356277897) (lf 9150422815860589019164) (lf 13356277897) (lf 13356277897)) (node (lf 7315693637) (lf 14966423564) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 127555295051826) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 801734196187250730) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 1135006073083625524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 981880382318559276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1004421478253002834) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3440993) (lf 9002902928456405270596) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 6641530507245635469328) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104419557713690646) (lf 8855256909476329340980) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1135043461982748852) (lf 7231952416195958210572) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801187861) (lf 107212047745040) (lf 9003002018643323879512) (lf 46732801187861)) (node (lf 33539064438813) (lf 1134986279256752144) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 1117004865827668044) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 945837291111841812) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 119859854393384) (lf 51131384569877) (lf 51131384569877)) (node (lf 50032947060747) (lf 1116978477548601372) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781959) (lf 1004418175557320724) (lf 16577781959) (lf 16577781959)) (node (lf 2105585) (lf 13556596796) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 990889781804892210) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 918836589504331834) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026200147) (lf 963870381587218476) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541480) (lf 9002677715489687502856) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 3178861) (lf 8117540277710028996676) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 963849490866176016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 8855364995867386429492) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 909804097791148044) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 1116999919636250640) (lf 5838659591) (lf 5838659591)) (node (lf 614467) (lf 1080949679992406044) (lf 614467) (lf 614467)) (node (lf 6241787937) (lf 9298140911126400680014) (lf 6241787937) (lf 6241787937)) (node (lf 68727329366109) (lf 11140562982) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120956816359564) (lf 112161125400620) (lf 120956816359564) (lf 120956816359564)) (node (lf 8634058124478159274122) (lf 119852807585832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016103) (lf 14967046232) (lf 16712016103) (lf 16712016103)) (node (lf 3227913) (lf 13288210502) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3490077) (lf 14093746258) (lf 286727)) (node (lf 417827) (lf 837765199141748782) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1116994970222805032) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712109) (lf 1004418177973239864) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5033271307) (lf 3490127) (lf 909834881834975292) (lf 5033271307)) (node (lf 32439284441139) (lf 113262784577614) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 1135020364117164076) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 7748515291257270468616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389073414974177288) (lf 3449251) (lf 9002956974950468698186) (lf 10035389073414974177288)) (node (lf 1405154423445291048) (lf 810727103401459728) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 138003542139083) (lf 8855364996966898057270) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456473) (lf 115458653700116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139145) (lf 927848736091652124) (lf 14564139145) (lf 14564139145)) (node (lf 12027736550504854511682) (lf 7600869292068403839004) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892515) (lf 122609103093823) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 127554758180906) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3244331) (lf 828753596270444582) (lf 1597587)) (node (lf 8486322024707295297670) (lf 918833290969448500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 1117010363385823272) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740152582149) (lf 3211609) (lf 1098993765584617532) (lf 24740152582149)) (node (lf 8929061901273685835922) (lf 1080981571400237142) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 9150395804158429397038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676543674628493180980) (lf 9395896332) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 3506559) (lf 120953527566416) (lf 12013707411)) (node (lf 102816351084699) (lf 9150503874056812068880) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 8855401027962940342330) (lf 68725718605909) (lf 68725718605909)) (node (lf 9187586568371679461560) (lf 1098959680723976212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627475) (lf 98966985670696) (lf 12550627475) (lf 12550627475)) (node (lf 15638143173) (lf 8043699236229295472668) (lf 15638143173) (lf 15638143173)) (node (lf 16443547845) (lf 122604942393356) (lf 16443547845) (lf 16443547845)) (node (lf 2105473) (lf 107764488110136) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3506487) (lf 93463857561642) (lf 1105927)) (node (lf 837765199679471754) (lf 878304194132918326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965263) (lf 837768490630152236) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 1004423677678944344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787525) (lf 3539297) (lf 8117477227315245695044) (lf 112709673787525)) (node (lf 134702591025331) (lf 702640712344371216) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 8855274923874838855732) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 76971183144972) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 810727102260609040) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570810925) (lf 9298140877041540218896) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733389981) (lf 8855419052257054507084) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599003) (lf 7969939277134040809492) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 131954482479144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291179273090748661770) (lf 9298140883638609985564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 1099000914557960212) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 14764703804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 990893079265771576) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 963877535123947578) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 918836583665713196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896979) (lf 101164197019656) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 3285391) (lf 9003002007648207601732) (lf 9731956875)) (node (lf 101717107957911) (lf 810727101253910544) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 981883680853753908) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 76973062357004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1499287) (lf 107212853018652) (lf 1499287) (lf 1499287)) (node (lf 1663171) (lf 810733698323677212) (lf 1663171) (lf 1663171)) (node (lf 1585337443753263136) (lf 1080981565829988436) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 114852675792889672658419804) (lf 11140726822) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 13086916652) (lf 221207) (lf 221207)) (node (lf 59928820162635) (lf 95663149137960) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081641) (lf 16376389748) (lf 16712081641) (lf 16712081641)) (node (lf 3178765) (lf 134153707094086) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 14496399448) (lf 1106053)) (node (lf 1368103) (lf 963877534318641198) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1080976068271767592) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 1004411581708681284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3227987) (lf 990899676335603772) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 1080977171206242382) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 136347495596076) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415221) (lf 9002956938666584981512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956877) (lf 3309947) (lf 9003002010946742485066) (lf 9731956877)) (node (lf 16711622839) (lf 9150395787665754980368) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 1116992771199762486) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283609) (lf 9932996628) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 118759605059720) (lf 981874339434151964) (lf 118759605059720) (lf 118759605059720)) (node (lf 14430101703) (lf 9150395794262824747036) (lf 14430101703) (lf 14430101703)) (node (lf 1990851) (lf 1004400582565707784) (lf 1990851) (lf 1990851)) (node (lf 14093889000144529899582) (lf 11945869362) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 7748515307749944885286) (lf 1409359877)) (node (lf 57728185999369) (lf 963877534721294388) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920480632667160590) (lf 1117024657037197352) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927759) (lf 1004423676739420234) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957888517) (lf 3359067) (lf 1098999263142838332) (lf 24740957888517)) (node (lf 64325255864371) (lf 1117012567442522202) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 9297996778346138517550) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 127552744914956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 112163272884259) (lf 134148204101712) (lf 12013756563)) (node (lf 102816283967642) (lf 8043708236831480463376) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 927853679062138956) (lf 6241820749) (lf 6241820749)) (node (lf 8389615731) (lf 7748515297854340235284) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 102265520603176) (lf 14698373275) (lf 14698373275)) (node (lf 127557845958852) (lf 927827290783072284) (lf 127557845958852) (lf 127557845958852)) (node (lf 7047274535) (lf 1099000914021089292) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 115461069619256) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 9003001993354556440618) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 963877534855512118) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436448785) (lf 963869282075574316) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913489) (lf 134155384815724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7526974222789667537028) (lf 3260771) (lf 972885277557784644) (lf 7526974222789667537028)) (node (lf 134152768102578) (lf 9150287701274697891856) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116066455) (lf 918833285667848244) (lf 135804116066455) (lf 135804116066455)) (node (lf 113038991888536552793096246) (lf 882782498147827724) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925139) (lf 918841536031588368) (lf 12147925139) (lf 12147925139)) (node (lf 516155) (lf 85764860084252) (lf 516155) (lf 516155)) (node (lf 121510666272924) (lf 963883575726997582) (lf 121510666272924) (lf 121510666272924)) (node (lf 16846250203) (lf 8117540251321749930004) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 138551552344104) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455051) (lf 95660598984744) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129454227497) (lf 14966784056) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293443) (lf 111063828348996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188959098322862084) (lf 3342663) (lf 882806687403638840) (lf 1188959098322862084)) (node (lf 16040452263) (lf 1116994973108994106) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 1116994970222805036) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 111059801817096) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3457393) (lf 7969939304621831503942) (lf 11745222795)) (node (lf 100617327796375) (lf 79170474704912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 8043744285419708792884) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 972854492574449676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 107212853051420) (lf 12282159239) (lf 12282159239)) (node (lf 46734412128261) (lf 927827290380140572) (lf 46734412128261) (lf 46734412128261)) (node (lf 876647) (lf 1117012562409111636) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 127554489745446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269911) (lf 131948911886371) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 837768490630152232) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795)) (node (lf 3375377) (lf 127556905664586) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 134155183489116) (lf 1597573)) (node (lf 56628540137479) (lf 1116988376039227438) (lf 56628540137479) (lf 56628540137479)) (node (lf 120960038027460) (lf 1117005965339246632) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623630630956) (lf 1004421477313478724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3391829) (lf 972886377069330492) (lf 13624270987)) (node (lf 133603213615283) (lf 117653516222499) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610181) (lf 1080983764853276716) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 7969660049559096819724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1543675923) (lf 3441021) (lf 972892974139195472) (lf 1543675923)) (node (lf 16711622837) (lf 9297978747454954586128) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 9298276005921082507318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 7969741118750436147220) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946378251) (lf 1116999920441557020) (lf 1946378251) (lf 1946378251)) (node (lf 14430036103) (lf 8855256896282189807644) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 1004421473286946824) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 11946033202) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 1098969576328790054) (lf 4630683653)) (node (lf 32438747504683) (lf 1080971125033140276) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 837765192095219756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 122610042732624) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 3244381) (lf 891820483728162884) (lf 81000834017446539126980612)) (node (lf 33538930286613) (lf 1135039060579942512) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 1116988373153251374) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513076) (lf 7969741114352389636108) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 878287698908119056) (lf 9003002015344788996178) (lf 1220629)) (node (lf 1126002723126591642) (lf 963849490866536464) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 9150512914241415659596) (lf 6241755165) (lf 6241755165)) (node (lf 8255332443) (lf 7748524305053594992660) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129505521685) (lf 113262784528424) (lf 51129505521685) (lf 51129505521685)) (node (lf 127557845958792) (lf 9298086840443081441308) (lf 127557845958792) (lf 127557845958792)) (node (lf 15638257863) (lf 1004410478975811604) (lf 15638257863) (lf 15638257863)) (node (lf 17249050865) (lf 12348915768) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 8117459203021131530290) (lf 10134560903)) (node (lf 59927477723149) (lf 1116992774085738550) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 1135006070465789996) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323209296) (lf 81372987424776) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918820095555379332) (lf 3211625) (lf 7969939303522319876164) (lf 918820095555379332)) (node (lf 1499191) (lf 819734300642836496) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 9150503893848021368884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 9002893890470824935436) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 963877532305375248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2097336) (lf 918820090991149084) (lf 2097336) (lf 2097336)) (node (lf 1827035) (lf 1135020364117213262) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 9003056024455457079316) (lf 2072701) (lf 2072701))) (node (node (lf 86321998758028) (lf 100066497314860) (lf 86321998758028) (lf 86321998758028)) (node (lf 8634058124478226456770) (lf 112155286667304) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282160193960349040680) (lf 14966931530) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3482023) (lf 120959433146436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188972292932182020) (lf 3293515) (lf 972878680488017976) (lf 1188972292932182020)) (node (lf 131403384938639) (lf 927853686511222860) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 981896874993221676) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 120955406614536) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 3178869) (lf 9003002008747719229510) (lf 13892968591)) (node (lf 1107986675685277846) (lf 1116971880478507024) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 67626072694859) (lf 8855419039062914973748) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950943320) (lf 91269397528596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416376981) (lf 878300893853155356) (lf 12416376981) (lf 12416376981)) (node (lf 11953940565910645915652) (lf 1080949679992438812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 1135043453861691476) (lf 1892581) (lf 1892581)) (node (lf 140754468946164) (lf 11408998442) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1826967) (lf 136350381572140) (lf 1826967) (lf 1826967)) (node (lf 51132727140421) (lf 981883680853491752) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 1004410480989077554) (lf 7181262891) (lf 7181262891)) (node (lf 3522833) (lf 14496235600) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p36345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b949398edb07ea3be2939cee524e60fcc76e52758b460dfa939c3f91dcb3b9c772840b1da949c62fc820d011a490412391b90fdd49be3d087990e6149b63d98772a4d705c426e51a586ce17fc8d29260a4d30fec1fb90eca4cf00f492f526583ee064a931c67b0cfe0ce2930c20d0122091a92fc5a70701497620785a70bf20d8c106808d007a091c416838090d32304434525b83ee065a92cc8c11009495e33286630f59495610a816d026608b42c582aaa4a721ac403c85d100d49462c4858b0eb945de2e59176a49f051c0e7524d89d615b2925c7c10f054926318835b01ce09a2923c6310c2e1972922c7bb08b615ba921c3630802169c1be5241811a475291fc66d094604840a782951082200291ec0df0f7a1eb291dc36d0ac615841d052398e221c8c3d652378946053a91ac091048921064898840a46703d408d52319f5e08c47b4522f9fc616947f2522d9ee608c47dc522ba456436c2d49136a45716942d390dca45304ec24142e986b20ba2913c03906fa01dc912c7e510c5488e01c837ca4430db403380ff074108ae108806d04ee08aa90fc2ed22ed487604d83e0a43706b40d483e0a43315848c08031034e080a90bc45b089e2ca290ac9271071484e2b781cd24232314907c91d101548360b88196a3e31b448f840df8e9a1d2c2cd40db81b6006406f520b842208aa904c09b07c545de1089176a40f481c86d8ed72191481e90383f707ea3bba903d109081e3b82902c5ab0e3a17c2901c1f1022148063a785510f0547fe57c8283188947f60d185069daf0ff41fa8ed6a3f718c432f51f98c62086413544438ac603fc22151f781360f928fad1f521b6103477751f58816104476b51f39dda44bc20790d89197233446551f186b20864318826b03e60baa8f7c04700ea00c28f6c16f062a065a8f5c747034a0caa8f4c75923cf18f43d651e58abe1d6c3d651e38d1204ec15551e18cf2166c36d86c2a3a315f48e88624a3bf16e402d83948fcb24543f251dd80ae01ea8edc26523b3040c14547338ea21eb2397c7330f361cba8ebc767082218928eac0350812042405f48e990ca19643e9c7d311d218828e9c7cb10c14746473891311a1473e2fb8620a39b010408c80d8a39717e412e8620a39303540eb8202a38f0df431291bb90ca46ae48388e8a3531944145519b8ed21aba416d19b10591f563ea89030d5d469e374817b05fd21e643c919b922621828cac17d0405463e2d4803f09560e028c5c5970b062d8620e838690df1a1c3ad82ac9043125c09181508f9f1ba40bd84dc8e2b081c0fa856d1026249c461470b8e161c543d647878e0e1c86425892712151c3e04c80d48c4f0fbc8d546238e1e1c843d6412b86de04aa2b9c6270ae6188a26bc17f040504b62fb83f90c4904ae30480a507c5041604c826f04a501d6096812b0405001e08280072009002626b86ea800f46a4073810500ea03a408180e1006e46547868007234e0dac019800900061e1c1f484191fe2378c2fb83cf10f61f3c410886f237646bc7b78fe7042201b48c581d70196471a221c64d08851e1e019919701be03640ee809901361e1480090071f0e3f243c38ff096b3158c3268446904b096c7c64007806e3c348d3836b0066001c8c78386800f0dac01990031bc6001c7b7821116b2075c065882496b32d645b083a504ee1112003c00723351e1e3b4825b07f232123c2c7850f321e1a8b7c21505a245ba8d5c009000646aa8e3c203025600c28e2c563088546ce12d91b2904b45f410147dd8fba2092003c009000e00042dc82210726208e4118875918221d28e1c26f051546768ce882ca3831e5c32f8925237f249c47851bd922621e2436c36b070d1f2e3e5886ca377001c00085b7044146a608291a92009221647c8884a35346540dd80e7020a03a4081918b806646a48c8918aa32f0dac8cb4f858bf217dc7c251b9922620b28dbc02902bd46560829194a36b46b443d51b3800e000c2fc8244a36305c410148518fba214244cc7d5113146be00480010b6a0e4a46fc7cf11bd46b63e7886ea35717dc1e751a981aa02647c351a780723f628c5c0330012001c001918b01be17fc1f48245234b0f3c8d1c7d910614686312919f90f2467648988e6a3370e947f351998b5616b47f251978b5e0e1a8cac0351d5d21fe097815e8fb31f6443f51938f6e1c0a8c8c25b1f91463e2d69002903f244c40f4843908620be483882ea31b16dc2f0518b81aa026c7f851898f76197a8c3c13102bd461608a918391921fee47c87faa30305d40bc8030a2ff05dc0b98030a2fb05b40b58030a2f71d3c0d6851ca2f3186c05a8412a2ef01b411651758abe0f4c22147e190a6249c48c47df8c6211543dd80e7041215bc46188c90fc21f7c45b87fb11ee141c08883fd0cb945ce166812f05551b1e058810a8d831b1c2c186c0a2e32d142748b3ea2df04bc33f82aaa2db07dc0f2516b82de065a8b4c1a9035a0f928afc79f0f3a0db41b78446a2bb07e40f2515ba2b6457c8ae51679f6a3f241598f9ea2bf457c7ea515ba2b60b041598faaa2cb118454151638f3245860d5833aa2bf0adc7cb515d9f5a456e7e082bb1f29456603280690405453e024914ea2af011c0af5155890e12647a8515386c612841bd5151a2a2454c01a8e9aa2a7397c8a8c037007639628a7c419070d) (ReplayFast.packedGroup 6 0xfbc76b410584260412134c35b04d1090e1068242848f08341234249841a0922122c20d04890e3e1b2838e872b0d941ca42eb86b20baa111c20b04450886105822084d70d6c135426786b6099a1e7c367079d0b9e1ac82e684db0d6c1364297841e0a5a1bec36306f9217e01f915286f30d8c1bc438186c60e02238c36908e10e461b2839087270d941c9446d86d211b223ac36908e911be1b4846e9027217c409485990be216241fc85f107d1ffe42f87fe83eb23340fa48a3919a228a407c8cd101d223e466888e90bb233445e47fd919a1ff200ac85d00291fd642e87f48fd721743f5484590ba21123ebc8c10fad22ce46088b28fe723043f9489b9182226a049c8f9012523de47c88f6911b23e444648a1921e2282424c90f109122a648788a891df247448d48b9923a22e244fc91d113d220e48e888290ab247442a4835923a20d246ac92711a91f6e49387da916f249c45b48a5924e2292443c927110d214e49388529097249c42546d791de1b5a481c8ef120522c647788b0917f241c45f487d920e21f23f8c9070fe122be48a88ae91232454448481d922620723e4c9130f91224e48988928f2f24b43cb490992621e5a46dc9290f2d2366497879691af24ac3cb48d5924a1e5a3a4c9170e911b5e48486d68afb235c2be48d391aa15f2468c8d30af92076468857c9037236c2be481991b215f20fac81b03e9205e40c81f4902720740fa47ed902e07d23edc81303e9024e3f68092802b1f6c00a47d78fae00523e8c7d100291f363e680148f931f2400a480b840e15bc462891d101606840e7891b0e7a1dcc461892710a60af4195530d88520f92985c04b10d90cae1ab832a865b0d5c19643cd86ce0f321e8c36707a10f2e1b383ca88e70da4239515589424552976c21325d94a763d1929ca537084494d4b6186d62d82935c56124d54abe10992aea507034494152a386e24a8a984c31b06bd4c1e2d68fe2a43f172c90f524584124912930c5ff24c1486e1b7921aa43b0dbc90e52298d1248a28fbc36f23ed463e1b1918e90df085443751eb86ae47aa904c36f2411477e1b291dea31701248c5517b8aa245ea223c563088d093e109824e84a7084c1294251842609428a7c36f229d14662af851887cf0dbc1f343e186de0f821efc36f07bd45ce10a91728883158c220443f8ac610fa222c563088911ee1b8847a845b08441164229842208a2117c211045d09561098254854f085415342ab842a0aaa241c371090511f61b8847c844f084411344e18ac2138226fc56109bd13762b084dc855f085415742a9842a0aa2156c2150559095e109825687430db41d043e386de0f8a1f2c36f07c912061b8848089b3158426c44db8ac2136a290c55f0a4114762af851c8a37157c28d451f8abe147a8b4c36f22d14b961b692e4a5bb13c496e529986e24a6293ec21324f91f3e2b087cea3c708548f153058096465a97ac35909c613c46798cfb0f6a4bd495e5303a2ee08b42e083bca60319647da422b8b9608aa40ac81503e94bfe01f837ea5fb054497dd25306fd20164608805029d4be62c586bea5ef05c481c81929157233445552f58daa05a446382eb109b243c42652f38356077a978c189031a0f02977c6ad06fe21a44824f2182424aca78dcf1b1e414bb6138809d04a54bae92c8904a5d30194971920aa5cf018403683bc84ff1eb413f8202a5cb01b42e583a0a5c703ec07b803086ff0d8c1bf52e18b1a009c90552df82de0bfa90bc455242d40de652844f19193c7678e84890946127c79b4f1d9e3a125c2498f389e3b3d3c25590de88ff0dc423f4f1b9e363c7425590369e37125c2498f1aa5bb05c482052db8342073a96cc49721c14b5e255849721c54b563dc92cf08c222dc45c8927123a230c453924d03d61312969c7b909d614ec95e92d1840e233c0e7881190be2042967c1a50e8e4b362308504a597021c0c850338ea20ce278fcf131fb63c242488fde9d7f3c7c81981c31d7d4b2631f863d0b354b1e0b782faa58b069c01852c3840e14ec960c7b9249a1bfc95fc8c7121b243c48652bd840e14ec2b652bb8b8217c2774c3f5081e3ba295ccf3d21d6122c87252b79eb643bc24a913ea56b1e6c3d0877ca5670d8c01f814f24a60dfa23fc68908fd41062b086e5073a137a81cc56122ee4a6c37284de9e433c84820849520713cbe79790af092a427223fc13b08fd4ac60d184610a054abe1b786090b354ab6023870e96c301245b052ab83ee0642419c85d10650e1e20b8386a55307fc0c852a783224a960fb81e2a54704c424052a1a52e4a6a94fc48b092a379c1d88ddaa53b1e743c1529b80c208b294cc55f0ac211ea94bc5c90b8a1eb214ac20f05294a4e1b8813108fd424e84984a7092a42b2849d09325254a563a8833aa527425c85683b1091642c2849c49d0922071c84983b121553c4e9498f0f091a3c4a949c4a7092a402a948c5f9041a096c8e851e78f7e479a947c7c106bd4a361b8847ea517238c3f4c8c10fd14a260b78300a18f431c869842d21b94a1e10885c1045146fe07383590c621eec22d91f90cbe20e68df8838a50b039c13552838aa649fa940c751067949fe0d581e4a4fb18240528254a4f71ec434e8772a4f3168c2f0464b8c96191c2cd5277896e13b21bdc36306f549ce106808d048d497612e925c9dcb)) (q (ReplayFast.packedGroup 6 0x244c133879104ba09643ba44c98f6a2c5c10491a9276615bc46488f7118a220c46388a918ba185c9e7865d195e1e543c886290c5e4e5c67483490ac6110c07f844519a20f0c1c481ab22f20e5c1018cdf19f605841e984c91a02118467953af8b561b0a8d4d3f71a1246a468293fb01b62c5c5cb820518ba02c41428caf01ce04443fd88c90fee221c3df93af274e18a43d186630c8215ac9258ce909c6107421a8389076d4fee58b8b97040a317405891a91a0a0a1465780e702221fdc90a8ecf27f64ebe9fb8d09235234143df8c5d162e2e5c05893a7275d4fee314826927db096c77751a9a7f646a406d93f71a121f0458b8b97040a4fb49d39000a7f731745cb8b1701624fec99e8eeca7f72c5c5cb91a927ee342462e80b11d9e0d1c66887511b5e1f041028523248a23243fd811101c203a41af8ce9062a193422287ad072e0e643bf86790dd54fde62e8b17172e02c410293f71a0a0a1465780e727f304443fd88c927514fde62e93f586a6185c85453e5a3064eaa3efd245118622dc3a381a527221f7c2838ce927ca32ba9f9c8b911894fc62308500a7df4e9c2b753ed814e2c5c291841b248a110c4648ce90ff64fae0748110a7d31e0c2d7874b0d854f9e31780e911f94f961e18442a74701c41dd5219819a48628fcc1a1274520e631891f9107219729f1c1a7035200c296ac5230a4e4b529f0c7bb0a7e15bc46488f7050632bc62e863127bf186432e53a386964e8a9eec67d25254f6e3fd8816911322e444453d991e219729ebc20901ce04443fb87fb242a23242b7878d0f6a09a4684823d047e33449eac1ab25014f4e29181e5273706b49cd53d18b5e1b0a9e7c7bb04124edc9349244a76f18c407388c3119248543fd88f724924edc08853cd834a1d1c3ef53cb8f361e843c153c98c4a4f1e3fa88eca3f747ec922536581c203fc9b288fca78b33449e1c7510f054f0637087aca77f0f1431d84328d071a0c3d653bd8c7609a29ddc61927734914462883504c14ede12e865ca61b4c3421353b5807a030a9d9c5230a524b5696a81e4a763039c31888fca75f08141428caf1806317407381110fee1fec90a88c9275215bc684878d04d2244c11e823f04323344664875125020ce40fd928f05e21eb29d6c315199118e61a58638a757039c08853a98a821ed42b751fb919223dc3fd88c3242a039c31891fb122608d408953a78a4614ac3c1874f1a014e960d093a38e7a0cb28d8c56123614e860ac9380a73f08fc196539d8fea206a9a5d34b19bd4e6e680852519e54d9e3a781ad26cd4e66999865ca72f1eec98a9244a72b460c2b8539383fa06429c8c747078a141a9c7c541246d4d263ad8520833b06740e75237840e116c0589245269223240f887fb02211b4e36a8169098d18e639e81a106ae15043da820711862314429920f11de0cb419581cf03a21dd43b99237011a17e433681210166188447391b91082207412282950da618e446a53418c5e4d029c6c04701ad0a963aa81af054a0cfa40ad20f10294e2e1f38422a7131dd4491c81112454e1e0d2874706594c760e8931d02214e161e183d31a021cec2808773091233ca9c1c1a50a0d4e060aa8030a6ff0f0c1e992551a014df60fe8192a6f7038407a82690c7633a29bcc5c126ef0184905537583fa06529b9d3150add480e90181d0a6e31704905536f835a147a9b6c62f08654dae0fc811aa6d31cec283536787a6147a9a4c20726914d963178ce8a6c7021c919536187a6110a9acc7b326b24912998c73d125a18c411f88f1242a214c9988268a6bf0f4c9aec1b70eb6147a330c7a709bd196e330878d0cb54d6e103856ea6b3231446488ef11ee4d5e3ba87910cb94d563d693538cf21b0a9a8c08702354d3e07080f3195e18c49a6c23f04d14d2e29b8cf2a69349149a3d21103a14d1609f8192a687081c3dd844f19d203d491980a708360744220920f072e231467d84e50ad94d060748432a67f06840e8533d8a7633ca99dc09b01b94ce60e892110add4cde1448d04a66b1d3c28f5333a65215c2998c1f106594cbe0d1873b25994cb6317865ea65715bc994c8cb11f54c9e44387f6a64b18ec13553238b824a6a990c113263f1ffc32f531d8ff6203298dc73b0a094c6645484c4a62f07f40cb53158eea4c4e47788c4a6234914987d18302254c0e1be92f790d22062977c42908460f4c2ac52e991aa230a96ac1ad1a014b0e80d82331ee946161048457016a46142b752c180ba017c10152b98fae2062950c45b230a4912916d22d1cf923f6088865d0fff1ffc47e52858c82111293ac5a925dd49c6481857ca4d314e467952678c82199a92fc39709bd495639d91fca49b03a408952478f6a15042b6524182761a24156523f802e008c0af52378ee616943ba51c9808e47228e3c363238d1f7e29387dea46b0844981522784224bda911c6cf25a9484e27592c0a3eb084495051f3841e48fa8f8c2072425479e1b19226a3af0c2c8f851a584224ba28a9c4eb258540e610890389daf3c7495c4931806e48da497c7b9249924b63d99246925716948eb4929a3ea47ca363c2050d8d249e1fe9268924b0974938491d881e499a48dc03924e9245e3a691e6922b02448d2438786de0e1a489c35b2509243e0b79254920f0d8c92f48f986c6488a466c5ff2469230612e9240917b) (q (ReplayFast.packedGroup 6 0x115459753e183564a529edc45708b6354a9ecc67f0d854f5e0d18531249d4f4e0fc92ed06794f160d087470a560cb466881d0a40723549ec47fd840a1ff44079202a77702cc102845727f147ee102845b0f7614ec8fd53b381d2081422893f8a75b460c08853a78f7608249f3539b82d21b540fa884f05d14e5e9ed8110a713010406a537ba6f606c4153538580aa088a9bdd1e326f60aa29c0c73b0ee94dfe66881cea6f71a1c28e486f8f4221bc17f417382e60bea9b9c43326cb22344645359851e47aa9aac12f054d4d3e0bd84dea69705c426f53438a7232ba99bc56d25eb4c4c3b952d58f6a4dca962c37106de146a8d4c6d505d145b61ed81b50a3d34261e98d089da71ecc1028617016223f2746c071022534263cc879d19d3147c0fc91c499bf248c0e84cd1901e215a664c1a10e7a4e240e84caf8c2e116c9ac4c5d808e0352405c5411015300e0b8925e962f0a3417f4a4383461412520c1f90a3d24b63fa886a833b091c02a87d7106105060a0819c907321f43e846c78bc2132646f8862847720e411d8289162d08ee6578d0909921b1c11d883908a233a42b1845719be290c520892d19a206ac93f81e301a6032c142917d040603f4018812f06760cdc3ac8252925b24b41a48c5c925b1b1c11d8839148629044968c0319d203d432084450736332406380cd0062069c0aa81e2999303d491981e722da079402181a91a09300e36384c90476290c520844919be03440f3915d03ca332408d492d90722c5c601892d1a11300e26486c7047620e458b845719be300c06580d308a233a43208a43148245f468281f901fa4e040f14d058ac61114101839b2589300e41c84c90d8e08ec2288ce90c82290c52081e722ba07949d98ed3088a069c0d48109073600c40218e8c9073341441c8b17180633a4363823b0992290c520845519be034491981e703ca3326021808127c5300e22784c88477300c58b82890476337c26484551a09300e11d8cdf08ae132211dc23b266e1b1c0688cc9099120a602192c1006108ee26486c7162e116c682845119d2190411d8a4314821f1c601841b03ba034c06588290ccd042e3fd810a9807154c68484c9162e116c6828c5d069233440d587c706be1b040ef81890992300c75c87691d75300e084825f1d0520ae1cb843e84771b1c2a98d090f6a148c2648a43148246a468282890f8e2c5c1af8451060a33a4320866704763aa420d81dd01a6032c414c43f22fa0ea41d681928477132408486411806199c2e78e7104760ed41d6882b10523f3421f885d11de4e128d4c4c908b6113c58b8ce901a24d8a680d3130ad933ce076823d27792e5e30491c48d8f1b1c5cb8d01051234142648a43148211542278cdf19d2033c064856301ea31748d48d090f8204648be820319e64e9c7e7834727894a0e1cd844099e7066c264845519be31742278ce901ea03240678a431482148c20d844119e60e6c9a18031068e06bc66851a98512341462e8ecd86a63af630b8fd29a03132436382891a0a3326227936319d11b1e58b8b97107234143e38caf1a1231741a986c70a823f3c2648b1708a233a432080db0836471421f866703fa03e41d683a901aa011c0c94caf90723414496c7c70992290c520845119d2158c32086670bca17ac06f93550efd1b1e62e80b106a61b1c2a08ed28d8f148c41c8d05050a32bc0738c5d06a602c410284c908a2115c3da8ce919be190449680710d8e1fdc3fc87fb116e483c464937f03aa15b421f83a71d9a1284679492d907234143e38c5d06a602c46018285195e0d7c18283151992086497a8ebd250e23ce8bb83be9073116c264c4c90512341462e8d011072034466f88f18c32401241cc4c9051234141418caf0c620d6c6018c5d1a0223c494787bb11e6337c96a86190cba23ec465856f03da20e49d648f3899234042a9928303ca06a49cb48f19a1213249a884c9051234141418caf18ba24b447988ef11e2485430b87b31a0207e48ae934f26f6148c668823d067a1cd43ba825927d93bbe0db833a9a032e5c6808cdf09920a2468284c9040e4f82680cd01172e13241038c5d1f920d1c66887c105120a0c3a88d05195e1eec31891a901924d2c777865ca697096c3bf8f8704a64cf62c085910d8546a62648c5d172e3f241448d05050632bc31887bb040e46a432e88fb11964cf42b751a984be3aba777c8fb11964fba680cd09172e081c5cb93a90992232447b8283195e317449693368fbf22a446344c98fbe40049a591a90fbe40049cd84c899f70e6c22244c99482290c8d484c91dde034c065917d050a34143dd87df014e2c5c1048c5d03c63f2467d93651c86080a67dc25b1bc63e1c13891c8899346a477780a718ba2c5c65793d726963bbc65787df099246a462e80cb24961d343a8825324d233423efceef014e2c5c8d484c918ba148c2a981db0aa24f5c66f8d01195e0a1468287df19a24eec3a88cfaa79f1efc3c14eef9dde46a49e99000a72f334462e8caf049e49a611f8f869ddf2c5c8d484c918ba148c2a98cdf016a4f5c65782851a0a18647774cfb847a0cf2264c4c9014e46a46848c5d162e33ec6828285195e49a49eb4cfb98ba342430b9004899334248d48c5d162e08243da93b30ade230c462921511de132468287c7050a0d7c6578c0301ce4f5c18a8cc90432) (ReplayFast.packedGroup 6 0x376c2d1803d29a60df443295371c95534e24694d2aa8b029c2105543a6521972a9bc87d2a6d54969828df3814e1092612c4f90402157c2b18d59184a159421684511c5a54945a04c258abe15846b68deb0ac638fc25b8e2925ca0e9c6f98d9b046a3092aa0ce370aca38c2a9fc4f50d8154f6a7e80a7040207ec2af8dcb1b8607846e384f92a7a2f0c24684851b7e37241d88d931b8a046c0848ad2aa7b370c6e594fd1b8e029c3d2853b084a534aa9dc4f9294554e633f812f05a20ab2a9bc5f72912379246bc6ff121a235a3f3c7e700f153eea2581fb0abe4c14a7d553588364872a99c05b0b720e4a410c66b25d62082a98d2990b0621b25ddc55f0ac610b427c8bbaaa5f21f4a574b358ac2157c2b18b3508c22cdaa96d2bf0e0d54ae031923aaa5321841bc55278f4a1e7c2af841d0efe1552a92c3a702351f563ea8866aa4704242168b36aa43006c23e492b84ba24aaa8fc5610abe158c1f083df00521644241551d8abe2f242958d78aa37157c2b19519814a18241f355178cfe0ab2a8ac4172a19544e0848aceaa231d7c2ac550f80420352a86c55f0ac60f841ef80190b0221b2a7fc9030d4d53de2b0855f29ed4ef62068380a5d74bac357535181da4ef25a4c5610ac653fc6b0935108a22d22a85c20726b215baa84c5610abe14a429c8d6c9b0315842af8d730a4a3602457c8af10c52cfe2288b3eaa0f1eac3cf8666aa0b01dc05e87e78fe21f9a9a8c20126a1540e3689152aa031eec22d924526b34ca432f48558e8e21549ac54ff840215842b1844f08b64d4459a54f98ac2157ca7c54fd8cfa4a62a7dc1df0aad53e6098847ca9ef0dc491454f58f6a1ddaa79cbc929e314a45e154ef8eb606dc19e54ed8a721a6c49794eba57e1c0aa74c7c30e611cce3df8732a9cf13242ef54e58dfa08cc2f054e3a1d24a32a26c5a1289953862e094b6a913023c1fd9488a9bf39b415e8e5ea9bb164412a54db885a2ccaa6cc7a70ccd535e238800d0729534e22f852329a553563a78518a9a7146427c83fb1a85534627c8d42a99f1a9c30a85dca99b1bdc2ee54cb8b12482aa64c60907c9531e20486590c415316137920aa987023c1fe80be81170da4093808b0f9153060c38202a97f15540d6855ca97b15542ae94bb835a1482a30c5f70cb25182a57c08f0bee52baa5cc5b500ae0e4aa43c5b5290d2416162919b0386241492c8820a96f0bb411654b58ea21dfaa59c5b7270952c62da85e0a95f0ff41e754ad85da0aaaa55c17109b552a6207837ca94f1aec3bf54a58146029419e54098dd250228d0c08f0bee0ff48d083cea7b30b449ec421d8052037210dc20b0436087495c54a3825219dc23954a187ea17dc312549f82420522a4ec011052d514e38f86c290eb1c7c36048458836514a40dc297108a206a42dc87510b5526e4358807029520163578805120952662c085910d79205e27c84728127024c40b549790d6201c0a75495803600a406c54938bf21882a48c02101b1523e00d802901ad52362fc8625069649828cdc4970cd6466aa45c61511f924ae2fc892aa91313e41e8548780ae46baa42c5b5290719642ef548180f24a2c2ef51af885a0e4a313c42d0c4e46d48d7547f8b6a177aa3ed1b5079d51ee33e928ca8f3048c0a754778b22095aa3ad22506fd51ce01c837f244a01e2a38c4b5251951be43a8818a8db08dc01c946b90d61fac03d482d905a0df23f6c84d0fd951a6284847a9e4312ac79054678b221afaa32c0570fc601eaa31c609014a095aa30c3ef0c41517e2fc881ca8bb17fc1e7545b85620aa2a2cc121057a5164498d2eb126151662d082bd28b1226644c8872a8b319b4a2654578042035aa2ac5ad2615514e28491f6a8a302442ff83d0a89f023c061544d8dee128c356544b8b5e2d82a24c3af0325511e33e86bca88b04ec34482aea88716b4a20c04910d950fe33f82a8a87b02340615273864a17e4939515783ba455aa1dc6f7047550e604c824ea86f16d402b8394a86b19dc0948470a867138c0c954318cfa4a8aa17c72b031a1ca2a16c061044d50ae1ab873d11a950a623c84e08d071a1c34142e78da20a3c18482e68eeb1cf43ba48019002053a746c5cf1d1a0ef2a13c17103255096294873b0f6a081c9d4835125e94dce10480e926e615c2a11c0d103c9508602a803900f6507e912837aa83b06dc3ad851ca66f1ed499b541b81de03c4018541983421cf419554178f6a14a42b754158a4e0f142249106a7d7082422893eaa8271b540b482eaa74b0d4c11f93a491b715040e8485590aa236aa08c54118552e865ea830b17414c4e989877699930d2c66451ef8132084c8f7540f840e068c2959347a68e15b29e2c20727893a7e0e381c91d3d5036a068ca30a562e0aa06c5290a822df2a05d27d0426148405081b104aa164c018532d8bb64cb2a04c17b09c14b5639d92d4a80f1b3c3815115834e077a888cee5124e433c2079114a1d304e409a82029def444477b83f721d1501630c86151951500e29e853f0a6e2f22a00c31b03212cee22b844916754ffe0d5820299f703f43208cfaa7fb06ac19e53fb9aba11445a24b9784a619145cb53f7a7ee2d442288d68a7ef116c2278b3aa7df193407f8444a7cf4f9c65251a982d246a29f3c45b15fd1b1e363837ca7071d1c9c153678a9a4d9a9edd3db16a2)))) (q (q (ReplayFast.packedGroup 6 0x37c63bf85589b9b04242168659167113ee08d84fa9b7b0b146de4dcb80520f9a6e4c13f03fe064a093c5610ac6049a6e3c13f03fe50ca6e1c563010e4fea6e0c1230916053a6dec1c70ed620826ddc18d1b71200e3f288029b4b07742ab4d9f827e4aa26c9c81f0fc507d62b0856303e9363e04c82529acf06246ca4d599ab214e46b34d8b891a0fcca684d8783160eea6bbc55f0ac6026c1f34d4f8abe158c20c921c91d323a41be4d3b8b6a4742612c7cb23bd2cde10492a0925708342cf945e918338e427c8e4a8deb1bd45e9446b825219dc40d40599b7237b402c8deb08d637a44608de70aca378a460cdeb2a36374c2358de91256376c2fc825d0b3e378ca6388eb0fe623042fd492b882217e412e808d0b3e0d8c01e892b1bde53e46f2848d123a4974430886b10ca0c8c44987f5235654e406186251baa14d4a51446baa36374ca8a846b1bb52cd630685dc88d7103c01e859f06fa17e412e808d081e00f42354a8b899249e2495c363094a24ac8dd891c925b1a8c6be46f58a56361a377d1bb06f917ee1d88d948acf10b4a99446b8abe1bba02cc0590ace37b46ef83fd0bee023c2358deb0b3e029c2af86f50ebe468431288eb0fe6530c06181bb0aae378c2118109085a17ec3f3c3a71bb91bd602c85671bda37ac2cf846b1bbe023c1fe855f0ab206ec06187f511da51846f146ef90d621943fa91ab018618940dd95108c4f16dc02a8235044117ee2cf8d991b36518447388eb237a1fcca578451298511ae6ef8035007a37b46f58ddb08d636522bbc5a306f9159e6f6825f1bb111ce36888d488d70e9c6ee86271bc50fee0c68dd6879b06246eb41f58b6e16d4093cdd125ca3772075c92d06f902f63e4846b103901660538deb0ac207ec2b194d3017a372c6e181e11b9e16840758dbf007a12949de886b0fd6049c02c8dc125ca0eac6dd8d9300aa08d403d40599b9e372c6df84a50b4200f49de8861237a0fec04780a703f607842718059079a10b46e2405988e612942d0803d277a219c48188610f960d9c6c585610abe13e427e8dc706e248a46de820f0cda07d437786f5103a17ec1e488d91156159c26084c500b20e4a2b3c5610ac614ac5dc44738ac2158c2db85b51b764b946e041f58cda1a9c3b38dcc824f373c6e58dbf094a37ac3cf87a90abe372439486f7024e35da075cdcf1bd61e7c3d480eb1b921ca437b849b1bea049e2958bc681d703ac6e384f91b8a029c100855f0ac60e8c1d88dc11b26046ca9140eb86d6023c1b385610abe48a46de929908fa083c2c5811d00460ec491d8d931b82371401a842d00ae1f348d694b8817b534c05382010abe158c6a780bd29f203ac09381f507460ec408d84731c7a38ac6ce842d02122ccc2928b3688e7534c6a780bd01d6049c0fa8473091e3914053820107460ec4717811b1b4a13ee2168109166911cea698d4f01d613e4093952503eb53e43cf87a90abe1ca40fa846d09f212146bb446d8aca38f221bcd9d074e38aa0fac55f1ca6391c247953c824f353ca6980bd01d653e409385610abe07d47298e4d090a551a0fac0a71bd61bdc723848f1849049ea7c80a71bd608042af8563031a062c1d1811b024e39346d28e451c5e13e4a9141278abe158c37c8e0f1c1a382424784f9020f10b46ac40eb9bd638ec08380eb0df21bdc705818d1c69041e3cf87a9285d03ae71d94f91c66123c05382010ac6550471a8e310316046c9fd40bd9a9e534c0538deb0f4a1e7c6cf94f90fce0d8c2d1803d081a02f40758e331c761234335838110c2041c40e877d084e38e43b38a8a820f15842b185b70b6a37c49728e2681d737ac2d194f91bca103401e848d291221e41c040bda9f202f471985f71c9502f62bd85771a9e534c6cf87e7081a00f46f585a3014e15842b1848d070221844498e131b1e38ecaa28d99017a528c23684730022003409380eb020e37c497283ba820f218440f840d007a08d4a598221020e51b4076939a81d7157c2b18d3a817b103401e85a3091a0e0443087cb0ac2158c05e94b91c4e4b946f88235284102f66c784e30c6613ec3a1840d007a168c246838110ce240c43587f510c2224c3e5857b0a521a9c37786f511aa2364461888f017a10dc0fa84bf2a6d02f60f680eb017a15c20fac88f03ea159c21955458316367aa9bc57b0aee535a05ec40d007a14ac05e4d3b884234ea05ec4510179384ea6985f71c26395a9cac45101d208249ca81129c27534c6a78d9f0fce123427c855f1c2613d46bb4e138bee37ac37c818d1c251f9e6f58e191c4a54dc37c818d1c0d07061c483ba820f070408387e7017954de71294f91c3a123c27c95258f3e1ea4a928df49b3f353ca698deb0f3e1ea43948d9f1c32389470f86f7093637d427c8e11a9f238726fac55f1aed367e3d494d30f3e1ca46a78deb0b4600f4aa293bd10c21f2c6f795370df21bdc7088df50312367c11a805528e6042471f4df59bd637d471a81891b3e52e42168e3e9beb15842b18df525ca38b2aa3c4f909d235b2aa2c4a50932394aa9bd5371c76394c24c94f90abe3934a9ec4f91aed54de3d2879f0abe12946bb85290f0235fa6f9c12f0559353e71b8df329f239246f587ab0f3e15842af8e5507fa390433386591a9e352c2308d44aa4b063439554d39bd654f4a928de91bbe53f43d283fb2a8a) (ReplayFast.packedGroup 6 0x4822aa4c40108123aaaaa3c09901b1551635286a319513bf6878911d07ee3bf2aa0c04101b154f65f48c170c3630e2a9bc81f0c4d539ea73837caa630084129446b86d211aa410c4971041538ea7e94e2a38f169c8e354898dc252226cbc5251b2d36f62488dbca907167ca41519b858a466a9dec7b1277924162d28904a98f167ca6352d58a524b529b9c45126e54e9e22993a691b7081c46d533186924cc2911c4e92445202e1a2880aa3e70af48f95527893e531272ac2071ca939061048e409b3314ac6cc552582324e2240bc491102d54262d192fe9b0354246c054a18b4e5282939c25b24e54efe07693bea72306949c8538f86a64e3a997c531265d4ac629892b0848b097412254b3846a52caa14c6e1285150661a59418a753081c9d4491d86c6247248dc3631235233610688ccaa4703d494255218f824c228bdc55f22f5544e2da85b7207553b62d188f8a9a7012420c933aa9a311446094245811a17e412254c58b520dfaa51c50907c952262cc8597230200c41cf84dea90b01d40af546187ae03e4220534f8dd24d3aa2fc5bb0b7a1eb2a19c67f059e1b0aa17c5c129894ef627594eca7371b4417452a98ade4d9421a52a1835a147294fc60107cd019e0338202886303a42288430a4773c4415c8fa2844316dc11052298d060ab272ac52b0ad935962748d649c9f19142cd4e498f464712720c0e708b64eb49224e378c2e1ecc32e4e2781d2114c31784349c2719fc35e4dfd814614441f24da3813209526d0c7bd0e51367606892329b3718bca804bcba2fa064225fc48b0946128425f8e2497732ee42278bca9b33068c6bb4d9789ca4b3c9f9856a9b23082422894169aef081c0e84d658f72501a611c3ef085a34f25e0ce3b2a3637f2460c66d052911b615e8dd4820f15842af95212a61003e09381fb0b9e003c08388c108da36cc02c813f1c122f040f085cf00b2393c0e287ab0f3e158c5db8e3f0cce113c5e24bc18f561e7c2b185cf2a2a38d47288667184638fa236c8c1020e53f409387ab0f3e158c2e7846d178236c472480592a2a38247198e4b0cce38f4611c42d0cb2356a5e0c1271182173c25b8bc1027e0164a838b491b5d2f062e78127096e15842b18db91c12355ca838d6f089e378a236c1271182173c2368485096e148c2b081fb18462f040f0813f00b215946d74c238a563592236d4fd08d9230608394fd1846049ca258d4f0f561e7c2b085630b9e199c4608e411c9238dc72a8d6d8cb210b425b8d6091831eac3cf85cf0cce35b4460846d0ac212dc24284f91ade19647184d6d88da35962b0855f096e12146b64c23820e512c6a794fd001e049c2af85630b9e38d47278e4709f2541c7288e3f0cb210b46b248178246205a5ddc2cf05551fa618a81948bf713a461144bfa9fa3872083c00f024e0e242e783b6801f003c6ed84bf024e1eac3cf85630b9e2eec02b8d771c1200dc083859f0cce378ca42865911c6356c3f4845100f1041e6bb8bbb0b5e0ec425f94fd1c86382409f8127040207ec083811b1b2210b42fd951503c236d47098e548bf717ec6d64d918ac62ccc0848da6820f157c2b18b611a9e395471c88c1020d35de6f685cf00b22eec25f8de30b3e049ca4288dd0f9652e42168da71a9e377a5ddc5af076253f4093855f0ac6173c6ce8bbb00b236445b08d4f2a0e368c6d08d991b36196421684f91ac92eee1d881271c12366c2e78da32a0e19646cd82010ac6356c21684511b322d0c6a7811a8bf7042457244bf801e12fc2fd83fb87f636e22fdc00f29fa049c0fd813f1c1217ec6ed8de51a9e512c6ef8de31bd2078c6cb8bba8bf707ec09f81df0402376c6ec8da70762070c6ca811b2a26378a25fc2370bf6376a007c4bf1c1a003c6bb85a31c1200fc091837f10d6201c6ec8da7057e389a6bbc5cf00b2369a25fcdd7031a36e401f85a31c120dfc43588071c1a003c6e88d77024600fc6d38dd9097e389e0e181509c172294485400f801e383267bcdb929f23792007c00f1bd9024e3dc940e801f003c0c68db9014e024c67b4d77859e35da6cbcde9038e376225fcdd505723762049c12703ea00fc2d18e0906fe21843e58057072a12fca5c886b0fd6201c44981231ba20d94959814b00ee0ac410280e91b1a35dc6ea820f0cee528c3e4881d12560f240d180929aef1e940fd867f05da0aac15480231c1533de0c78d94801f168c3d5879f0ac6173c0078dd7046e365408c84f50316199c6f18db927ee3824091830d2565118e6ad84511685003e09385a3001e118c6dc803f06fe218c46f94851bc528e604c826f049d118e1b983890b9e361a007c1271c1212346dc8463001e0ac40238dd71bd207746ec815f056604bc6ea44638072062c6ca400f891a168c1b281f50abe35dc71387cb08c62074007820f072a375423082d11471118e0fa85610abe118c2338677072a33dc02b82d10316365a713c55f10c20df46f483e91b4935de2f985f71aee377a709c1c52a25383ea2595269c17089c137833c9c1338247058ddb095637ba705ce0b1c1b53f46f24e0b9c1212546ed4e099c12160c2d792991bde125c6f24e099c120ec494f8de71bca128ca7e8dee9c13049c10085630b9e38245b095152a0e046c6ca8da71bbe37b46e68de29c1338246f484911bc93826a7e8de9095237ba6fac03723b9)) (q (ReplayFast.packedGroup 6 0x48c24a92b2a10f1dfca2587829daf3b5c78e9011090e40627bbcf771d0239a41198e6e9eef421c11b82311eed421e7b282351f7941f62d385a3204141e62e2920a9d2340141fa8ff09d1f00e493a4e679cce12ac24a90869ccf41f424b90789ccb016c10580912571398e7478e631cca124c7334e8f9d1e12ac24a8e969d1f3a4424b8e8eacf31254808421d80360872b3bcfe11ed208d473956758cd61abab39ce711fa208d47b352d79e3608d481192d71e2959c67ed8f09092e3f92ad6c2072b59529e3d1879d0efe529c35a92c8acdf0c7c396566d9f6a59ae73c82311edd59a632291f72c5d5996b328e78accf3e3c11a8f60accb400c11a8f6eacc745f40cb522591f200e49125661807e12ac93a56438d12590a9e4c5f904ba02349e480beacbf169c917503b80ae015481d565d8f764d62b2dc4f1241959662958d42acaf13ac5d553998f764e62b2ad0e908f9594e00e802b01b94e6622a86192731594611f9350ac9f3d442498f3aa6534ca432d564d8f764e62b25c3d3088159261c4845f2c5957ce81995f32529591e0fe811aac5b1b3c26055cf86da0dac1dc55958e76068c29a8504aae358b46b4554d8b865652668c34323d633449eb539d8f7255c29cdc19b2b9d4ce629e856ea24f1ee4274954d1ac90cae9cd81ef0655444610491269dcb1a6c2758539266d249e7729111124e104420690d0a24f02cc29f93388447016c11150858d961b349ce5041a082166a840d0810dee421283fd07f22561be4893564591de1dba086c10d0add555e3dc86cf09d2555a601c4f11805590e09d8480ac83056c0c8563f8ab2107ab1ec15b05b91d8646a87610dfd58ee3da92a896371b3c58d5639873601baa2bc01728ad58de2fc91c69a03150468055558356555419d56358d861df2b19c5c3074158c633f82aaac5f03d42205601ac0215b2b16c455089e34fab15c0f100dd579636786d11a31193e2bf864e8f1757943c5464f8b02193ab14c6d129d5589630083e2a9a3025c04a820295c75344b128ae2ac4f012406a562588922b82b11c60304a5588629f8c14ac3f0eec1e084f1074158760508202ac3713c49a555ffa2fa57fc0185319918e117c98c558b840e562aa75c4eb29d5584627481692c2158660eb80dcac2f0a6494a81f705fd585600b802101b95576aae8e54ac2714f42948cdaac2314ac0d18714ac1f0dc4a0e8ab8ab671504ad988daac1b0824ab7560b8c060942b04c6170c323382b03c3b1083d58163d1879d0efd580e29f91f0853f0a7c8b056018d9e54b2affc15703210a6e189829aabfb08242288570abf7162c2c8864eabf3314c1e28c58abef4f6417f55f598a611246284eef853e3bba0bbc2ff05fa05dc90555f38366094a491c547124557463d882072ba111ae107846aabe306841a1924eabdf084410a82fcaba30d442a0869d2ba215b2af6d42b0e7a0d2c48c87728b7716ec2f84e4f8c92393aaf5c7b10d361c0aaf4c01f005a0372af3c6a3028e02cc75055e586e20db426c55e393fe28042cd55e183b6037214dc29b25bd577e1629018a3030af47d1478ba302137a384c67d0d851c16384878b0e09574e3da95d2abbb06b40f055db8d361dcaaecc101040553ae3dc86a30a6e53aaaebc54d0a3d575635281470961574e29e8568aba3231c462890d11de1c0c3c7927aab5b56b42b555cf88be1482ad3c4df2b4e1362ae6c09d04a5572e9468520ab9335543518ce091134e4444493be92471dcc49181ceab8f1a9411d55c5a8562022680cd010ee953aea758568ab87118489155c18aa61e0aadfc55126dd56f63dc8570ab7700a40118100ab730a648d3558b86a2562aa68c45729a153d668094f4ab6f05a426253138a824ea41a8931290ab0d6442a52d1a5a215baadac45b089e2bd2ad9d2110ad956c63dc8c36ab573c54ad59022ab5f401c78682bd1f3d56b69088d76ab570af47d355a98f6a14e42b655a782ea1202ad2c2992529568e05c853f2b411f960fb830280f301e43e6c7e50f995686103933f868e4cfaacfc51f0a3206c49464d699ad211246a9559da54649aaacdc7bb0ae156663dd8568aabf2134175547f80ae557ca3f5597865e080aacac3970c9d422e3b687692115564e0db81af090105ee0bd8300821b460c08647878f0e504aac8c28f20b5563e0ad8c5c99bf068c66f938083ab112460b41d383a607a40ea54a78f461e74a53558d828e4b4aac5c541275248440ea480b8f6a202aac4cce708a22c52ac3cae9089e2b8aac2c06904593c2e7f78f0b057a3e6aac1c41f01b15526aa48fe308063ae2ac0cd450c2e3522abfc54d0ef955f66a984e91a9555ee09092b8aaf306dc19f40c5818a3fe47f183f3203955de036920aa44b489403f42f380d20bcaabac6170c32306aab9c40f1d45537ea6f8e8496732ce42248b2caae31a74a758570925b1a74496556f8da24ef2a87c0172a1d0ade80382b71f3d55b677f82bd1ec555ae1fa88f885e70bcc116556987ea39daab3c0371ce5559662f861518a1558e3688702aac304bc155555fa51601e2aaec74725d1556e62a8c990d3a325aaacc02901a9555ea9685709feb1b4438340c581823f7c1fc8fd681830fd42058ff48007031400180c0aaab0b340ef554f8072553aaa9d2f7231d55462288c8aaa9f01e491288f8aa9b4afc2b8554b8836) (q (ReplayFast.packedGroup 6 0x227c46257398a4e0f14283c56f27e6141ab9bc3d30a9a190467456118f725842b9ac7512495444622b911088db36e42368deead87093c12880292d855cce2bf858b0d8954c611482270b1254c2b98c34f195d4ca622d932924895cbe1a282c6ae231f14b88572d8f7215bab0ec24f013a5872b95c6312e531eec682845b26b13c8e3dd8d0508b64eda733ce671e455b0e2c48591055a05daae4d6c32b8e572211cc5db04713b761b583f0880f101c2028edcadb304a4b6c511b8b0a165c4dd8a8915022a1c5468a850bb61a6c35e911aae4f5c1c16b43ff88020ffab92c25f1d4d5c8e201840f2009501630c861b1af9430ea028ca50c363622850c5890b0217c2195c32b2185427e84f90a3085a4282b90c58d0b0a17c2b8fc58f0b0e17c28a5c21322955c769a7920702f55c6e9f181dead375a6c7f14ef98076070c06143ff86e624a420183ff1df15c662fc8624ada32eac2a08d48a87b4f1ca1e52b984164ae2a7ac3b31bd543f64729482a1ef1154b6848478f6a53d2195d0fd092643da0d8c1b102790b1e184828f0e7a1a741958847058d0cae425885306555c5e2a08207266d290e29792ce917314c452148a79172229a9a3c207268d5c56278926aadfb06d4b7e56e780825b9ab89c6dd2c355c4618b835eae1706dc3ab847f2e155c3e43683f0ae1b06dcb85c75b06755c26190835ea4bf1b74277925eae0316bc8a7482bae020f4c41557078b0e166435e57058b561af2b81c67d24d55c063d38c02adff0e5c60187a7087d5bf60d880309c9307dc0fe8e490a415bee26d84d903fa1e9c22256f9887e11043d381fd09c14d263a78520948310fc22087a314811d5e0db93488ea71d4c3ab859aadef19048e256f581ea1112b79c5bd0dc2166ab78c26f240d2246448887aaddf026c8e656ed81360362b75c1dd18b95ba6132828aadcf026c01856e5813200c2b71c89311595b864588872adbf025404d91c4adbb04c4018504186d60e0c82056db807251aea35837cadb319dc14a56d78bee0f42a36c05528d94e1640f9384adab18bc29d844f2a155b4eacd87df098d5b463dd856e8c3f1da42d2861ead9f582ca3191c4a9931b7c3d645e9814a53222f1c5e90bc6166a8acd159045d5b3637284dead973c2415e8f98a6ff1a0c15451f983424dfc8fc56c9ad922aac56086a314955b26ae38aa90d3a28d2ae3c69b2b8d5b1e34286810f595b1637087ad0d0a1382b61cd4919ae1a746a34cd18b8208b23f0c28f19a10cb63f0832cad831ec439e91f90fc21dca33cc67b0cf21eb2b5fc20506a602c40e856bd8e7614bc3b756bb8bde199ab5cc33b027a1d6c3aa847aa5eb1ed429c86a50e7a4bd42b4532581da4c9236dc63b0432244a36cc6db0db2166ab5bc7c5063a0d7ab5ac62f08a61972b59c319251153a62f794e885d30a44174514181fe19348a08442ad63179cb5855a78e9e1d2c3d084ef1b421adcad3839d01bd34163dd8d04ad6317b406f56af872e4fba6cec7b708b6341446388c9121a23dc37f87950cbd3416104845b0ae1245e07a952306da19048e285630f7e0e5c1cc8667075a17bc08d8d9d018e033448b96af0b221654375917f1a095abe8b491f7040645ec340816f0dd5245e3df89170f5a1d3c8fb407f8dba137a03ec07f000201f2b56c5c70f595a9e2c085912d4d5aae93281e0ad5305640aa92e3040606a49d056a78e9a58d28a5c2110501450693e8280a237446c8a584f922815a960b78190ad470dbc1b5841ead4319f423d565d8cfe0abaadfc25b1fa155de3d187990ccd054e2f285eb01bd05362e78666801f003c6f5400582a600140a6552786361b0a234c369079e22043ec801508d22062a85c7bb2a1552360f884329d930db47644b658a762d928cdc5a52335241601d8904a44714949114eef8eb63bbaa14c0392a4d0a6e371829a853f1d5414f53c98e9e56fa0bdc6e902f5481e2e59576a10705d4a144e8d8cb23a3205ec3690179206e107881aa0f7096ca465077acba566a76ad01504663dca765c59f27913b262e1859a87e3481c76a83f09d8f3b2c764840108123b1a764cec9081e41da765d08320f6100c765569f8f7215b28ddd1bb06f15a767738fd2a677010499d4e5d9cba401299dc41b26755a6e755825d1f015a6663c844f190143465578ab508c22a9a773d69b2d310fc677383f108064342773cedd07d63b9ab4dc25f04b63a92b4cd6891d515a5e0c18202ad2b0e5c9a756938936126486e507980c241e2612cc2510c15a0eb418be8ad233a8c12c8f609ebf450424a8f5eacf35a44b3c8f18ad23124c2558f0e982700fc78641d583aa11546095687ad0e405a822d0451f7d5a3e0e18f14aa871eecaa195989fef3fdc73f45c58b8a08a2995c7bb26561972492c32512495a3637e8c28a08b3df412e8ea69cbb3abc12e8f869cb739741198e5a9d0f411474c82331d0d411611b823120895a2e7df8e8304623de2b44c25d04be3dfab42d6851cb15a1e7c5825d1d6507560ea8c1cad0b09747355683889e2f8276ac8bd0812100476a4c13889e304a793cf271d055176048945cad03122c24e913eacff128c24d84891ea12d962928b64a573016c95c567d9d6e08d47514ff7a03608d47ba4f6d992a113c6434f6b9fee08d47b64f279ef208d48104f2580aa015c7b54f239e463c9c2498f24acf7) (ReplayFast.packedGroup 6 0x22ec4dfc42313d1156e142911b016206ec016801f01aa0814291844706de0dc42ad8a99157e03a44df81110ff2483cb5f9745034629d43ab8ab4937f0dac1b7844d08462a1a2add11b0162081429184470ab626fc54e8a7d01d2114c0d08347263926fe05882050f66185c6648ed314d5156e1b8836f0eae06ec1b5836f0846156a18eceb12236148c142928f037600b400f80d5088e0c744f689fd1352366c2ed832114010c76102844706de0dc405889bf15324facbe687f90ff6483c46495a10ade29d4be88757063a2ad451f834d1b3126fe05884472aaa550c4df55558162009c2c68321062a5c84116967d166d550e9f5918324893b761b78edca237446c1428964a237446cb84896692a7254ca04895ea237148c88d893f088e256c227862f128a176ca85511b888e256c2918597005e00b400f836f06e2446c4a983592a86259c3dc86d1050a2594317844f2faa230c46a87352fa652ec4aa896103561cec19d896b0556154c94780d92aa95f563dc856909d25ed44af57d386de0dc439a874729762582aa1c2850a46446cb5b89510b2e00bc155844712b60dbc4b2862f0f76113caa1855327c24f244ab8955111a2582aa1c96b12ca251ca96c617069e3f4a88dd11b2e22259a88dc36d06e250244af844712b613a488d895106224a3c142896b12ca18bc22795430c2e251a88dc36d06e250244af86cf09d21ee44a2844712b60c341428965089e176ca9685689d633ac4142970912ce259488d85db1289446e4b2844712b625744b387b70c5e113c275911b26b34d642b4511b8a76149449f92c512c13ac688d8eb0afa31ee43dd8abaaf4b0dbc54e8ab9282a2a328b1cf271fee1db4b39511ba2364a3c2cb802f004e16142c6835f0f361e643e286bd22c609bc11693fd25be58f415651638f364a24be9815b0b2e161435e802f2d920aac8b1915b13ba28b452583491fa9560e0d582aea2370a141ae911b0642009c2c697212fa200b42c9958303c607e40d5825505025e94b02558386d60db40c681890779446e142836f06d6007c016911b2b06079288dd2c506d60dbc1b897d303ae109c49383212e42446abe9c02d06d6007c1b7958303cd5f4618a822c9d6300b400f80d51d615f3e55d9127155d5f36228845b15315f2e4c1940913295f262958ab8af8f0d3475457c586de0dc4a6a579f8c5e5932758c36b06de0dc42138927131a27a40588eb51d623aac246979e9da703a4229862f1da55f0e2a0852913315f062a0853913255efe016801f01b15ef606c83f0af7723243fd93eaad771f0cb5d57b984be4faabdbc1470d4a248a232c7c902ca119426257b586da0dc4bd9c17109e2136abd8c5db1b355ebe1b5836d2b9e0eec27a9720af5b153c96257ab8c2a1972223c64d06da0dbc07f8446af530dac1b8913921ce124c8a357a79f9e2096412901caf4b165c2c2970926121b0a962c1ad25895e8e2a1852d15715e86bca8992af3f0dac1b7842106d60dbc4938a80af3b190421f5795af2a07e40d68aa506d60db41b78441151e505420f8a80af2f0db41b780e701d25e5abcad7952f3628d25acc0ff16b15e6e0ad81e2af332954a048aa0af2f2a3c5ac8a14af2b5e545559797069e27babcbd79515564b1455285291f9d5e5615885970b0a5c243618784af275e4c78c82bb1e055e4e15c82c51f555e4618a92c6af1f068429f834701724d1abc6d19503c15e2e18a817aaf1314ec9a350d7a1ae44ac2558f48af0f081c29592d09787149c29f853717855e1605183e6af0714f429b8c2aad975b2c7f24c1b8a72306aaecd4d12bb15e0633e86c4ab2f13ac5fd42f785ee565abbfc7bd0e615df62848558aaa3554457e4ff99fae3f8c1f58ff89faf10041f78fd6a8cf1604a33577b88a23072bbcc13b0f9d5dde92081b323295dd633e8480a0fb1e9c3ce87308d6f41f47f1859f1fc11ace35986b70b355dce22b8b14aee3405437c9018aedf5aa40ca40f781ee028c101576d89d61394617576b8f8252d2bb4cf3d09363ceabb3c253049e5d96303833aaec7100c01e837cadcb084c031836d00825b92bb0cf152ebf0ae47d3575d9c260b52badc03f06f95d6607a80ef07c511e61b6839d02ea137423c859aa9cf168c2db94e6a93b3ef437b8fc0848f0c94a4e8246aeaf1904b19575582e21b7427984dcaea7081c295856eaea3186422a853f26555d3e2a98428ab7b0824ade574d82de561297dd2fb00092a2e54594eca99f16dca7248d180ae16d41b480350b3e083404685f911a220648d687d708ca50da411d4b91046189a59ac2650489143e302850f07c92256052860904a521ceb638480802712dc2da83650dee12243358895002600341ca88730f9646b448188dd11a22cd435348958cd616d42d284b70dee11c444a889311be23fca67574b8cfa5d262848480ad671b7cb59574789ce1c1a3bbc3510d3a1dda8cec25b0c4a4674930574583420d2c0e84cdf8a6a337ab84c7c52e1157063e095c0ad9f093c07c96ceae8716042c886c4ae83078ca2581de91831074985421f9082082c3368121103a1f2410f88c0ae7f00fca4b53c18ac24f02b9ec683055d522e8ad823a91771ecca45488d878a1d1c0d293910a0e22ec0f6888d08655b7613a920aa997010cb6e411584de532c082410f821e07b408a573b83ee0cea44fc56d0966))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c53c8a21af1e578a4b3c9672ff2175c5448457155214dc55882090ad623243fd80b52756288422393eb153547f61b783710a4252fc28c45d795520dac1b785d7157647f455b8525015e2884bd689672fea3902bd6c0af14425eb4bfb88c911ee230c90a91fd156e175c55d95552fa22ac495c8a9b0cba4d44bfc861704b60974560940f0526267abfdc5532d455fe62cb85850b261634af157ad8bae2aec22d97acafef2aa48fe8ab70a4a175cbe88abb156234142b497ad92ce113cad9d2b9153547f68fe97ad133d47f69908ac106e20dbc3ab8a790bae5f44558836b23f9175e558836b06de0dc42eb8757264229e456087b52d46153c4cf91fd840e0d2c0d097f52b65175eb518ab70b2e16142eb855323fa5fcea9086c2a3fb267c0d18207155214944d48a9b15625fcca90823b028e5fdc404920f116e231495e856b0f1222e48fe8f31885a3cc2bfbc36b06de0734bfac0a708455fce017801f2cc354840af45d7956e165c2c286bd158215642eb9660af3f056c79f576386d60dc486a84ab224559861b88aa90a4a26a454d896708a2364446388a12f3e5d8c89189a91536259c2288aa90d2a1a941b583711e8e598486a576395522ac409f976309615e7e4d48a9b08a20dac1b7979f2fe30774211579f93522a6c554836b06da0dbcbcf8497092a431abcfcaa906d63cd67a684931e693cc61b5836d1e82124c7984f3f86da0dbc1b88f431e8e10b479f513d8b2e161435e8a8915762aa41b583711582150c30a913d21da124c8a65509889e5e7a97bc5a32a1216d497b57cf8b2e00bc2c995f32f9e4a3abf7c6312a1539563dc8e5481271ee472a88c5241e081c29581a301260afc0e653f386da0dc436793f29e47082479157ed862a4b84944519f86da0dc436786d1233d4c3e104930eafd71f1c1af548d911e217422583c5291a4da24dfc3e9137d4b6e1a592da94a70db41b88a5328122a424a9c36d06e2254abf4c75714f95f9e3dc8ab106da0dc43818d6527e71b449f957e586da0dc45069409142d270e1b68371138650244da57cb86da0dc436786d12f955f8e3cc835eafc32ab4a048a58ac8b591446257df89164382242c4851e6d0a5e33b8296afbb077cbedc1f703295b8e93b84b7025219dcb718470afb318a421f48af915e0deabebc0e12f2d5f261b5836d2f915d8e0ad95c695632ac42748ab12ec613ac55057d3888e2852be7c31505552ac6bb18ab109ca5c245544ab1ae122ac2bb1c4e32ec549561e29254af9b0c5405792e1258d5eee537875715595d8e1b68371295549860fd87aca33f28a4a048a3685fb1b7c17e4843815e285214bc129064a0a5c421926090f310b4bb18879295d43368cf945c9def06ac19b4ee3af763412148c01f07d20a4276ccef71dc643341fe8ed89dc70fd477157c98bde0edabe1c7b52b653b8e2078ee2ae770a6417e82fb0f425ceabd8c2351ee555ae2d3956aab0718c43178a11088e29faaaac6310c5e2a6c2238a20aa87474c1bf4f598f421e6439642238b72088a78ec36b06e23c748758f59092a44eaa89c7a10efd4fce532940915654eb61ac835b14194d26016859304a64f52997c52711113a4e74991e721a94c862a697c4a5730db41b7962ea2370dbc1b893489d6308240884e8d841228fe9d6856e93c3082422d932a939f150410387b509ca4cbc9f9856c937f0dac1b795e907e126a61b6836f2f3922eebe197c9134102be14180ae8baf0dac1b7831d81a2108a149c36b06de03442a98426815f111c2cb802f1d62446c18e88bb05be278415582851d1a02bc5198a3f08a60a4c47d8a3f146618bc0168593003e277471b85d714950a4e2919542815f02bc2cb82df005e0aac4d4801f088e00b42c982930baf4f842a9825501b226fa149d11b139e148cb9889d6815f0b7c2c28597005e0aac05781dd2f7e154c362979322b60c84b648fd4852300b406c40af804e0b7c2c6822d0b2e00bc155911b0a46111c1b0836b06da0dbc99083f113d229fc54380e908a618bc10487bb2552540475795131f3e3fc47b790050bae02bc0478293052217dc95c532186d60dbc2114e8d850a446c291844706d60db44c7899d01d2114c317896f04124914a80932b1192176c3fd899f09ea3a324f0c28505be548488d852326425adc2cb802f0636056c4f082d52b06077a990c447131e55544d04a618f6e2982769c7fb119215ba530c0e908a618bc2ed932091773ac418e88bb2236148c22397b11da6294cb5b828514c2297431789b50bb65402bd8d52111753b4e18e8eb12236148c2238ed3131e26841429555933a114c31789771c6e23ecaa1c8cb24893b4e18896b70b2e161435e963c93c3165c2c281dd0d7a0b724dfc36b06de108c1f88e5d242e2a1a45dc8bb13c226fa664c2f5045927864f083150b2e16145328a29069e5c2435f8a6113fb1a747ea49e1862a27824dfd11b0a46111c142835f0f8a27f44df89ed14025ec44d449fd86da0dc454c8abf147e2aec4e78a5d0412114434e830d28125f3a4dfc9bf0c2e3af41a78a3308b618bc104932a937f2a7456097b113ad22ee45d855b130522ee016836b003e0dbc2a9928f01b20fc418a8a508ab70c54947431d9d620c7488d855b037600b400f80d506d60dbc45d80b3137d22ee22389ed01d22814102836b06de0a144fe84530c5e) (ReplayFast.packedGroup 6 0x12cc25881d3040a04a45588745031640623a2c03d011a08341b0836d1d0a3fbc02b87cd00ed1d06b7c8a9c821b03b43a0873d021a2a323a0c0ed0e8215163a285490a8a2aaa3a2ca8d0a8e2a023a0c0ed03da04345468a810f620d2c34d87731232214c0578a11274a27a2086c1bb137d03b608680ed22360dc48bd93210baf00b400f808701ba4daa086c0ed06e245ec99081ed021a26344c985d7127d1b363e6807a8baf115cbe5952112fe53ac186896e821b03b499097c50a4607b4558810d0bae1ee410392bd118a483caf895211461197622b844912b5175e0f687b9021a00b40769321003e0dc48bd80d72236066c0f68597005e1614a9086c302be175c4a883432b19175ea908ab12bce5e3c4ee45d5941228a410c89b0821b03b4be28523223607e40fb819b264207b4540895d2f2e1ee4103911108ae02cc086834323e201c451a813f280113861b5836f06e2433c87083c508c22a42225c1ed06da0dc432e40ed83da03b422589f50f722ac41b5836f09c22a144d48a930baa25842118293083e029c4cc852303420d1c9a345d5956257f44619215015e594450c44e195620a244b08507015e2862225c0ed051207b4076844b015e1384911802d034a1d1c00f80d90baa1ee44f4894708ae0824b9c89a913d91756970802d0646164c12b836d06e2175c5088a83137608fca0485d514a1175e970802d0646164c12b85d72f6a285a2ebcab1047e141c4a289530bab0864b4890268a0f115c10495bd016a4f92270c02d0646164c12b801f150228544f7823f0512257406c80b51d49119e29285271501112e07681ed15620dac1b7844b2ff6264c72a852b118a483c21180a72b4227ba225c36b06de112c2a9841e889707b4911844b2f6a2652225c0af0a4a081c55881ed1caa231490795f1244626a422595211411112e0f687b906ae2ac42258a530c765574a90919e88972ac43dc83570da2557431d9521146503b60f6836d06de0dc4be8844b01da2a9c55a9223155e119c0578a1d0c765be454c446786da0dc49118aaf2812297436887470a4a0d5c558955d11aa2674461892f04120a4c4b240ed88960fa4be8875f06ae07b4558836108ce2a9449e8a0101da2a4c22392b914322584318820908b63414791972b118659342e885d511aa1d043a291d081db138490a862f015e2864076934d13e9138655888c3257a34144cc829312c111ce23095b688cf5f4423384732572138431785d689c35f440f6836d06e21384283865d8d9e1b44bcc450786ae2ac4aae89930aa65e52270d7d108ce11cc270844f0e8e0d5c0f68ab1244614942b488c311aa1b4428385db1385141e558935889c34ae41ab81ed15622a3c9118a530da25574149898e88e71d1c1ab81ed06da0dbc1b8895d244614944af89530da211cc46a88c32faa113cb7c895a88e718bc318895b088e252a233c1a50e8e0d5c0f68ab10412116c68288c308ce1b3c6cb847288cf2ac468288c303da0db41b884671542502452a86d108e7235431786312fa62a3a233cab11a0a230c45b845b04120fa43af85250a0e141423384731276138436888d50c5e18c45488447142d13865588d05119223dc461845b06c222f446a865d2a021b342fb85d523a23c8c05797e488e72ac468288cf118608241b6837108e622f446a86c909c2058440980e701d2223245ec62f0c62223652984472fc911ce5588d0511861b4446a862f0c6202bc1b6836f06e25be4509444bafa20d5c0f6836d06e2267c2258a81150e560c5428957244614943a3924508e62a0a225c1ed06da0dbc1b8844b12ce22345538ab524465be4557488d8896259c22397d1111a1d1c22397d106ae07b4558836d06de149c22a8569119622f4bec88d8917b1b3c36897e5279a254a446c35703da2ac41b5836d06de0dc45528a191402258429b84550ad2039cb9586310412390446188c92656485446a87fb07fa103c1348741022642f446890ca88975f44558836b015e29e4317844b111a2a9450c89610a6e08249b98e412656029c45e4a79956a2874224932e933f4ae44b3899f015e29e4317863b143929e6be88ab1111a2a9455a85370892566446488f727be27d2500c36d06e21b3c36897e0933f5f441ab81ed15620db41b88a81150e560c54292230a4a113c3a38a832b3211cea0488c308e62942446c527089222324b3d7d106ae07b45588a8f15322a4c53f922308aa14943a38a530ad21b4446588d90baf18c40578a1283db07b44b38a7883db5fdc2eb836f06e21d5c0f68555227907b61b8836f0eae2adc55885d715125fdc55d8455155214dcacc88c3110e55544cf8a2115360f149b681ed27322802510c4472691259e55885d715125fdc55d8455155214dcacc88c3116e267c4b3836f14422b049e48ab7272256ca510cab10bae2a24bfb8abb08aa2aa429b9599119223dcaaa97d12f55267e4b385d715120db41b78a210aae2adc4cf9523282a2a6a4cfc99f14422adc0d197ad24aa2aa42eb8a890a6e2aecbe8845523e2051cbfcd521047528864cf85d715122ac42cb85850b2616341b783710eae29e4bfb97d114415fde1448966af5b267c2eb8a890b2e16142c9858d0172578a92ac99f040e259c55485d7151214dc55885970b0a164c2c6836d06de0dc4560855d0f6a56a489e88c32a4622dc54d9255156e)) (q (ReplayFast.packedGroup 6 0xcb41bb87570aae4f5432e802d0b260a1c1294377889229aa196d7c5043e0cb40f589a9023e1124549837707d65ed42704377af8a07ac10f89a908922a4c196811f06de0dc4886846106eb5ed4548432d8a6e047a194c36b06de0dc4867910d0926445a148c7b90ad1087e10f836f1fe1095e1b5836f06e243242499102845f0dbc885421f823e14dc1f480ed03da2ac41b78371045e1d5c3dc856911921fec10f825722f6446c535832907ee175c148432986e20dbc3ab80ed22f6261c103911b03361d3c0f687b9156215a44628883241e0dc41b78757130e0fa4013836b003e2794a0595e901723b0c20a825b03a1087e0f680ed06e20dbc11787570f722ac408f83e90b2e16141b586bd23fa29f439a869b043e4372148d3eb12a908be0f589a9045d095e4d481ea845f0fa4076822f14d62a4c12b81ed0f72047c55885970b0a0dac14886bd153a1a6c39d821f21dd0a460768a6b03d6165c2c287510f7e5484b1a42578aae07a42aa422f878a07ac117828912c108be55883c503da1ee42b488c90ff627d405a93ea83d73b74148811906da0dac0f541cf87d215142a181cf134107aeb9083ba823f07b40f58aa70f6e047c55580ed14da26fc42181bb2f422ac429184550ad2230c443837106de1d5c55293bf14422a3a0f5c11f155603b4536837106de1d5c55283e905122574bdf81e9132602cc4d48a8f078a113477041e9815e4d2208fc37106de03b45368757154a112c1f481ed005a0dac00f87b104ae047c14497bc823f2a9c299873b06da0dbc0578a1506b618c446c948d24062a3c22c962f12b904361a989ee81db07ac08681e907d207b408f87b10b2e161407686bd045e5b24bd0855523fa0b1e3cc9308845f0dac117825721e108be39e8ab1043e08bc12bc61b13dd08be1b7911c843f14f41f583f52c8a574a0f5c1e9023e165c2c280ed0d7a0c8c0f6802f004e00b42c9836106d616341b6836f06e21a6c2a181eb055e02bc12b822f058e07b408f81e903d602bc191802f0b2e0abc34d83e90b0a03b435e855d043e0dac1b7832903ba0b6a10fc1e901da07ac08f81ed0d36165c2c286bd043d0ca677e8ee921a60ff476f42c7a22e44fc87790ff20d2415c821867702520dd41bb85b90bfe399210fc36b06de0fc4013858d045e00bc1b5837122ae3cbc78d83450ba907ae0f581e907d203b401791fd0f320ca20f5c1e9023e150c0f6869b0b2e161407686bd06d60dbc0f5911721de0fd48a641eb83d20fa4076855483d307ac08681ed023e264c34d97c10f621cf410f897706923b943b981e90659087e08680af12f608fc4bb41eb83d60434bd092c503da047c2cb858501da1af4191802f005a164c34d8539058e02bc157825720d2415c19290b683d70dbc1b880ed03d61554a5d8799005e087c194c16f26120c54437421f86de0dc407681eb0aaa52ec3cc81ed023e2944b979309146107ae291854f2f6a047c0f682c703d61a6c2cb858501da1af41b58371043e27c452b83492e5e28dc0ad8f2e83d707b408f87b10e7a0d5c55881ea858f07b408f87b10e7a0d5c558836d06e2502416381eb88962a9455081a5064e2a3c0f588d90c76210a0f5c8cb115621742b6856926d207ac21684c6864f2ac422392b9135228544ae8aa71a0a18c497442c7823e07b434d836d06e2502416f87b10e7a087c55681a513e20d243b98919015e214c9cf97e4843f047c0f69223043e0d244fa421fa4461b3c34d87b10e7a3b943b9820912322584057942b2572286431d8a92839f148c96297a2823f03b40f68aab023e073c55c411f83da1ee4076810d1342047c9f9835715624b1416385230a9e2a7454684490ad2230c46a863b043d0b1e076810d13420dbc1b894bb0f460db421f4241ad462a320e7d2232f6a2aca08fc36f06e21cd43a394bb157104362cb858501da1af419181ed156200bc013802d0b260dac2c6837103420434555853b0f72081c2b688c3118a483c08f80af04ae289412082af14ca08bc16381cf027e3c6c10c89d6858f0dac1b88329064e412482684932095090608680ed015e28940f6820715621ee4555853b0ada230c08f873506de0dc43a38ab90a4207e4462920f2be2292c90a831104820ca41af915f26a22a72120c10d01da07b4555853b040e2ac43dc856d118a483caf88a4b06220dc4461811f0e6a0dbc3a38ab90a4207dc0d081d1039e04fc965896b0162281208fc7b927e60d5c46a811f043f02bc512411f8c7618c454e89a9157d04360dd97c1069607b41918597005e12cc08682ad146a0b1cbe68a54821b0ac4103811f09662a3c22581ed0f620434421834b0e7a06841ab836b06de18ec48488112fea074208fc4b308960d2c0f687b10e7a06841ab8361088e4ae44d48a1512ba2a9c10280e70c621c1448495ed102220fc42c869903a24b6c924826b2832023401d811f0482087c400470595621c52259c5970b0a03b435e873d03da1ec41a5869b0ee624644299419123e24342598745015e1c141b583711cce0a3497092c71e361754170830d13691c160578ab11e3a0dac1b88305031e1c0c38294071cc64b8436885cf25ae270a3a2c31b06961a6c3d8873d0ee624644299419051a0b62259c5970b0a03b435e81a10e7a07b43d8834b0d365b043b9891910a65064490880f123e2284558813f1246) (q (ReplayFast.packedGroup 6 0x2bc1ba88d90e76271a1bac63b13590cb61b8836f0eae296405781ed0f720ca40f58ab1004e14e4148873b119608bc9d68a0d0c76236436797b514ad0cae55881ed004e07ac19485390522230c90a88c7121a095c11780ed0b2e00bc1b78371056202bc19582ab065a2834527875714b250944c18cf31ded0cb636883092bd50cae057831506be1e6cbf6432984ae07b4558802703d60dc41b780ed14fa1d5c55c85250522231c48697e70b2e161435e836d06522994a0495c315650ca618589d684af07b43dc822f03d6009c0768ab106d60db41b783710d361a8c34f86912d9229f49f987571572149414888c7119622a412b83c9065229941ac832b092613fc85f842f11b10cae1b8836f01da29f43ab822f03d6009c2cb85850d7a4484bb1979f0ab10ca61b8836f14fa1d5c55c8ab106c20db4a0482991566118487984c520c20e2c0b2881a864f047c076836f06e229a43ab8a84863b1184120c4c503de4c6a117c1eb004e165c2c286bd01da0dac1b78371045e090486e9123091a12548988f35064e29ac3ab831c864f08bc1b5836d06de0dc4220843f03f21e8c290831dafe21562120c1eb004e03b40f68ab106da0dbc1b8869b0d3e095c53e8a9d0eae111c95c89a9087e2ae4512896b157e18a42928f231c8208248d0932a845f07ac01385970b0a1af408f80ed03da0dbc1b88a69151a1d5c34d85390aaa44c20f5c0ed03da0dbc1b8844b14da2aac3ab87b1154a1cec08681eb064e2a3a0f5c36f004e0dac0f590c903d6009c55881ed15560dc41b780ed14da1d5c55285290522230c39d87b10896043446a86370c6624e408f83610482009c2cb85850d7a08ba0f5cab103da009c555837106de03b45368757154a14a414887b111861cec225810d11aa18dc31985970b0a1af41b6842f03d643d40f6811f12720d84120c6990d1e087e40e952883d70dac1b690be839f1a643479552821b0d6c4214027823e03b40f68ab106d60dbc1b880271502112c5368aab0eae1ec4552873b03d62a3c0e789930ab21084053810d281d07ae223832706b628520e7c36f06d6114418e895c804f087c1948495048207ac01381cf0b2e161435e80ed03da2ac41b5836d06de0dc42ac8757130e0cb4535842d06563d040c597b5077629bc2e786cf22a50ca612081eb004e073c2cb85850d7a03b41b6836f06e243ec21685590eae29ac4d4962f0651090601381ed0d360dc41b780ed14fa1d5c2ac81eb804e087c0e785970b0a1af408f81ed005a0dac1b6836f06e207ac216837504821a6c24984ab151a2a747a884212c5e3172120c0270b2e161435e837506e2090489f437581da0dbc1b888bb2f825fa2120c21f039e165c2c286bd03d610b4076836f06e212341208a6b0eae0dd2120c36b06e24adc55897a9031626a4bd741eb86da0dc40f584a5092643e20f5c36d06e243ec24690fe804f047c013824103d64b140e785970b0a1af41b6836f06e214e487f913f085a0dd44d4962f2df2434422d96a312ad0dd61ba8461152507ae01380ed03da1a6c1bb8a7c804f087c07681ed03d61554013869b2d92124c2558a7d0356056c79f81df153a0344299402783d6155410f81cf0b2e161435e811f07ee113401f813f06e22ac489d836b06de009c74b818508460db41b890fb085a39342c981db2286080c9218861237a4bb4a2e9054804f0db41b890fb085a009c1b59143248621843e591bd297254cca2e8f5f1e3650bc82a444d843e0db42cb85850d7a0dc41fb90fb156244ec0dd81cf023e3d540ee8ef3011e00f40c58e970212015ca8243f783d6155410f81cf0b2e161435e8495089a0dac1b6836f085a5fc47a041eb823e03b41b7837103d5087e08f80ed06de0dc410f83f703d6087c0e785970b0a1af40f6836b06da0dc4259869b2d922ae427090c1085a2a7495c8533935225ac22d8abe89c31a6c1b6836f06e2125c2308ab32df2056c7988a9c8967165c2c286bd06d60dc4872836f06da431c226c4b308c211344d48374889b0dd41b6836f06e24ae4b7c844d12bd12ce1b6836f06e22a4c95c89a92df22584226c45b21a10fde10f81cf0b2e161435e811f06d60dc496283f706ee43bc87284f92d462a121bbc1ab2f365b2210fc1cf0b2e161435e81ed06d60db41b78371043e0ddc1fb844d0d362684b07853121c24314230842d0e822aca226c36b06e243bc87284f91332151cb0743f78b2e161435e80ed03da0dac53e8a710d3614bc87743778b2e161435e80ed03da0dac1b6836f06e21d5c5208a7d14d61a6c863421f8b2e161435e80ed06d60db41b78371043e431c2ac875714d60cb695c89a90653255422d8a74843f03b40f6836f06e21a6c53e87570ab1073e2cb85850d7a03b40f6836b06de0dc40e790cb21a61a6c24796c9092e29f41948f330eae056c2ac41eb8a9e1d5c53441cf8b2e161435e836f1ff6073c1b783712d92124c255815b1e85073e2cb85850d7a073c10f84a503d5087e0e785970b0a1af41b78371221e12340f5c5590651073e2cb85850d7a03b40f68ab106d60db41b783710eae29f44c3869b0a8e443c88984951e8a081c0c597b5077629bc2e786cf2425047e08f832d039e165c2c286bd03d6087c4d483e901da07b41b5836f06e20ddc3ab85552f4a0ca434d83eb21dd0cb60f5821f13520fa4076836f06e2) (ReplayFast.packedGroup 6 0x288c259832113b2084414489ab1436185c043968a8a8b1ecc30b877089ff02c446d44e189660c8416384e1141d12ce25984ff135514ce10a815b05a913fe50f830b2fd6286cb8f85db1f7912ce23982c7141e085418d84af140d11ce1638a0f096611cc50344b3863608542598a0705ae5484b5b970689670b1c5078345251e288a225c2150d1a112c8ad82d7140d112e225831b140d112e22582c7141e11ce1a089d8889711cc503844b14461a7450f84b308e6281c2258a230d3a287c1638a0f042a084417e8a0b09c30a3c4d58215060e3e52259c2c7141e085418b8a0b095f0a3c7cb444ba51e112c239c68d042a0c6c16b4467ae3e176c7e8444d81623aa2225ca07058e283c18a8a0b051e08547cb42c7842a084c22582c70671112e10a82131dee25e42cc8587140e40cc19c8a230f320d441af844b0d8a3f52225ca070d3a0c8450f41cd836e0732223c3d319d110be323828087ef0c8418d86c08793007c0ac93a12836031c08d437786220d7a1bac79b06bd0dc600f936b019a4f8a1b7c7b91fe90db6326962486d72bac2748ae686c30cec19b833f8c0e363a195c1dd01364e32194d1d306f90a4e27585fa84af00fc12b426d88b611545794257a9360dfa117c0d7271a0104a13421f803e1d543ac85e283db00e48e341e99d9e42940e28f28839b0854109875b067d047e290851b0e9e1572086c22d2cc903b6104845b276102be36a8472812714ecaf8401f8126007c05784f52f92007a057c0af0515024e00f808709ea573a017d6851d0500b63da856c804f039c40a96be803f007c01380af04ad007e00f822f004e4ae414981032642047c07681ed15620dac1b6837114da261c538821f14d61ee495e97b5010e231c4618a6f077622a445b86cf0b9e13049589153071a10b434f8e92803f009c117932101da07b4558802d0b260dac1b6836f06e2007c2a99795005e24d45388955043e09543dc852504125ed488690f921c2414c4978a6f0bfe231c46186cf115222dc26281ef0a0a1cfc04986a3095628b40ad8f50805f009c0f4801f804e08bc990801f005e2a942958992805f149429d8998803f009c117932103da007c0178ab10f7224bc95e8209127d00be0f68ab1154a39544c9401f804e08bc99081ed039a007c0868aa512ba264cbeb96110ab6295200fc1cd003e009c117932103da118413686a3005d09b60f68027118e24346b281eb860a4a3a0e6c0ed2f6a07ac55080272f6a257c4ca81a304da0824462920f039a02c44f8421f804e08bc99080ed14da29c423097b514dd007e46188b7118e22a4013822f264203b40f68ab1003e29b449a898714e21ee445c97b50f1e1cfc3a18a6f0982024c35195211459024e48688a1023e07b455883610125007e0f6801f118e009cbda8aa1132a0ca4351821e86532a844508027156212c4136c147043f548451b40938dfe12c425685b50b4600fc981401f9562231c45481ed0d9e13140b480270ea208bc990801f154a266452c80930d1a1a8c51d83132c2e1e6c3bf4093804e08bc9908aa5118e228455884b1028e00bea908a3a803f087c04988c7156222a40f686cf098a0ca425587b902c224341b5836d005e007cba385cf1b0e09b200fc1ed0df2007a017cab106e2402200fc371003e0ed40c58f52803f0c14013802f003e59840c8432983da1ee455888a90d9e13140b0890d11420dac1b890df095e04fc136870721c60c14193c3b5032109b6346836b06da0dc42e786f90776063c7334093918622dc55888c7115207b436784c503de141439f85030bfa1304486836b06e225744c9809321aa116c2288aa713522a3a049c93903da1ee436780270ebe047c55883610b520de44308867237a207448185b507161abc38383cf011e024a10fc8c3116e2ac446388a903da1b3c26281ef0a0a1cfc28185fd0f721304486811f06c21bfc2da826d12720c9c2d1821e864f009c2cb858506d60dc4bf990e484db2ac40f686cf118e24343dc88a909821bfc2da88c3116e13140f785050e7e1e4428185fd03e64854450811f06c212c4256803f0b460df4430881d0416083413680af126508be08f80ed03da2ac4016836106d6007c1b7837114d22a0449b83270eae119cbda8a83045e1b3c1948957041224bc46388a911420cac262898d0aae035c0b2816721c23bc401e80b101521f443e487f110c242b41be8ef90b5212c2194c11f01da29a401381e906510cae08f80ed14d206ac01381ed0d9e0c9c23387b915022ac42cb858506e222a4450890d08e62944ad286c314621a8c8578703057e12c2194c11f010e040c0f697b515061b3c117832708ce1ee41b8836f01da29a43ab8ab106d60db44c685571caa43e48708e95118e015c8f3890d0b52168c37f4257aa425f3a117c11f1502459419341eb86de0dc4bdd4027815e08bc1958ab103da009c0f583290a720a44463890d04ae57ac8cf831106e9095e117832b156207b401381eb065214e414888c7121a095c3dc85970b0a1af4076830506ea1bfc9708377046640fa1bbc9b92e7626c21bac36d06e2502407681ed0d921b3c8cf8a6f065b0a6496f422f956207b401381eb065214e414888c7121a03b41178a4f0da257ac18589b8845f2ac40f6802703d60ca429c8291118e243446587b9045e0dbc1b88757065a0d6436895eb0616)))) (q (q (ReplayFast.packedGroup 6 0x48f238ac01f23c1037e00f80de8e0b007c8bf46af803e45f2018c01f0061166e00f859a8d3f1904b5d46998d4a14e43b9468f9d461a3c7bc46918b4e479a347c25d1ec11976b338e6a8bf73adc7c7825d2041138610384e08b2f081cbe14093840e024a174c5a710f1058e0b182e88b2b1d3caeb4593862a5a922c6c01f04ca0a1c9714533840e4b42270c7b51a01119eb3496f488971ed498942fd8cfa538a171c4a32d01073607e96388057169c30e401d805600740e68287042a084410987c105c60bf411f9027208e0864147859285fb0b8c015801d050e085410889a5043240ac147868f13b50b8e3a0802b003a0a1c10985fb13bd00ae10a8213039a40cc4db801d0e821a4200ec2e3003a112c06884e1039a00ac10a821320660a2429983412a420bf2225c4e104263b9c0e6802b05c60854819828708960a242338532889700740e6844b05c51386171801d09c2279c06882e3003a0734270844b13cd138600e81cd00560b8c22a844913f2245c4f5444b8aa6508c043936a805700ac10a8213039a40cc4f1844b064a3e7a225c2131f0d00ae143821324d20b8c00e802b01a21632015c02b042a084c0e6903311e2299a015c2e3042a084c0e6903300560a242cb402b803a0734171844b01a208541099033050e00ac2ca89e313f2279c48b83e313d64f24270458d842616349f68ec489c34cbc4f9444b89c20b8c00e821504260734819802b0b2a19743df89170896279c2a9842524020f9a32ec287042627e4539823f0b1a3b12270c21309c239744fc44e18b2a0fa401581cd05c6007448b83e30b0e138231bc3e903ce07948b48927260a1e122eac0f5238914ce539845514cd0bf651e8455145d0b8e0e682fd0f7e14cc17189a50682164e98489ae85c7073417e87bf0a660a1c10882130b260864171828704320854108930913b60a3c7b145938d320d049848741144d14ce0e68215042640cc14382110e82278c4db8a4d04323d8412d8f7881db1eec0764467847e175200ec593003a08447b386990a660a1a17ed6e9050d007631b8593050e08fc015801d0cba03541448215042607348198a7304223d9c14389b70432293417e846714ed164e10a8213039a40cc2c946998e82277a33bc74f249518de10a8213039a40cc34c8593aa42164a2eac2131f2114d622b8a3e8a6708644d241cd842a084c0e689a50a660ce43cc86768a6707341438715134a086410a821113c61a3c29989db051e40aa0e6c7150d5e0a1c10881cd0c2e3f4c31b82191ef107360e68715050e084410989d514f60864171c23f1ec1073638a86af050e08440e689d504323d9c14387150baa0a2435781cd13aa086410982112d220464b8487052e3e3c9c12d9666839b085410983390e6a3bdc0e682df050e18c410887b30c2e0b8c34f8f7885c70a1c1ad8215042240d482e821905c627144b688d50a6a24649c047158d5e085410987151dee1cfc4c08a631d9a277a38ac6af0e82298c4ef87151d790bf610a821105f91abe2ea8289050e084c4e58abd13f21abc10c8a5b0e7e29cc11f83491efd1cfe10a821104260ce419b87a10fc91abe10a821104261abc5398ef713360d4c7b346af850e0844109823f0692409a319c1a12f6d1756143826505161f1c2ea867713490bf618b82fc8bab08540158213003a1abc2ea87410e7e1a4477b86328e83085410897908e7f0a1c10985fa8bab0854108894313aa08243da873f136e1754bc889b28e7f250c10a802b042600740e68ef7138a03544b68ee70162337a2eac287042a084c11f9047051e5c242ea89ae8d5f1abc34785328e2b298c1a48a4c8e0b084473446af850e085401582110426007477b8339066e03543d081f72d220c0c34f89d50432298a34fc2870c6e0d4c10c89808d33084c7bf4691850e084452682191ecd1a3eb8485d48cef0a1c2cc85870422280cb8485d506be27fc35f89db062a1a744ef82191ef51976109969c8c6f085410989a506a60d244db8ef712d918ce06a969c8bf708fc7bf45e39daa3ee22ebc2311ee5175610a831b2a425c9a2c9c5930baa278c1a689848bab0d041a189728b27276c515834712f914ce29989db14560d2452345338a660d141a789e28a67280c1a08a7a858f1eec317931f27d50a1e16385330b260a1c2ea845112850a1e2598287137a113c4e545938a660b1c2c982831285164e29982c71f9212cc4de8285134a164c4e545d5896626f22c9c2130b1a4e9c12d8f868b1b084c12c8f868a670b1c14285328a8b1efc3334533858e16342ea85930a8a14cc2eb97092e3d175e18d8321062a175c2ed90028baf166410a85870b2a163c52f95e3047629dc1a095908a67166410a858700561654108858f042600748b39709258e4a3c2f88fb50bae578c11d8e5d0a6603522ebc30b0bb6277c5318a4d0692429a2c9c2c70966116c2c945d5858e16342598963152e11444fc85450b2f29cc7e48341069228f4a908abc8b27113c4ac458d85060b1a2c2c585132e14944c845858a5614ec5514545842a084c19b833903f21e8c8a544ffacfa3962270c01d2e1d12ce07f864d229511ce45392ce8897084c72e42c7842a0844163979114150b1e239844b058e283c259832109c2281ca908533144625e44ec873d034216144a484ff101e24842a297eb143516162708a072a42) (ReplayFast.packedGroup 6 0x22e4e1866b09f60b146dc89c51bb616a4249808b1bd626440c486f71b2a50a46f688670ed253fa045c9c3138a376c1628db90606375427d8991064e21843e581251ba21704176929b01150c9e27d94291acd049616289911386022c1d6899d1bb9022e6ca89c3138a376c01c8493058a36e41818dd5025e3634335846d09f60c9c158829f1bd215848ab8da707f650a4430886b10ce1f2c44987eb116226dc0938dd1135e015c93b82ed153e344c2388391011601dc368812502c603a410487ec938b0b146dc84fb064e0a7c6f48e0f1b4e06241fd8059091226b24e1c46d1bc924e6a7b8e04918300a412a44fb864e375a181c3270562376415d82b91bde375c6dd89bf0b560a7c6f494fd040236e46f28de70312365418181270712378c1dc95151182377c6d384fb13590c0e14687a903fe085c181871d1bda16ac36185910b161e940fd833b240a24e414282511ba6096c1928c3f043231824dfc29f1bd253f42af8deb1b7201640078de5031a369c6f3944b03ba376c2ab848703120fa46ca8979284126f62458898936f015403b81091bc526b66ca8da7053e37a4100856328aa105c1d28de30236377c6ee810929b5264619383fa92731584bb68990864f26b44de83271bd608cc0074327860a24e419389be927326f42d583050f4a07fc3cf81fb0f5226dcaf782ff060219fca9c93d91272166c19e871b049a25924dfc9bd060a07fc3d489c3042e0c044df49c3937a0c140ff800f0b5606544de83050f4a07fc3cf81fb0f5226dcaf782ff060219fc9ec95391272166c4b2824d067926be6f284b7024d26b64de89ad060a07fc3d4800f0b5626bc38d83272bee26da4d7c305138604fc4d749c3935a0c143d481ff13860bfc14f8de929fa0ac42b08de71bca36e4093812f096e37648ab8ded1b4e097c5f249c3860a07fc4dfc9b7032926b64d683050f5207fc10b8301136e26f66f782c11bb126ee021815e93735b8493b49b7a2de37541598dd8936b4b9c11649b3857a3c820a7c121056a053a4d8c30b23b926be6eb89ad9b720afc6ec49ab9bca51e46dc49a98b7e0e8244cc4b7133a2264a1a49a183ea53324cfc03f25f5267625b91de923b37446f68ddd1bb6369c6f28de7123a12dc612499b8cd619b44cbc9971bc926662fb85f91bbe546c6e94997a9ee37524cacad90a522b4a4c9d73f231d26462b08293185125e611a8d94853f25e414f498f9bd6003ca3694ec853f0a7c4c8898f2a392646292855f0a7614e45e7498f853e157c2a094f091fb03a4317861711f90c9e0ff8326931b15842af811d024611f47264987810600c24c2c6690cd619b494c8e02930713a46bf429f8abe25e414f897787da32642948c9287db14e42928ca2853f07ec29181e312f2360414f84e50f3e0d7c0c68de6853f07ec29181e312f20fb470a94f90f4a0a7c294898319ea0d0469693fd2a3625da4c1c1fb2f35260646487fb1d610a7e3d2879f03f6157c6bc834f069233bc694837706be0a7c8b9833a87db25e429181fb07da508c2b189810a4a14a46af8451168d26062af856312fe11446ac497f968214e45a749798a461e943cf878292ef377c27c8de487f70fec6f343ed8a4607ec4bb979b0abe0fb44c0897d0ac625e46ed846d12fe3794a8d921d091a37b46e98da704ba31ea236c5610abe53e4a7b96a108d925e61f685230f4a1e7c2af950d1bbe1df4a7e93051bca25e46dc498199b6149466b497f8abe37946ed8d8b1bbd25f64be85390a4a35424becd490a52350a4bdd61319c125e627c84911a8525de1f6855f12df25bc29d965892df2ebc2928baa92db015402b812692d7005ca4844118cd619b4206ce1d29ee37fa1f6c40d07da10141fc8e3087db38e41f68e42881b157c2b1921d2a1a103471084111b511036205840d1b69259e27592bc92cb0c6436f96b30e6217049bb916a92c7120433e87818e961e024b0c6a50a8e1dca48fc92110ba247c454831c92331b54adb432d86220dd419646578f6a49b448f89211232243446588d50dfe195c2b4490781425a5a3eac5a9094a102c3b387d5120d2426a7782ae82eb24240ba84da92bf06dc3ad94ef067622548f1875692bb09a43c8939e92b702c49fc49598e9e55fa4abcf5722aa3cea4aac0e7122d254e90796be92a31abc0c9406780d6019a4a5c7bb26b51ff605987fc929306dc3ad941d08fe0cea4a3c4f529d1251641481e0928706ac0f1493f87ca18143c1493da556077a49dc2ad22b524e610b92970b82003a49bcfd5057a3e5a49ac0fd006124ce1048ee48c671cf4319492783ee077c491c0c7019a1aba48bc45b04124c42484c4d9269e1b841554001800200340a748f1a8de0e4a475c58f0b8216fc03780309137226c47548db8e9e1dfa468c0972c31233ea0e954b0ead22f61039750879305541e448bb8192046a45cc03700f5170e2e196ac88e711cc05748a7869e49ea00fc01f2edd1ace00f86b2911b007ca654879803e5b9a3a9c01f0ea521be00f96f290b3007cb7e4843803e5c6a41fc01f243120a600f93e2902b007cb584813803e569a36cc01f0db1204600f96a882a7007c0a9480f803e598a400c01f17951fc600f94a68fcb007caff47d1803e393a3e6c01f28351dc600f93a08e8b007c8f7464b803e192a3a1c01f10511d0600f91a48e7f007c9644735803e)) (q (ReplayFast.packedGroup 6 0x3c01f8deb020e15dc435880710c21f2c0fa808b0ace38242168001072507fe0078de3080610042ef8db483f7394ca7e8e46820f378c00784011bd9016e0c5812880272cec69f8451165d003e1938de703fe04a41d9805b002612240838327001e04a43cf87a91bd61ca437b8dc28027016c08381ff053e37a4009841702520e9c00787ab0f3e15842b18e2f1cae38ec25b842d076637ac33386591ac1016e08381ff053e37a40098417083a04a41d3800f071638bc72b8db71c7639341b2842d011e53e4a7b94af03f6373c70283b3131a220401d820f1bd6005402d8e088717041c19381ff001e04a43cf87a91bca53e41d98deb1b721ca437b84a31b85041e0ff829f1bd2004c20b8327001e39147218e311c7e16942fb838b020e38f2193c32703fd0e2e00781ff1c8a04a41d38e29096e1224a7a84e3001e39143cf85610f52173c37b87291ae1041e09483a71c520d9404594f929ee0ec46e289851c0238fc1d9820f1bd607d4938944c802707fc09483a7001e1e7c2b087a9076637ac1938729020e0e2c7228e291c860e3471e86f70b4212dc0098d4c871b07fc007829f1bd253e470783fa8717041c0ff812907661e7c00787a9064e1ca43d586671bd6158c1c586591cae1bdcab8438b820e07fc09483b30f3e003c3d483270e521eac3338deb074e158c6b486f71c5e395c6118e3b1a9e547c5a484b71c99041e0ff832702520ecc6f581f50f561e7c33383a7001e157c2b181071ca638b47238e511c7e0d943358659184638d4a8d8d4f07be37ec6d985f304ba0e2a193c3b1025107fe09481ff1c3e0eac70b8e1b071a3864193800f1c4a104471085a507de17dc21681290f561e7c2b183b51bd6199c0fa8659152a206447887d900160f3a1c6ce1b025207fc70f83ab064e003c71284112a36177c6fc8e211b5209742fc83b51bd607d41c5c92b11ce531a0ffc00f1236138c7128411025201c4045829f0f3e15843d4856303fe37ac39485a10dee1ab46ae8901010e237c8b889a101d2245a0ffce1b02520eb40ff800f1236138c71281290f3e1ea4703872d0df6370a0ffc00f1c4a385c48d81fb085a386471085a50bbe36a4a8d8df9011a17e410681290ac206246df808700762cfc70b8327001e389420884b707160e34abd840c83f7138c094808b0f3e15843d4856319c6355c274966f1b85003e6ed829f1bd253f4094856307620e9c022944b0b5e53ec1c383e9076637ac007950703ea082c0fd8059007610dc0ff8e2d1ca238d471f805b0bee167c32c808f085a11a46ad4437825201c421b8e331c7a392c100c567085a54bc43841ff82520e9c6ee8129053e37a41d994fd07620e9ca2580450b5e0e1c6f5950703f6016401d800f0116267443b88071b8107ee2b085631b6636d46d68daf1b6235b46d5412983f60c140ff819703f60c140ff84fb02521bb46ca808b1b7233dc1008deb0e360ebc6f78ddb1336124c74741299b2a1e946f583a91bba0d9402b87e71b7233dc1d78ddb1bc625b46f785ab27b237541078129137e00e414f8de91366369c4bc83e91bda1a441be810310c21f2404496ea92db00e4045829f1bd2157c24985a9298a26cc4338da712060774a8896748fcf07ec1828d9e8f4b07ec18281ff032208066ca81fb046e07d42e7829f1bd204fc02c8da71c1e25e46ed83e91516263c37c8dee83f70a7c6f487ab04021e7c2b187e703f636546d387a51bb60ebc1d195151bd637746ef8ded1bc6046c3338dcc8f4b07ec6d38d950fce375c0c6896d1bd60ea46ee80570f4a26fe2d38dec92db06346dc837312d91e963d289b38212100c8f341fb83f6378a4bcc29f1bd2157c6d2496d8116376c2d1967b1bca53f4a7b8def08da37523d2cdc5011659ec71e94fd29ee39142368e0083f707ec6ef85df853e37a42af85632a6907ee14f8de91c1e07ec6f581f51b2a376c01c896d07d6168c1be886110c61f2c46f87a508a610b42ef8979024d1e966ca81f52972049c4bc94831bd907ee14f8de91c1e376c6ca87e71bae0ea46ee8ded085a0fac3d281fb0bee55ac43087cb237a159ca2e83cf1ba2374c044826f250e093c176833a92db168c0fa83eb29da25b4430954f0f9625e48d781268fcf379c6ca8dd70fce26cc14f8de90f4a07fc3cf855f0326056c1698df09367022c11d84eb136526de0d197869367022c2b089ad89d233b24c8c3b90b7e17c23f6c5830be11f9e37687e70e3a1fb248dc4bf123638946e7848729f2393248dc4bf093e12247088dbe8fdb022c14f8de91bde266c6e48db929f237942448e8f1bb6383c4d647e783fe1e7c3d48729268a26fa27dc13f032111b62d489b287f707ec0ef829f1bd21e943cf855f1be10e462c586c2864f0d8c1b28e16860719646f6408b89f6022c1c8818f1bce0c0c6ea8327137e11b46f2800f1bd60fec09f8dd9053e37a43d5879f0ac207ec2b1944b2e821f9c6d384b71bc6199c0e18bb887f737b42cf8de5031e379c24581f51bb60fec01f837f2a56218c2bf88df2866378c37686590bb90fee6f28ddd1bda376c4ce85a7007e550a1c8cd95064e0e446f5808b001e08d44b6846d09f60c0c6ea8de5137e379c01b871f286616bc03d8ddb0fd61254435891a87230c9c04584fb1b8e26fa193c08b09f60c0c38e85ab28663752045cdef01163762092c06129c1) (q (ReplayFast.packedGroup 6 0x295e034822694ab567c23d4a5380ca08b215ecfc11f2a0af47824a5189e2509a527c4f10325293618992de9497080c1164a47820e080c50e822c947f0bd40834175a3c605d2509ca13229928f6253848c9477123425592b6946f1d542cd4a35a7821b942cd4a338da20c249ce45cd9e22460480c439d873a1732518c20912661e3c9de4a2f9b2601ea4bfc97f0a4a14a45a347198b121c62516c44f166528ae21b8a2985d24a32513d3ef2a3128962ae977d0845288e6bf8541178d288629c8bd4943f1284251849d21dd287637386e30b35286e3a9851f90b2147a50cc2550b220aba50bd217142d18163028106942f115c59c4a15a32e1cba38cc5910dd51c363868719020d284e25584a921d928463758106941f3f74506cf11094e404a505c37b22e528263898725020d281e0fe88730321281604e810093f327e450190b90df642ca501c6f90dfa42d2500d2eb02a127fe0c080be93f341d483886f720d927d604c8361049d27ce04b80d493e300743df81530efd27be2e48cc893db025caf049eb8f7a1dfa4f4c22d10521c1405f49e783f2078a4f2c1db017d265e4cb8f0c93c745dc1dd49df8d5e0c9a4eecfc7085a3f124edc18308d127660c180be93af01542db948093ab061405f49cb85863f524e3c46901b1271641480be938704bc01849b3822e02fa261c8c7118622a445b84c109861e3c4d949bf8e7600b446388c3115222dc26189b383de14124d7c4e5125e1f7cb1649ab8b5e5e024d0c0df0ef9266e35781949333216428e49978586401a4c7c76d0ed644da237c4b709f246f444996d7002211ba4c6c0a3013e0faa359c6d10d6526161bd82aa92f318141f345158a2a49824b6c33504a925962fc919c852f447c831905121460a5c8824939a00a40043b68fc8926f1d4c28f492b8e9e06e210fc21f020d205e3358816923b40040e28eae92370f6c28d49079d5a3fb412e8f828f5b3e3414aceb504ba40720d9c1b3035e00c206bc04702fa11a43d680d703ae0a523c3c6ed2b8e13ac29c91468dbf2fecb068bf48d67086418587868c8f1f3408d45e782de02fa0fac3190dbe13d43de977f0e5a179c2f686b303ea191c4b24901a9de590a439c15702ba163240cc0f3017d204649b8f068fcf21bc3c547d9862659023e4c24b29dd1eb600e8469008e1dc406b405b8a8e016a3d5c58d05011ea6137889480d301a403280be8c8b07e490d91690c8a11123d2c13b0d1252b23cfc057046e22e2040c5a12319017e02f808100ba082a3a2c71f0afe1b0a3a1c5a925fd1cd61fd873383ae02fa03fc4df00fe4d4a390c7b70616176c8d487210e011236399848d1eaa129479b448d891a123c79e4733ac9e3d6a394c0ff25091c2e05080be89df1cf41a5971687c30f8c1f086050a39019e36e84ef0e61003e00780668b87003c2e146d9801e241a356c00f26fd03de00780f68d07003cbbb4679801e5762311c00f2f19177e0078872803f003c00f42f7801e0bda2bcc00f0c4515de00794c08ac7003cb0e4561801e5cf22afc00f2ca913ee00796c489af003c91444bf801e2042234c00f29a110de00796c68823003c33c440d801e4562201c00f29910fee007948487d7003c8ca43cd801e517a1c6c00f24ad0e2e007873286f7003c3414327801e4ffa181c00f0e890ba600790e8853f003c3a14295801e4b0213fc00f04fd082e00791c88407003c94b41ff801e47d20fdc00f247107d60078734839f003c3854129801e47a2093c00f09ad01d60078074820f003c3d640bf801e080a045d76d1851016e3d895da80b31b64396400f8252003c1b98de3011602fc053803d00b20eb46f68db91bba53e402d82e9020e490c6ef891d10c2546c9bc91b9166a374a05fc0bf011636e4094818b020f022c0078cf7090e379a05fcda7001e26fc2ef808b1bc6003c09480bf1bd636e40fa94f9020e377c1bc88610f96073c093842d071e26bc0c58de6839f003c6f180bf1bd6022c083837910c6237c43087cb0bbe377c0fa8db90252159c6ee83ab1bce53941e640bf82520eb42ef8de3001e02fc03081071bba377c1bc842d10c246f4a2e81151ba502fe09483ad1ba237742ef8de3001e041c6ef837923a6159a045c08b001e00fc05f8123092a07ec0ff81ce83f7003c6f181fb08020fac71c41fb8116003c01f80bf024612540e7d49706f502fe1058129039e0eb4007803f1bc60dcc0458303053e169c9218861237a02fc14a94fd1c5638cc21685f7079e00441da81fb097e4aca14ac0bf001e00fc6f1829f2486218410583031c76393414a8938817f003c01f8de3053e490c43291ab10d61fd443091b90b4e082c18183c30bbe38345e08db7011a472c12e82450ca2476c05f429f84160e2c72b42958242378c1058129039e0eb4717842d01161f2c42091bd0ace0a7c6fb832705290e2ea7e8e4a853f15ec2bc829e864f0b7c99143039bc6003c20083eb03fe395ca7e8e328417003c236820a853f0f3c00583928417265c00785a90415073e007803f1bd6041c2bb88652356073ca8d85df001e168c6f18dd31b4e37b432c91ca8417022cb3d41cf9bbe003c01f8deb020e15dc43291ab10c6237c43588070b4607d409f837306c604a404583030bba0a7c093820b1bda37744cc861d0756073c6f38def097e53f44d543039bc60c0c6f5429f9bc6) (ReplayFast.packedGroup 6 0x101e7fe84951e190ffe49483ff080e43b42048eda9c8f59e4b384d6b8912128c7874b3d9ad6113c22d8b3c9c8b402478884972031390e12f8fcc9c7f4014757825f1f912a7e54f8f9e84b33b9c12c4e3d9ffa124c8034e3baeae199a71ccfe51fba12247ed4811af26204270ed5491c3938d632696329c6717a422147118e22108a718c1a30a0538be0fb81de9c5b0374b6f81d49c5715fc97c4d6b96a611446b54e29807e4bf251ec449191528ee0998030873b0e7406f448d947612342548a3c9c2b38545fb4e258c020f7a6c5d4a30b225d2228ac5151b153886b188133826e04cc05f4e1f8c020f9270ecfd92e463aba689c7c11a251816afd84108c0318043024e1b978a116c5674e19984e116c5724e178a1211f270acc0509c22d6a69ed217165a114469e4e1188ae11545744e0faebe3f42706ccd5089e3372586d58908b6113c5864e0985763e7a703c44919cd3816671844f19e1100e2018a4a9bf737ec57b466199ba116c58544fb8cc213ea095c12b1129380e8528eed03863d2a700cef503863d5a6ffc32f28ee0aba373c6e726ed04ae9f7812a9b1b181c6c682548dcb00f4372426d84da32026fdc45b192937be6f794629bf317a4b8694629bef3d2477581c3214537c65f185db192d1a2e3d387a30d161f426f7d70d2a311fb62c587ec9bdb11fc16a4deb9656116c6a24bbd977a114456a4de9ab0e5dec22d95869b571af4a238daa9bcf1f442224de58f4611126f1cc1708b62b826efcbb10bb62eca6eecd47182a176c6a24ddb9f323c2415c8fc29bb323348d194509baf32146288b75101631ba6eacaf708a2321a6e9cb6f18be0d2c627405f8042017a390c6d50e4125862a395d48c670d14319491f86a22582297c52f123d0b1e22782c68d331ed434c4843803a210a6e8d6092ac900262e380089b9f19fc4844927803a249a45dc0ef1175204e40a88129b9b081c9234bbb8cfe2eea48dc1b512351f660b787d892cf1ee44b3432b88360caa6e4c45326812ebe3438bae9b8f142420b858107ca00a42c184809b8b17240834027840a009a0d7c1af2d71370e3db932c8eef1ec43bb4dc1868a4bd26dfc34b23f11fc600e87f09b77110c9034a71893229c26dccd3708a22caa50fcdb9143e5da26dcd0e721d612a479c46d9813a1b62538c49f14e1265e4cb8fb495572aac2114db79856165c5b14db585763e926d9c2ff2bde1c126d8c01d0ee2077a543ca8704220bea51ec491147a43926d7c5890042482a6d6d2930a4136ae37084d89b53530c9e391ce8f9b00743e64da782ae06526d2c17109f5367e91d8fcc9b2b1e1446d85569b271ec434e87009b1b0cc416d4d818a7a360251dd2b714764b642464d87a806361a6c5c2e90bbd361eb6885390a762ed26c0c7b5262a574a6bfc7b52c8a15ba279d71302e213cc1d681969ae31cfc0834a35946a041a270c34b09c12066ba680691032482a6b6c04702b603726b4c6430b89359e034920a9abb17ac2cd4d59843231326a8c5411951353e20893ae9a87481c1dd4d2d8ab23fda694c7511519344e3a781069a031efcabb878299ef39f4bd8901499e7124425490ae99bf39c41188f6699933eb464ecfd1046e39c25e7cfad1ece08cc7e84a6b8f4229aa5e6cbcd179e139464e4bcd979a325a651c15d02ae00c2649c049083a27b23e9c5f30fa531869188e88987f15fc4364c25a83a11fc5324c23840608a25e7c4eb179b13a464841298b12164437581288e23199c933929e843f1f0c3318711043d2f2e1df806b80d6064a5e3c8590a352f0ea088b6286e300741b881e297835b7c53c4bb988fe3b5a59acb3513fd2ebe1998137055d2d2619e81af130a0ce25a0c75b2b951cae395818f1b41293614c8a4c967f14ec29c8b6a92df2f0c4b74b3b96762d7c29b8b62967714ecb104b398776170cb0f4b3591a24daa573c541108d13ee27d96cd0b351b9601f8e9a873b1b941ce4ad384663da2560c64320f12afe3df86670f46421a55ec04707f52aee2928bce9573022c7e64a4f80d60c0c52783a080d701ac0b883a0956f1e6ca6c4ab58b120e82559ce6b04b639c2558d5bf1f1d275e11a89d6955f3dac73b4259ad3a3ae412c8f9088bb102422e4aad8afe162c35e4aab87ce14442144a7994f2203a554d1911f0d033e0678030954f033c06486ae8acf17fc2b34aa59ec2096c7b34567812210b4a3e856695471abc018807503292a863038250953f19b480348918c0e041a22ec42d295e224422e4a9d867a0aba534c32f14d12a6e85d909b1e5a11b482e4a998aae236c2ae4a97a02a08dc73e4a95ace63c9c12f84fe952759045314a918b7a1baa547c7e5032126fe29489be951b1efc3bf4a8b87d24892544c41106f60b6a543ca1d05fd2a1650e92de950707f49c983b50329264e25589929503134c0834a7f87aa182a53ec0a104a911e6a448479210529ee1e6920494f3011c0cc4a778f6e1c1a53ac0cf019220022d4c5a92cbe4092539c4110d8529c650f8f5a8fcb05743f248d1808e2342537c09b0c151bd637a85410a522f32396c7a70f3a1cb2536d779234d28de0838129146d29ae305886e907f031c41f4a69817e299e099898494cb1d6cabc40678f8a019a531c46901b9297e21b928c94bb0f5c8e24a5b81622e5252cc02902010a4e20886c30afe1baa045c2930115)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196e2ed865a9ff74dac52b4fefa2e60aac0b581929fbb3f74b214fed83ce49fc6f94a67aac2299c0c94fdda9de49026dacdb51f9d3f6e1148a57175e080a7ccd4ef26f53e3e7429023046a3dea7c1ce85057639b27b5c0b3021d3da678a82c520452d265a48f65855257ec3564b49867a2d240fc95fb14053d867e3945d1efd3d7e8f188109c1338248034db59b6a407a7adcfcd1eab406415d8fa29ea71e843d38a349ae74fbc8bb8ec092032404a2246619e9219824c1c9831ae53d167a28fc89ea32e54683834b199d3d2622a97729e8b401c1628f0c9e8708947a14a4d853229343d083389e8705bc25f81909e831dc40c84f3f83b619e2377c6ef0c4124ae11482030ea208a41138a5704060084011892a8fbf08dc80d40af8fbe02ba4b6c0a112d9230630383311182158279ec7530a41306e60d8c149e7710041f7908e968306dcb86829d1681256e104895a9e7351ec29046ff8f721bfa79bc09d13fd3cd606f877e9e67003c05f809d00613cc6357806e943b28749444f2f82b624f2385c09d0e15337e00d9558917722ec66f823b0616313268bc30d060e345a796c0d301961aba794c1811e4311a462e4f1d825e135a78dca65112a1d5a787c95f0ab11dae845908d0ed6422277ec7b52c8a00b23aec3310eb93be6562845116ed2b0e5618b5f01622b82559cab31d0522464488da29deb027c1f24ef388a22f8275ecbd91d7a3012778c7b9272931e663c845115e53bb621194a515560cf251bc01d146e1e849fe4eeb86a60d245d34ec9a01e125478b4d818c361cf46c04ebd86a62d6a74acfbf1d2a3eb275cc23b09ce2ff223dc43708f5358e208970496972d2c8b84d5788a2355c27584e51ac52d2e27584e51695355e9fd845109d2355a4d6c23b09d626b2731c0231d79394e5f48bed0c2a2f7a71ac2ad102136fe6418bdf0616318a6b3cd67017202d45674d67975602c4595475d8c0e1d725e0c2031acd135626a8a28952f077406d4a0382660aaa27dc171146a13ec3d397031d911b7e60286df15b90f2602583fa832f00740cb928f0332056c98b925b23622a5cb8486c101160f245ec87639ca63ee21e4ce671dd6390a0cbd709032d0cee149810684975dc47dc4197832e496c1af8799067a1e74947920d0496007471a8a97033204fc5e0936306762b6c5f48b5717da2f74104845b0a824b6c90893a88677022cb43424b832e38d454b8199027e496c8f6920d06be4a3c3d78799067a092c54b828d8116399a125cbeb17d22f845ab8bdb17da2f7431782070da21504ae292da832f065c0b0928f241a47b4146801d1dd608f471a83c9152e066409f93630516398c5f58be916ae2f6c5f28bed15b6082422d86d109d215046df96d317ba0e2412583bd0096203a146c23d1c6a2a5c0cc813f24b647b4906835f251e1ebc3cc8eb917d62fa45f0968316ae2f6c5f28bed0c5e081c1ac86d109d215046df93a92c9a542c5ee88c711860cec42688d5051a45bc3b18a0323513bae04c8a789dd31f1c9334ee78d46449a772c5af288d38d60cb816d1c693b8632082892dbe317276ec171269e5b341164e35879248343e38e3b077d38b600e892299a30e9421143c9ae120f222ebc213008e0264357820a879338d454b91ed241a065c0b68cd1079216ec2d6808b0bae3ee245dcbeb17b60c245ec43c99c6a47b40cb816d19a23b7498b828105160664906971f152e046c1e4804714f222ec716808b1ffd3b760cc819702da4c5c1818e35241a2a5c08d8eb917d62b6c5f28be909d2116c7ff4eb98332065c0b693170606483454b8e638116390a1cfc39f00dd38d6332835e98c33f242b28fce952f47b40cb816d18c22a5c668922c98c35c249068c611799337e186830718d5318663091ed1cc531860cb816d03fa47b40cc801d19be31842d6804b101e22ec4364c6199a25a2c75c8c612d16040cb3684011cde1a4402a8f6499bf065c0b691ed19a206640fe97eb051638d42d685bb05020c0c66f86aa9c6b065c0b691ed19a20664b4581fd1c6a3ae666f83031d7138d6bf5828b003a38d24d6c9ad047538d690691ed032e05b466881fd077238d453c86aa9c6b16fc1d08e35088602941404edb8c723732734ce6917d13b5627c8dd88a2b145405f4ecfa7de37a2494c3cd0b35175e73e8fdd202e24a47b980550b4e00e42eb946a958702e405a8ac29d8319347604a97952e3ee2733ce67202d3b0607f82809cb7396c11b82311d8136be1378ec5065a09446d7824e9d9b026c4bc4ec584de54c2761c1070b861baa75ec021037201a275ccaa504622aca457c8af09d9337eb458cdf04be39641188ea29d5b4fbc1454ea584623dd274bc03900ed3a5612d8f7c9d2710fc22185c48d571aac7df46b182660aba355d7251f5915d635885750d5538c61e18e309b7736ec9724e8f91ee395a744d28f0d8139de04c8e6b84e6588a734cbe316ae5b545f04e679f16096c7e64e6580d24dc2731c8f31eed1f3e3e7917709b2136c2e495849caf185c32d4e55816236622ebc5d71cf9394e7e682c12031394609982ac9c9f55d4a9e4e4da83a478cb864d358f8a0d7a55dc34306a234d23e8c7d1087d29c622d8aea92af14ec29c8aba890b45544ab849d0909255e8aa97df12ad287e5388a1e9c9749f422149099212590a721d0171c863aca494c4011ffd) (ReplayFast.packedGroup 6 0x3c9c8b18e031d962eba8c0c1e91e8a2dba51fc277147d45fe050832f29ba3942843c5af0d821dec843517d8b5e50ca8bdcc53089e316a881c133220545c630293d0a2d7015c8ac4375862a0dd49445165865e42ea87fd0ff17b1457e32c8ab09c2b2fe46008c050c2a3852846d08d04753a5e01c941f1d2d456674b803928e94556ab48e82a207280cafd8984846348c4118957298c75d847e8485584b20ffc214885518a22fe46558cc304321a3a620d1031d7921566208c8116ea320c6318c6f18fe18c43dd86d1068621528a9c1c916dd452e2c88ec2a28b08a44958e2aa28707e40998bbaa0e32d642f48ec086270c9c0f181a71ca20c4c1574e0d8b42167c8124b4985120c54141835d1691381e70684551c0d37fe3c28c5f1c0645148a3876921612ebe8388f8e969337fc5d78b488d0f1a1c7f7513f84be3ada54ac2591d8a2a5251ed69908aa28f26ffc0bf026637fa831cf9f20c63f2258dc6d1163504f60fe813d126930461a0834f182143468688b56a27b054cabb5135912a0962898d5f5111144ae8f282f12e19171e2e383a09e9b3d3411d51258f6a15c2891cf270cba096cb39512187ea2aba0bad34f02e9447e7ad91731e213d7e7af848ca23b0e5c3e850e7803a00c487380d49113314c6288c3d18b22224627511b808e271a889c3e10a35443e6718451161d44366328c9719323154b978c72a217069c0f15105812a0402881d0d1069e2daa87fcbdd17da2f6cb978beaa1f7565c11d4b5d869a0d045ae50f997be2f5c5ee8be111122f9a87acb3d0d36118a85ad0b5047543ce04189509577179455d4dc5874611023b7c7b10edd25ee4bd96130a4e340a2e2c2290b8a49446e24b338892115c59950b589d22c42855ceb920fe08ea502ca0519ae14e46704a058a6e14f467a427b84f628124d4c9a90771125e85a90ab092e3caa439c1fd10e60652877d75d05b943b61199002a1d73ed473c823720051f7e3ef8e7e85833eec7e782c1203d379e1cc8de6a093027c6f3503fa07e4122874c5270a7a35e2873c829027923f63d988fc943f138c50f4bc3a8ae2f0a242c4e3090937fe0508dfe81fb03f4941427d8c0609f24e1c21513851d863d8876093d308444f44dad8ea636b259ac18b16690a4e3cd829288f3160c23c48f1840a4c721adc36511e1009e1ad802694d71e9c5354735808e1cd247ec45311f924fe04d893ea1cb0d9497b472b8f7a1caa4abc95729e5438e315862d103928b673588c088c7118c22d8a2ca1c3193486fca5d21bb0e6c84b4bbdab6a5542566cbbd08b62b345de50d594ba0e82869c34d06a23262868c351069a2fb2867c34317b9432e62a8b9106a633d2701cc5f0a822dba0f4c1e91c05431e09795610a5a0a9a862c0b315ed43060598bdea15b42b41dd48c19182041a719ce331d8109b6136845708aa2bf25fbcb5b17b20d1c5fb50bf9cba59945ec413785560aa409b9280a17b02c46285043816a2b1a13ec27d2b9940d681a90428dc737ccab0816f064d05de2c586e302ed272e85e90bf13963c1a85fc2c1057e3c6285ecfad1f820b147825081810a261a83fcfb5200e0b047e44d439a863dda82ed05d18220d0c5b54eb9a0fe420437d86fd226926464c883c088e73ae423950bb82660a9a788cfcd2bbe3c4285cd54d09b141b68369672a16735ac857d01109163c62324c3990c9210fa7a6c4e919b13d1e7a684a9091e3d1a856d1772cc93a4e8bb8e929d3b122c25190ae83d33a740f450a79e1a3ff424b90069e973d3489084971e953d367a69123092244c27abcf57228e125c89c50a3a24a44ac247911e8a2b133c2668514a13b38445864139827200c284bc93508893cf642c8f3c94bb00c449a8a5ca12b3f240e48eae97870074a47887896cb2d945e1508f9cc6482a437c86f26951a1e1538687067942362748cf89d3b071c0e48e9ca097412c71c4e0b8da213a40b484c71c160dba798cf3100613e9e3c8932a9a4b116c2288d24974f2b1c22d8b94967f2cfc5e14abb87320eea1a2cabb17aa0d145d34a81840e15c2511cc3b0a822da2510ca230a76288251acfa71fa20aec8114981930215a21cec39d14691c0e3dc870294b348fc1fd8a5902bd10de21b8a80a11700e401f8e5ea113351c2748d40a10f18143614d3d89964b9250bca171a79420e0fc81de86670bbc178833324c202fa82ec35120b941c61628f14a0db3e3c15d8f831ec608d47d350699fa23f3437b8fd4a0c70ae4786505d868a2d7237ac45b0de9384659e869d27ed378e7088de2a0af1ee43da87bb1b1124d607c8934a0ab3d146f98e08a0a704cc2b04acd889e2b3236ad5e51a361b546c1485b97f633b46568cf110b63312813c55d297e409a828c487093e4042825d00909264062813c18d03bd38267048fc89cdb3e9c7b182351cd92ffe0ec80be95034a8c2858a812095216e3db86b286ab216c1aa44a586c60da486a449b894a126c6da44a5894a409a296c68727f90cce05f83331ca10e763d1839c88e72fd45fc8bf717fa2ffc2968472a09b3aa40848fc8a09710dc949504999ea14a4677504399de149c66b503f8a4a14e468150358a6e149466d449b9eaa126424d8fe4894b129424c849b2139129685a84a5212940ae0b884dd1ea71e6c7a9501da9de590c80e5027a16242dc24f9096a03b0ce419b86852b25)) (q (ReplayFast.packedGroup 6 0x1dec3bc926080fb1c4c3928a09066a224200ac4f5043a06340c0802f008e00541d781170512040c14183fb166a01d423487ed21425c7c0dc952107d223ac27883a92526166c3f283e1009e58ac943832d211e592c1188ea500fa479c5598e851cf6124c7b6407d8b9e0a240818fc3233201f47b687691706329cb6a8c8e846340147ec86911cf108760178015075e045c10e84f50506173c27182890fda06e41d483e105ba06440b88a292d4a280c11843e18b5248ba118c19102e25a947238289020608c442d823a84635b2ca6f916b1e15087601780150b9e045c27182890e4e13c41d787ed145206e418d83150506280c408823b1c8e216a0dcc2890fda16ac08f93ae80fb167455991e7260e096c7c04015802a00bc08b80a70512040c03e86b707760a0c6a19207037204fc023818107f62cd44ff84692a420fa40cd801d06be2a3c3d7804f039a3a941f08b3f043a2d5cb4191f0843b2acc12d954f1f0106e600a96a503224aac0b581b906be0b7416a87990cfe2a720dcc015255601f401782831a8613d42718289003a0d7c9478a750f321b0419e89cb1c2903ce2398bfa81230844036803080fb005427884f5005e045c27194d301e60a0c1af928f0f3201f410e818102ae2cd44ff8469083a024428c847f05fa0b5a048c2890372293411890eb0fbe2884048940d06163a52118cb652f4e3a5a10ec2dd05aa16bc709407d86be1e64947801d00920a241fd86c1255601f44e58a75067a3ddc70a411faa421af2048c0910a7215045ce40919a22113c68e407d842201242068a75187d00560c3802f08d2045c2bb818d060a13c427a8289002a1a3417e80910d6e0eec1c4831b062a0a0c1ae83f722ee450c819807d01be42b48918f270cba047c11d8c5516de316c62685db2a05047e3af811f0c0a1de4215833b08723f5cb8c90cd155d047e7fb84052e32376c78f91ba81bf2fdc5ae90cf16ad01f68198289020659cc03e83e9043a06e43a7924b06761444314823117b2300445e8b5a80fb59cc35b80df023e08ec5fa8bfd17b201f470543e18d6e0a24081967301be5a0c559807d2a9e426206fd091244a3a2a048c02f002a13d4a2585af06360074360839101be492a00ac02f022e15dc0c3818d09e213d4271801506360eec1c48305022e0a2418a91770122033c85d881104760f845fb966522463c9c62b8c4d18b6196470543e190223f24b398a9b17b2457c60040cfa9de3d92048c3bb062a45dc0cd80a70f0a024411d87b9019e3af4891916318bd033eb398b5b2f1236da048c3bb062a45dc1ae828308d2045c4088f5f01222d247cc813321a607340678ff716c500560c3802f08d2045c2bb818d09e213d4a6983a3009203cc6498a6307d20c6c3c28289062a0a0c1ae8b49102208ec1f08227004629ec2168ebd0af240fc7018c251ea2176c8018ab1002915e64128854885b0a247e48e051e0e33cc7e743e190221e1400e962b10b200c481f81af1fee2fdc7e743cfa07e3f3a118cfc9023e3cec7e9411f8d6e376c9128e70812311a414488111f9e440c7cc8133039a033a00ace992202015c82c910120d6446474c8f5d041a0d9409085ff012210b401b801511020f3a079d4d31b8901f65598f6700fa48942db87eb21fa426a067c585019e25ba017c11b01e60a242c7802f2b9a09f43038579214100be919811b01e2163c1d4867b2c8e06441d785cf01e603bc9b5828909ea13c43f690a11cca5c7c94988190fca4ebc1f08a87005e0f8c08f402f8a460a2408183e9120e2a2c09782ab143a16740178e6910aa40dc18686a31f8100be118802e951709648ad8854950f4e2c2ab43e188520f8428d81d5147a25bc5d7402f805e5a6c2d49224920f0a2408189071ed9206672e966d1cd1163e33d96470322046c07980f101de48cc9b5858f0426573412788950fca16242c0859109ea13c4b0f86c31b5a4c2c7b284248b1f046c07980f101de19ecb23819124660a2408184f509e220641dd961f0d6e350c972857f0b12163c50e87e51dce3974017969b1516075240cc67b09ea13c408d80f301e203bcb23819126d6012c4e18f25103215fc5434f25823603bcb2380f103223c9400e87e4950f295c40c8589150d3c9608d80ef2c8e0644078804b138648cc1448f7705f60964773cbe316ae2fac5f28bd92d0622ec1038ee69d0f097c7434f0f84be39c2752ce8323ce3f8a206d6a5255610323efc7df1f753a5e5f68be316ae2f944e78be68a2f145c1f24bafa08a3a940174231ad164114017969b1e4a08c48f34a7b945257ec52f4907805e5a6c48380571d2d0e462bf839094231d3cacf46058d82181436187790afe193c508467b863619ea50cc0a102660cbc50c467b86ba0a245d7867b06421b043bc8a7b0506046c91980f1210e2ce25d7c67b05060c540c38f0f175e158a7b2d76b0ab13c3e33d835d05060c8418a818d051248cc291825910aa20447b28bafaed63c3a42ad17b0dd708ec5b78c5b187a2f642ed97ee8cf70d7414183210dd61b043c1875115421bac19086c106ba0a0c3c1867b0d8616bc3a8874f062a451414488548dd70a0c18a8ffb06ba0a0c1908315175e046cae6827d0b121644303810709e21baa5d7c18d24662eba765ce5d23012ebe8a8828902061e1412c91812d0628f41f48429075e3fdcb39865d09fe) (q (ReplayFast.packedGroup 6 0x4ccc6e144658c8219348ec872881871d4c10485d5249a03a43dc86292b7a4dcc4618887086a0e2402b95bd118e22a404780350f4e25d44b8961b16f62de436787af018611943f7475389d62de22eac0e90c521e9c3fb87fb110e232421a95bd071213a4b0d8b7a888f111c2ea82a516fe116c394c04f158917563be8b75082e17541d183af2dea2b1422d8ee916fd17565bc804f158a116c5bf96bb170213ac80944478baa10fc56283890412116c5bf8397054a2dec1d183a7074a2de42a284e5170600b446388a90da647b45b842a585123be4320877d16ea25cc1528b790e52148c292802f16fa44f4223472989ea2e042788b7b0d9e1ee45bc84e30c820a24562820916ea5a7c46388c3121a22dc394854517064ef41828753238a5e740fe80f90756064462e84228ea70f0c1e98b7d0e764fc2394c4e30b9e1c1c38cc3052fd50a963208289158a08243be8b750ea61c642e785ef17021f341d69461087e0f0c1e983d5054a2df238cccfb076e0e5c3e38e3a854b19041448ac5041225cc2e785ef0bca17ac5c0859b0f9a02141d690970fce11143948b7b2b9a13a4152969f16e61c6446147cd8f720ee40cb8397060a2dec27496008ea7190414489730a461084b6f8c5d27124df455d83c122ea5bdc2f5940d07aa166c3df841113411086291864112e61f341e9842119d219241c187528f9b2df42928b788f5f013c56282090f5e2dfc3e387cd17060d7c182831516e255bc5bc47af809e1ebc5c187cd96ae54845b7830d0efa4a3c18a8b710da253ac5bc47af958a14f43da877d041215bc46488f70c2a2d5c32d970917011df622a845716fe0a24562476d8f7656c23aec9a907811cce32381068e4f30f46ac8bd88e4b20544f540eb807a03ac9da4719916e4e0a389d0db21920fe486c46eba306043a09ad28d252604d40ca42f584261abc17a46e782b20554109803110523cda362c76d0c490bd612a82530b1a0c9a080c55303cd017602e8100827b07e409e422985ea08a235ece4f1ca51a4693e84268d1f154c3c2467b945a5d9a2fdc7b90bf5193e129824f0c0e4582323c60704a5181602a8f6e8bff17fc74f8e008bff3cac76881c5216117ee3dd8ca4899f10743c2449381322e5a23ecf471e9511cea029580887319644eb443785da280a0eac2ef22fe02fa07ad0c31aaa185c6a940f189f20fe46ec40ef81e203d455a975881a3133c51440cd86f61d74083407986ca015c03c409192b225e43be40878e360c4a027c01d009e021c00a8091018e034406689231e82200454980f10e69013e04380150122031c066804f003a07544a880ef0e65013e04380150122031c066804f05120ea427a81872e3e045c4d981a7105223acb15828302350246043809081df005407780f10ee24df2189c7ed275d075600a817f124d013e043804e82370c54114404f802a013c27a831302b605640aa81d509ea046c1909316862700544938192809f0054027815b02b2055418981d59c5a0752189c01d0c8d013e0278015124e0642027c015009e056c0bf815902aa02440eac7cd0e69024600a811b26d603bc0788db0809f00541448437019a03440638117009e21b42c185870b5e248c4a889e513660e8c3c28313035a119c16d881112f6381c800404f86360eec00a8437022e0f040c389e5018e03342bb81a7012206b4528847d064e03441828315050650e41dd801506e20e6c0278289020610e451e912303a910e635b90ad08723f645598f1328e510de00a9083023503ce249904a802b0a0c0438015032e03cc00a8289063610dc2d683a506ba0c54190801d0fda42842dd8da5275e3fbcb7a847303260f240fc81170b5209645e68f5b1bfe148c42a4473ac8e2a9ca20443781e600541dc85bf0b9e0a24902831506421fb44c88fef08e605fc21b81170e6910de144801501e6173c2df9205062a0c843f68fef08e642841ae92330236193c97682590bf628f47b684290a4610dc42a8e3920a2447a2fdce091ffe1bacb498c5488e74df4239442d82d6369a079c08701e50bee5dc82d884630bec37392de81e700540cb831b002a0f0421694d300920efc18a8321050645dc00e811707f6509c0c9926502d62a9c118868710da0cdc2bf85830b5e2f2c51488111c9203cc4d68cf6885b00541e082892466046cb23936b06360c54190828306ba295c21685a922e217ec12c968309fe41b4b39915310a917ee70490be8b535734bb285628b1f405432c90168b0b3f1c1f78fd28af31cbcbbf86c48a2f537cad582352ada3e3a249d0511c7111cea138811145208ec4d68ed710b510e65ec8bdf17c62f6cb148bea885b4df47f7812f0b225734343440d9d223f62202c2f115210cfe95f8a768147028c28b9260802b021c00a4303a08a17ec119868e843b392c6b9407dab8e551462f402f8a7614e45c1401580fa06040178015022e0c0c55e8daf2c5627fc59a83a3050650e444a81b72a4258fa03ec4f1043a00bc00a809904260a2403e880100920a0c6c784f521420eea118cd8f13ea1644501407d805e005404c8e6b022e15dc03e8315050608c438c8d8e843b13c40178015022e0cfc0c8816d0506087219fc02f002a026473581170aee01f418a828306ba363c19f914a866b176c7054231813239ac141835d067e498210ec0991b1e2e5c2c48a4e8373) (ReplayFast.packedGroup 6 0x1994850421f859a084c4bc8317009e42ec10f828a99d345cc50586630fd9324e1c4962c991f05bc00f4c858d1a5daa626c11d189931e65a2845b1af5127e24f84a11e31319e4149740989b06ec12b4c3fae5e2f4261ec79b0f421e9c19e8f1c8183030488483f3225d25ce9f7889512e5309620c96ec980730fc9bb482d8b4e0fd441688cc97ef01c40cb4bf58b5a21b25e4c04f23852ebe13b9370973b3aec7ea825f20490ace15982bf1e052e5e6b385d50185092e223824a8e6709f4399401b882e006a39fc6a30da21c0a363c5a30d8d1bbe2fc86ee84071de43bd820282ef084439f864302ee35a2265c4cb28f52e0e78b825b1e012dce5b98fe297031f04137892a917324d4220408180aa22e437b928b046a02025bfc4e92d3d2df6b028544900b128c01b880494c719640848da8944f08d4a734491944e42da171ca6305c612a4248913a96f7415c2b74a27838e070c77d49ed93b647324d9c9ed1366271a03bd27d112a5c34513400b821200d43f587f500ee002c8ea4b798bd25c3493e470f809e1c3a4b2c7690b4a17e4b8c88e7048f46e442082468cdb0c944b242478cda091a5bbc4171bf12dd67648c1496e73e0412d8fc296db3c3401b8e789077557c41d497d96da25f25b8d2151096475a58bc6d118d128f672c8f0f1d051c16628835119090b2e06381d70e0a26ca164c2cb05920c1458b429b8b160a6c116493185da2eea00dcdc710da006400d8d8a889328f41448448813f027c49a83e2900b048433688049213048c162893123351a2609d82ed0d12242200ac17108d200525b7c7690ae92bd606889e4920f013c06d42938f4e0a4a117c591045d14c600e8906829b14c40a646e382b61b8a012c02515e92db629b90e88baf013c2eb42f18f4e0bc25aec0652db909ee032827a96af013caa34b49803a1efc6b84b418562415259ac71b1ac51bbe2d386ee94e7084c79945998206355a23cc5af14e508be2cc8478802b00541174af5802e4372569c3491b012b167778b409587007479a44d583fa1352280c73b0a52140255ed6ff18060f547a985eb156d2aee0278ada956b499c3208d4e956307c48884aa78e16094a54ecc6b09d2319a54bcbd917ca2fac3678adb17d62f7c4128be28ebb509c3ae4a938096461a548cac30186430456d43df87ca41241ef4a8f847e0d1c9e24a8ba26a108a543c0c3005e150464c4a7d89d62f223ffc1130ffe462253dc3ad27dd1d162c58744806700cc06a915094eb400c2d18fd8873306b41e9893707322902531c2e31ead03ae1be886b100e03ac008814a94bb0ebc0cb438f8b6a46b446f838f09d21772529c5ad16c1293e14283152859293602096ec9477079c0614a2d83fa0bfc5294a21846e2876558902094130c948144a0183ba1e123a9c35f2fd61e743a9476b8ed641d4837876720e5054609081c7094e00fc0a89253070127ae27b964293af05d423f4991832a06644c897dc9353368c53e81de934300740ef9115210249924c3c01d03c6079c9328097034e01044c34993803a378c86f8de89323013c00e80411e5a551a224cc7908ae112457a497b8aa652524bcc09d04fa191c0fd480f803a0a7c40749758356431c19b4973887e09f4220497183565e6c20d92f292df2b4c7d7435b8cd60d6a199c37b066525469808fbc925308540528a3a924f272c11d492385122fa2483c1b3250123ae116858b0d6122f655682d684531e843cd820304510bc63cd82f113092206bf5828a880749bc83e840290b7013c54b485583fa446c4e3804126f9209622b94ea89b33d4c26c48199d9e0a2a3a1c4ab0e8520560e180c285870b0c4c948138376549209cc0610422010408c81890306276c8738139017d1fbe027815519bd1f9e0278f288fcb013c1454439821210e23e6c03f007a3a823d7cbff0f091c963cd95128d73007439243cd8ef61de435c83cd0be11e063bd8779082224a23bec01d0036008ca4a89448ea71eac145473181a202fa36dd4310f024a8a2ffc71f286517568628c7a89334b0c7dd4447a93a1bf437d90228393072406143338666280a210c1e70bfe030a152c811135905360d192cc81872de40278ac501860a9422d8b7e8187013c5628209029a138c27584e517022dec36e971302e2497c1c48b7701d2030c5c1802f2c7618bc5bf832129d1030e36e80c312e61ef44098106829b013c562820908422dfc0a68b83224a231c461884d242a111c24c804f158a2db45b88b5704321b6c5bb8cfb044e40f427884f516f62e041859412893310841428b7e888f10845bf836f8f8e0dba0a6c42116fe1efc0a6836f862a0d7a0a6d52116e22d5c2108b7f0f7e013c56280c316de0c1cb848b812b7a231c486814d06dd1086210875f2e122e040278ac50412566c46488f712ea25c45ab865b0bb641dc6ce87af2a4218ac31685a523a21a4c5b7442197065c245c0804f158a2d5c2ed8d9d0d362de2152c289018625cc3be82a51df22dd41c2844719f6297466f842088cb19b40908a0081871e9c24c8b7f01862e041908946818711940278ef916ee030c56244998ca212642328b77009e2b1422980c381d208242ea80c3022112665bf873109322de2398cb810f3a1e9c27a872986421cc224cc04f158a173c31487a70412116ca80907709ca12645bd961b074a3f62227c7bb089e)))) (q (q (ReplayFast.packedGroup 6 0x10c0c5818902fa007426e8735092e20a404a81e489bb06240be806109ba1c8c11882268e470184021818b03120074391827515451c8e021802902be062426e95212e120d7c3cd92df117a4a6a26ec0610086062c0c4817d003a04bc4e18723131a1c2c234952105365c241af879b0f32147c240856909ba1eb45e6901297130624027827511010fee021801d07f60faca9088590ab10a9627187e9285a4a6c2c582752646489c5c4831b086e0a925c4ca2909c61fa416e89ad140642bc15e47e982de1fa2040c23501012d3e1019732960b30ec605830918090ba617484828dd71bacade4995a24259da44dc0950dc51dc625590188ed7102c20090008e271dac62f467991361882105c9950a8214ac5a740c181821c4a0c0c8290cf101960c08469003a1f9c10580650ee12a966b886c089af1f6c26b8029049e04ca4d0c6ab1d2a25ee04c938886731d4419c8273020d23d65528f788843390c210483f93fe275402645e789a23b0a127c271049d0ab633f883f0d76179c15681a72a72077c4bd81e28bcf06ac9ea883f0d76160497685e71c4115860118560911f460c682483fae1250cc947483b822e20fa325c265050e192a3edc2732c151f0e0bf817d0302065a25fc17f097d1df69e1889085eb1c2c17a41cf839e353a3a4c9c31b651d06afc8c508e6b05644e2427f84fe2f02395c3b328911ca622d865a8dcf5a940b78041138d0d660b48359118e230c45487db27362462371c17f0e691a860d68f388d270ccc408459b8b5610442cd46458b460dfa311c119178517f601e85a72951150e41d8912892f0214041877113350fb66e88c5b19ba186c683429f8b561c6c2f841e1864e3942086cf071d3a125a00bc29f03c2005c0ad815502b2515408693052c0a1c94027801d07620e9c0c4872b212e1514128ca172155043698585830b0204340ac815527c24f54371809d05e90436985858325464c1439297150b020764a2a815902aa056c291801d1be604346d0819702fe02fc2c6893504a209645e68f5b226104360c6928e802f07842a183ed09ea0ec427883a32106077c97986451b8a005ca90810d1e8a08ec71f8c59189e488c62b410d809e2b8c22485931529005e1d89197002e548449e830525e6013c99e8391135209642248a970b2604321f6c3ed008a020c421454387660ebc1f6d26503bd0a7e14f804b03cd0b9e02781550ef90a7e0f091970f090786027801d0aaa07841d88083010a0e9c1d9882910da25148cb86230afe160c0aa829f031224d43a08481013a1cbca5582e708920c0c57142e79cba2f3485141e183c217f40aa81592616160417a80210352027409386e7032d07862aa83ed05ce0784b5583a30c890b9e1f6930b0b023bd48b489ff05ce02fa1f6c55524fe15540f28555009e069c2fe815b26164c142c182591fda12041f68db518a2316462f8c4f15de150c10484572eaa365c62b45fd8aaa079a2f7c017004243ca2a1c5432b8e453488b83fd1df513f60278193010602144e38842857b0af42e695ab1a2e5a321c5c1df03522682173c17f032d094e3f282530f8617bc27a8ab70e51094e0278b0504121f9462187c7009e2c14129845708a232e465d864104360c6c173838b0a8a353c4f8438b863632b465f8cc107ee27f2173ccad0fca1f1c1a7834d068233045c48cb50a8a154c1c58d4f2569094e3f28c430f8e32fc129807105ce47b40cb831b195a3ffc7e484e9069e0d341a08cbd19822e2465a8171284e05549ea832727c2261430195cc85cf094c0388cbf0f722fbc17384e309e215c465e88c72aae21342e78235282632cc18a90ea84a70b9c7da8315063632b473c818920c63d1433f82ab0d824cf40148253026d0b9e182821bafd61f920b1c6d106b2176c22d82090f6e18bc1638dc314c2366c8e0803511ea23ec039884d121a223c0b187011b2637243508693011e13f42fe821b0fae0b9c3a44999931a223223bc03108ee26626c5ccf1125a35ea6c0c61726550c4e18986631af30c4c6b8c7bf1a9d123eb0d8bcc80ef01dc12c42e3891e0b8cb3f8f18891f0b8c7ab8f19091e3d3a6b6cd6d1f6935566aa8ea692df25bc7f04d6da1da3dba6acd1cd012a025c4ea4d57a04208cc7bc4d559d6e08cc7514d4395962ea42298bb09a3b3adcb478fd09a234f2c94e843f1a26387a5bac25917792cfe13b907894f32b2c5d98ef11751255e1d1841e85a30b4443f4033809e0264442958f006515a64ab852b0a7615046bc4033910a5c24877809914f215a444297092932094c6d18aad0b3a16ac0278099271200ccb13804f2a1e0b5414c822d1eee0fa459f8b750836110cb0f4b759f763f7c1be901b1cfe51b47ba4a798ad22214b8494991b46026406982f5053a0b522b4c569110b5c243604569ae12013c109809901b625ac3b880d9008229e42719393255646c4027949528f6026406c8049010a35b406d80a70ad216ac8774569a556013c6d797eb1eee1db435e8de306be078c3cc8523297a0f0c7f18b7508262214464856899f7150410393a924225d12348cda30d2133ce0588b9099d304dc8194979803246da391c04310fd087e234884283f725e40fd897904e6087a0fdc723059a07ec78e8751059a04bc1788a0b1e3a44ac0664979859a04bc178897906ba33a24bcc2ef03aa1c2c97682710e66) (ReplayFast.packedGroup 6 0x20447888f4502ea275c5a5810d18f24fec22b85652f3a351c20b8fce823f047c1d383b10766094455b894726960bfc2d786c30d8219fc2a2817705350bfe4fc823b179a1d8a128c083074e0ec402783b3008a0074b8486830d2609441c18717267a0e44361871525365d3433f82fe8e2f27e49fb90aa84a3465c128469381060e9c1d883b3008a4fbc3498c028d072f3c3418693232e378c8554693803a518401886af251e1b040ca89f90bd1047eb84811e8d072f3c6f48fc8823f01141d983b1074e1a0c8cb8083009e047c7e48bcf0b5e007414d8de928c2328c94790ee85372f3c55b934b1571047e02283b307620e9c34185af01060a6c08f4685809e2b3484984628d07020c00e89f90e5e0b742f48ca3131a22e46468beb213e2f3c76e8bcc8c7727e439789268c6b0f543e8461d8ece12a467a45e982ae04bca4545d7831e2f3a2cec7170ef6511a15acf071f5a0ad47cb42039fa244fc810405384062ab2028c05100a64e5a264d4cf099219122c3cac716322c24ae384ee8367020c04281b28b0b06341df455584761e1c62f452d816602d4061449181624e5a240c0152086030a233c6c12b8e3c6216cd5af05b208ea1adc35b10e111961d393ef0fc910e6027851287db00d42cf8438878b00fcab34371a36a5b5a04ac4911e3101960249197075e0e8c4838065009e063c04a80dd078a07f4952930b140215fc2c091f708820bcc1b843c58092013c4e3437185965994063900085972b8c4be8ff680cb241c02483b1232e58f403242ab854e14b4155406581ba025402483a3288216042c391f7120e0dc423283c500ca06348ad406583ae431c0c68c3d0596019494443c594020f141f64465a5da175a1e2d03f2f4e0f1414484671c0d0f16330979d08910dc648380952882160c06e8049078a1204014802306e203621e2c095288216048fb80dd120e279c6e284651e8a11f466b8cef19c640d41e2910688cb0254a20858123ee037448389e71b8a1e1495285870b0601241d1846503c620a40378105207e5e9c224446593ce4a940f0881087db40d480040dd812a03742ab437785621a4c4e540dd812a2d842c091f70092465c1d783a301ba155455f9605087e0bbe0278a16822f16144ee8f6081bb01241778049012a465c8c58b61009e551c0ee8f4516da076c0dd859d13ca2bd42aa875f2502045c7288f0d200e429c2324095809e025402480dd05df07f44d9411785ba0b6c09982ef055d037628980952316241c57a80492a8e53bc2a881dd232e0ebc6e294bb0f3255dc50b8b4101ba0b6c1bb86b081bb0fb480240c7af06306a04ac0dd035a01241d194410b06161c063851301b225ac5e380950e61031e0d68117018e1cc49508de522250376024965301b60374b0a94d3022e025c28f8bc70d0a1cc2232c82108ca41822ecc2c51e2d174e82b85708b930ac449d45c581fe0a2a2bcc3af07660c6c0cb454394d61e2a289c049184913ce731822c89bb295c0d685c487cb08243ff43cba87a524a1c7c3b314b90dbe1c7887a86b717dc43e91ab079614a430e4299809e09bc4404239831a204210cc03d00723962077c4190092026c03685cb0422534c06c883b01de27a20b1c7790ef6041a08dc1a1047e2572084c79104d100560b18289043215e437687c70472173c00a926714f100562bc8b5f047217642e985cf02c60a145c3828901b60864565811b002a2eb4367898900e608d40848b9b02d2504c2a1884f109618ec31a88ab12162464369835b1ac9042603883151d4e0424875423982c60a145c385790f7208645af8015175a1acc1b78b9a843300542798bac82c700545d6857902c615e43768b5f1bbe2ec408d8015175a1b3c53b89111196013c14c8aca82c7139c5d5411b8e3200545d68579009e2b2c5af830d171a54845da84e90472030a00acb5f02c64b742788219002a0a148f6965b01862e1c08d84dc82c7013c56585790dda26244c58bb102e213c410c8b5f23da596c0c98ddf17360c1418d91bf171a2e1c0b18ba9072e03fc5ac94ab236203dc5498513077a42841f24579ae122eca279c4e517550a662748d0484732ec422d8d05119223dc72b97091bbe2d7a10ccb5f010613c496e801500ce2ecc11c8285170e482c2bc978b17360c2c10c9657206108e60338bb30106021427892dd009e00740b88239241640e476e87cf0fd20c545369695075a22348d3858d1a863ae4a9c82990d0508e65d8806717662d7c038978b173613cc1858b8716e20864413823889e717a45d8806717662d7c0278acb00e20c2c2e4891680cf0c8427980668bd3013c5658083010a007407080e923622ea442c839720e117265d98b5f009e2b2c041808500e213c400e82090b922ec46ef8a6117520e5cb4a8edd173646fc5c380ff16b23b048d888590bd11726278801516be4b741429377170e15e4b8e8b9b043240c42b2902e8af30a145c380c316be0c5426ecb9b04320fee7518f6704be3de215ed08909d613946a642a584663dea00fc01f00c21fa4991929b054a548416e8aad0f8a100a152c01f032a07f43f492272536162c51485c90afe07dc9918a030af20e4413783fb135a0a946b582bc87f715fc2c585790722173411d928f066e27e47338dd2803f018426e801f17120fea00fc061031606240be804f003a007c44044dd80c2)) (q (ReplayFast.packedGroup 6 0x30641428641004e22540e791c52dbe07e4bb3402781f630dc05e8c3b01162da41448aeb17d602c49d98c1f0f8e115c60c828517e619041a987b51446274c5328c3503463664a078027101222dc11f95950eaa4f0425c8c2e823703ec61b80bd1876022c5b4828915d62fac05893b3183e1f1c22b8c19050a19044e9837b0236073c11fc64124ce18ec3ac8a7e839f22544b98cd124cd046e07d8c37017a30ec0458b6905122bac5f580b12766307c32087c706f60a144e996df0236124c6c788950e6616041af9267223a101208dc08b01f630dc14480bd18762da45758beb01624ecc60f86412dbe4e24770828517e60d4c3da8a2329de30d40d1940f004e138c0b0819281f702f461d808b16d22fac9fa804f14e102f65f5808b16d2203c05e40eda64e4faa05ec0bd186e022c5b4804f15d603ec91b40bd81162da45f580fb01da30d41448aeb017a306422b8beb01162da429f87fd107a215ca90828517e6039c08d8c0f0ab6257a076c28915d602f460c845717d6022c5b4853f0162068c07688f101ce2062076c08b16d203ec5f540bd85122bac0458b6917d602c405e8c1f27d61fe490780ed186a395407dc34d2ff103b63df874f0a9a1e0a05ecbeb050a2fcc3df92670c820a24575808b16d202c44e9913d0bd6041cb9b8c35023e2a3c6078d29039e1ad43c0832d07aa4474094408b809e03ec61d87c101da30645f5808b186e186422a89d115d6480410480b5047e30d499590f7166e4ca43c8862d0c56230c46288c9116e220c3fd841508263ac493c85a300720f1c0f880e511ba02f428240fb97d603ec1a7823b06362fac07d8349181e03b460c853d0c36022c1af879927fa013c11e8c3717d62bac05a93b881f703b460c853d011630dc5f5804f195e2baa076c0ed009e29c407d40ed81da03ee61b808b81165faa076c04f01da30ec2a993cb251e1f043288beb0516480461a80fb035206ac25f853709ae1eb229bc27304aa1d3408344bfa40230d4145855317d6075c349826f09ae5e9a07dc9d303c6049c07d84be81db2fac30b80ed17e60a0c57582090e4614dc61485392e62077c0ad823a8a6f2fac0d585368e4708245f5861713a6029c06980cb1e5a23f460f80ff13be02fc29bcc0f035a0d2496a8c3481db2fac30b9331181e1fc431880ed13c2029c291927e89af1494614423f8a6e30a2045c28915d6022c60c845704121f1c1428beb17e602d407393ab0fee1fec90a88c9051e30ec9008c350a4e15bc3c68269047a08fc9ea8c0e851f1ed499c408b851e0a141448aeb06360c54614895f186a1494045428f850a1f1c18d8315181e08ec604828f17d60d045f9823f05122bac26b8451183e1904b6786ad208d135e82d84d70e45022e5f58285104230ec3da82091852274c18d83150476571c4af834f186a1cec3b993371242022c4658d910ffd20863df855327860a149258beb15425e9a40cc28517e5203e29d8c288fff2af460f47f1809e2baa226c01501b611323f7c1970fa30ebc8754787877e1e1c6f18ee915c51e1e1d387870fa22adcb0d82bd0bc62cfc3e386668fa3285c1d38eac8f173ab450b4787871e1e1c1d8804514291e1e27a872f260a06623becbdf190631f42748cf68e6b079c76547318132589a0e7c7a1039e1c92391c23f209d1c6655490048e2f16bc2ff46938f824f2c94e81e713ce1df4140468b9f7212847824685ae1208ea341c0cb1336075c3f7880e8993168c264466baed645bc94a464387060eda31dc5e51ab91226331859a88e319ac24484b708e1086610c8e73006a3aaa1c3c98d19450dbe33e8a5480773aac01d8f0885ef4854429811a8537013c586427b966636e2128c6430c8256ea0e2c71b2e0905de640828915e504f6069804c80fb01f4aad411f803a44f4925410d827e148c0e28a3a81af0bb4086407f809e0a2c1ae926680bf10fc45c812f0d15004e027805f070604f406b83b1076601fc02f85af0e5e27e41c183a7009e047c12c8e3f12e6004a08fc07f023d045e095825880bf09ec754813d00be453c7e98251008a05dc1d3804f0536167c7e28fc913ba045c32c836e85370074956809903ae270c01889f504e201d213dcfc9014e09440bb807f074e0ec402783b3023e096435589730dfa0a6c55b94e904f6307c2288aea84f72f3c762827b04de36bc96f82f72d850a6e40c91c3179d09461d98fd082ef0ec47e6413d9e0e01fc1d383b1009e0ecc022801d2e120bfc2d7919704a23f240bb854d070e04f414d8fcb0c7619fc3618fcd0916118c3f885448c770ecc1d3804502ee0ec403f82ff0b5e0e1c5b09709232e09442a6829b1f96007409e8f071f92013c16a82b5221e122c721811e853716bc384964305a905de1d983b1074e01fc17f97090b5e094414d929d02ed04f63e884410cfa19fc09e429b808a0ecc03f970907620bfc14d83a71e0e3f242d78251279618ec4c386848c7716bc1289197003a1c2416a964308fe1d3c8b6878a85ff0b7431d429b8b5e3404128d0ef0d8105de9ba844480ff5c2418d807e821b020c113827513b206cc475407f83123c1c0c183a707620ecc08685af0e121b0403f943302ee367c707808b1f8a3e5c7e5848b2dc612dc44c85db1ade3d9c560854482ef04342d783a70762060c03f89ad1f9904360c483a70762013c1d990690476) (q (ReplayFast.packedGroup 6 0x37046348c75062a1b9c97942b786a20f2a0f4c52d016232020e7c237046a0baa07ac48101ea073a064c2b71f69028622187e4805f0064014815f06f6032401780a1014a02640f490010a4a14e45c99335173100be80e8735099e1c640178dd32149032600c802902be2e4462a81e901921cc438c437b803200a40af891b08fa33bc5c8852b2001022e861808a85eb11cc64c861518f506760ce809f0a460674bc181c10f820fa40f3893f018a019413e41c1835a067e04f81e2833b0fa459d402d8a460dec0ce819f17be153455d802d014e067c5ef845b1de62fa41e9979d0f8e499c1d292ee805b2fb45f1819f17be030c103804f15b6116c7798be907a65e741c4839717ca139401688c7118a22a4450920f0da65d145ed8bdd065a1d5c5ec845f12c1067e22b845512462b6a0cec37b0186081c0278adb033a15345ef8a9117c60bd40cf811103e2039cb018bd70f760a145f4419f8ff623244b39709004d06760278adb06f613dc06182071346269c2918bed0f6a4ea446188c511924854443920f11de1fec0e08bd906a2202c0a083cb17be2f8c48f86a5028e493c3c887390896562c0f8819f015a044c0ce8bd7079e4d845f043cf88664aa4b6b805710710676489819d04d10f2e3da8ab1277507065f180c317da4ea446388a9009e2b6c1bd855d06362694bf5970904362fa4013869b09d613bc6ce8bdd0b9e0cb40db94ef0f922f6c13891b1017e2f94b8586af0da6105c04281c086f72aec291855917c60dec5f49245118e2434b84802709d654849478bd9060a0c543518bdb0da2464a1bdc5590f7e2f8c0618207134a148c1bd8ef324ce19042e7869f02a6009c08386c924261a344f8437b818615645f18be70a460dec0618be305ea068c103952117b20a141e593d725a6202401388b700ce05345f243cbaa42037cb8487512ed6156c99e93d31c4257ca1bdc2070f121e3c3a3856f17ba231cbb5890d0d1a156ca9097091176009c275870285eb051ca908bd885e3150476d80b12e890aa600e86630cca0dec31d812928020aa2165d7152f660e9455b417f809e05fc7904181803a0602155c09f02e213c40ca427d813e261a10cc0650775031e16580c712ee3fdc87c40c7a246031cbd341dd9c5e13f20ecc42d009e26443a941d7803a075c0ad882903c5075e042831b033105e62749407257e2dfa0adc01d0bdd056619390ba82ab19fc35840bd9c1226b204fc15502b21f0c04f80bd064e163410d40bd8f8605540ac80bd017e163404f821a817b027c0ac801d1052086c1af879b017a089494440bd817a056cb8486c1013e5fac0d681d703b21f0c0aa815926aa456c11d903f03ba09643558179173a0bd437c90a1227e45220eec8bb0e2505e60d681d703b202f404f87c302b605540ac825905ea1644ba185c9079d02f6947809f862a02f404f81ab0cd5027e1ae80bd24020c541908189031a1f0c0ad815502b2027c09386e317fe1ebc0d4929d0db64f2cb5383911af211e493582f50c6e09644da930d0ef9027e18a815b26aa013c1ae80bd24020c840c4818d02aa056400e81f90b1a24d452b87e5013e07745009105253a003c6bc84790779027e328809d126a16340fc81bb03ca096429185532262112487c8179267a0e44982809f0432122479384ff0cba1adc1f883ca82f32a340a9906c817b0d7418a8321031206343e1815b02aa056409f804f0d8205e40fc858d14ae0bc48ab827d055609644ba807d017a3f5475d849b1f063e4c80389252049126e6278727141109f60fc827d130a162a178c58d03f2295c00e893522ba226c882800f093625d41b082f10cf5126e88d943926aa126cbd394391cce159438c449b8d82007403e90ff221a3f542aa8f55093641b45e683830a26150a0bcc32102b61b041ae8315031a1f0c0aa81270dc60c9c5ff81ad26aa05e476284dd04b209dc4bb807d0bbe36d48a387cf135905e609381ad0f862ffc0ad86e306421b040bc825912ee01f480f417983121f0c0ac801d138a01bc18a812703520d74190815505ea39ac2c8860702f23b0a3aac3650b4234ea15dc2bb12c90f5e1eb84228e9b1004a73425f84be20521cfc6f9200d0436053810c81bb107406e43398f820ce20bcc179073d1c2601c8a268dcb056c4b844bf809e2152051c6010145093e2bf84be845f1b84117403b8dca00ea04ec09d049d1a062d78708851307e48b241fd83f22862068c1fd01a10096011802484a30a2412844d58d021352399c72f21551c8e1bd8a668c3700fc8f943998a9e0e622d4c5a311d1162e2d480be8a6f447c3b145158f4e42e2282ca6920a5135e6ab8fbe846305bc11844bf8b16379a25cc515145508461088f42896712cc87042a5854a1014255896e8933070c6aa449380ba02fa209c56909310a967e082a5204510167828f1504663bfa116c2110b1608b42c8867f15090f1e35882da85ef25447df423f81622cb430b8b30839f42f458540f581ea120207dc52d15fe02e456b40f58a5a02e457740bd9f564d5478c408b81ea320a013cbeb011602f45118c3b16d203ec61b828915d6009c08dc95b275207c44a988c4804f02f461d808b16d203ec61b828915d62fac058835314460a145f980e7004e303cad082f71011009e08d80fb186e02f461d808b16d20a245758beb01624ecc60f87c708ae) (ReplayFast.packedGroup 6 0xeb41d9804f00e2173c0c483e52b5e05d45dc8d45079e2caa1f2ccdd079e2c2a073c0e707c90f3e074862f07c90b6604283b5075a0ecc02785cf01060f3c014844b132e335c76b90d713ae13acb8482d88897027c4dd43cf803a125c00a83cf0192270c4cb43cf97f233745858cd72daa47ec66a93ef19550f367ff82f1809e0b261d6878a854f106421f42679d7a3104868423d813e250a0f1c2a70d59024e61381e3186614940278ae904125c24013892f09d6231c486809318724a3ca908305062a300439f8c068127309c0498b6703c630cc292804f15d20824b848027125e23243fd88c511de02a43b6875f0e761a6cb5e8933114e1af41a497b91802303460e831b0dca110c10d41e3809e2ba40498b670412027c61381ad03c630e429c87b5033e077c2a780a7182e378c14788c511065c2401380a909d626048bc8ad301c20f0c60691b12e15078e0d6855103c5024e613804f15d227344e48205047a30b4b84802709ce0b24606853b125e2314907809305e2099c60042c9ae12009c61383cd18021a8c0a3823d185a139c0278ae9040a06ec3b6853b125e05e446388c5061222844778c070962156c22f8461187230cc164891e879b08f46169709004e1b3c61384e7009e2ba410281bb2a4230e42a387b10d3624bc4e79213118e30cc2e788a9065a301c4a4970b0da6157420b83d30712112c60e42c9836e1d6c28e87570f2215741e183d326e6307211ec04f15d20814613853b047a30e41648c01079e019c013876d125e1a8c463890d0f82156c1af8c07060a558a164c23d04cf548461c423d8592300418d804f15d20b241e789c9040a27346e688c5241e0bc46068c01047a117c1af879b2e2908f6adc8c071b9a230c45b9215118e2284613853b009e2ba41029595186606dcb8491b1004e53bc07083cd0d361b4411e82710f224eec25684b124262fc44998efd007e099c0e1874d0e121baa1e7cc2709d6019c01342c98f6a309c29d8171009e2ba410283510592009cb89838924be30746f480e925524ea43c888c511de1a62164cc270d4a051c1a8853b009e2ba41028a31125e0c244638c0710921ba416443cd81c253bc11e827104d22fc208dc54102350dee0d0978885d718bc3dd9372856f16ac04383cd02250a9e1538251217508c64ed9388845f027c0c941e98c0e25b20b3c04f0b322d2a0b2ce431b46399a0afc2312859053604f817d0086013c23480d482830e14117904082271c6c556829e821313c423f4103825e027c0af40a9815232540278afd0282326c10484e504da040c65395a9118622dc08480c3029a31d45218c9f0a9e044a0a6c109018632540278afd0412050464d84e50206329cad488c3116e231c45480a9177a09b4b848ca50d9e059464f854f26bd042664a804f15fa08240a08c9b09ca040c65395a901522ef413689fb13ee042464f83d3029a5c2c63a414d8f6a082431986388207013c0548bbd04da050408180c30212327c2a683d31a122844a6a867d12b1042664a804f01522ef457e845108ae082417581a30282326c230853b09ca259c3679223135e231c46183891152485445b93ef098a140c0a68c4903e624540844103809e02a45de826d0282326c64a84e515fa08241e793670fca154c64f93ef01fe11841c4855f135e44e427a8ca48153050464d8c950152030c272804f15fa5c2465286cf2b7a231c46188a9116e040c64081130a9e327c0b28553194d059623084e50a720902089d709194a027c64a81411936250c0cf8c75035a488c64f41038282326cb848ca50d9e013c57e8209013e32541f482b7194e040c9de92a5033e079c182819103525502054cc95009e2bf40a08c9b037602a40f48113194e040c4e78cfb193e252463a40a98152329c089c04f15fa081464a8141193614ec272856b118e2434a908c5b0ab64a3cb8486d5060a0dec65240a9809e2bf41028c950282326c4fd89f70a8e13949d488c7119222a448687fb2e123294367869b2bd6115490981f302ca059c7588113015a02a411b86cc88ab050464d8c95139e327c3da84e50a8e013c57e82050d9e1a6c90984c7098a13bc2e7838908be31d4a0e8757082e0f4c645844ba7464e521f8c5490ff90aae7698f6a8283325415580c30282019c65241418282548462d814707e214ec4b384eb0d46231c45084b108be5c521f8c1410d921ba436e8c69194a259c27588c7121a548462d830906f71a8c38142ab992a0504155855319020ade0278afd2a425c249478c5b194a0c1418a8b1710490aae0a087e5013e4a3c3e083150382067c34981a722ee258cbd94141994e050429c8c948283325465382ab07e2030c3da804f15fa082425a8067194a259c275869b118e230c462837b121a483c4778351123e0adc0a381410eee074c3c787910f261ce444f8761015a16a21bdcc5b060a013c57e89fb13ee3b6c63a95b918d2019c1bd8ca482831ed41048571118a23bc90788c711420d4448f82b7028e1a944b08141108e26dc39b8739113e11d42d3867887e3030c6538c9500ce13c465284eb2ba23ee418d8c5a8557013c57e820905560c141908315194a31a4ab78c94879f14e42928ca726ce327a081cca70aba52fc08182ebae123292081c09f0412040c1758c5b0636077c3738c692ade0dee1858be885d713ac04f826d1466))))) (q (q (q (ReplayFast.packedGroup 6 0xebc1d2841d054e589ca13802f14be0b8c887405f809e337c4c288110476007402f8abd14be26b47238253219633d46768cc515363f543b286b280bf013ca8791050eba12e472390cb221e3f22007c06f00ba0a143e3831b062a0c8400e800f031a48fc08c85e50bd6198c6a78a0b13e2017c1dc842908464bbc1d08559144a0f64815405f93e217ac027801d070a0e945498a5900be0b2c03b807e823301bc142831b009e3ba4978838514b1003e03783e900ba0a143e3831b062a0c84328800f023255dc33383bb077e308c31e8187154e096409e875f023e2df401687172cca59cc793865d09fe15cc12f88e711da46e400592731cc104f606186c100fa3c647ea81c31d75046602e87c706360c5419086631a9e27c408c83af0e46509c40889ad1c8601f480c41198cc60c8418d87c71a9e27c418a8285001e01bc02e83b908522a2c2788187144a156403e82a91e363f5411c8dd2801f017414287c706360c8400783a90cc6353c1d28a8b284e27c403fc07d179a4062007c7c71dd255dc33385c30c7a2f2c27883a31c760084555800e80df017414287c7062a027c03781df21064bcc0809115035a49940d484dd00fe0e8c1d4871080ff027c00e8f31070a04f2037c09f00ba294414287c706360c54190804f003a3cb423480d3032601fc03786670bca0ebc55292870bd60aa44f888110c9e28dc08c854f083611ecbce8e47221a443c38c4119813e00740cf89e7034e3cc2037c6630c8235a41dd818101ba279c037407f8f8e0ea477486671c7618f400781db035a5e144ab405d850a013c00e81890306020c042818f0232271410f84fd1086261c018805d0836094403f83ad087d0466027832106360a140c48183010a063c118811903721b043e381c50e560e9c3338ab70c7a2a9c12c807d091e40620e2c42908464bbc2ac851107b6124a0dcc6c10aba361c21081b9143e2e5c75a41b98d8221b480f858100fa2a9c12c4119809e08c4527818f0306062418d8315064206e402787c7050a020c042801d227a04643bf933d154e096429880c303c6071462a872709d63afa0e2d0631b3e13ac6ea41b9809e08c4042808303060a143e3831b062a0c8400e823b0372047c2a6913d0efe4cf455382590a6231ac0618c9715fe328463b82090fc106e6190831b0476009c0278231149e02140418183050a1f1c00e8d9507224cf42448aa70372096429881c4842b0d0c63b41c598ee0d0c06141b9809e59cc7e981890106021400989ed10863f0c754840f190611345974119a27a2ad43bf40d190f2581a02cc7c500b100164038005007e527c08c84a11f4606e44038005095600fca4f81191f56052408e8495059203447d083b528f6132c25a81c52e9600fc1b986b71ec63e747cd8fa907ea0ca48ef41c5807e419c816905f23be1f2c430924320c9034608e8fa10cfa51ecbba80d1099a3e94285850d031e275413f8a2d0afe16720dcc807000a00fca4f8119092a3e843f5803f100e527c1648005094212540a4800d023a04642558fab1f4a19f4a3d8fa3099a07140dc8e6d05b107164038005007e052408e84ab293e04647d584a105923e9433e97750a163e8c265947b099a07141b983ba838b071438d85ab16924aea0bdc2cf10e90466403817b027e001408c81091e2504660bd810902f604641f2803f100e052408e800d000a125416487eb0fba08545dd821b22ee39ec7db8fe90f3e403415b8285250d086e10d8f7705b1085616f8215043639ec7b894b32019086e15b85ab0bfe5faa10ac67f05f20bb473d8fb700f608dc80681b9856e07143bc838c82f7201c00284950942402408c83e5007e201c0a4811d00220014bba84f7094204fc506974b1fe639f480b85a707ea5b5c8de886111f104661f2803f100e052408e800d0022001425087f5106604fc1b981b90436283cba581191c860dcc7598ed927690466ba5947b042a010408c806100624b7404c920b04ca3fcc7c58e6711990466a3d811900825d2cbba84f7042a3fcc7b990150b6e08849a580632dca00c46e789db02f5088625a84d31fd6405c1ca83f506e1046608c83ad02ea4d3c167890126964dd44bd84d513c9086e08481b987ca00fc4038149023a0034002849509420b243ee90092016063c1da900d1f6e08cc0dc8f710442099410d4233876a40341198f7103732cfc12d96312a2e2d3c9bb970905f209bc36081b92501096e1da900d201e0f346d78fcb1f12096c2fc85a91ff90f96403800507ca1254255810920210f962508770879b403c2008ffc85e304644bd42d9807e01ec7408e7f1cf6168cba5947b099612d473a85b5072a1f2c43091552eb50b262538004857b003c21e83a081cf0af417880e70766013c526840c857b0ecc70e80e7809e0b2407385ab076a0eb400e82d92e12428443782bc85b30ed47ff40e7876a0f3416c80e7010a0eb402785cf07ca020c16c809f002a039c0ab8085075a013c00e85cf070e22e422a8b292daa2cb222ac2d9003a039c04283ad02ae0e1c45c83b32d26173c27284eb08aa366c6a597131aa5115669c97131a7d0f960ab801d00e2351459583cf010634dc1c388b885b3039c18d82dd01cf0eb402780710b9e0b641f2845527de06247a28cdd161632ac31880e688ab062466a83b5075a0eccad78175177234da1f2c2d9076a) (ReplayFast.packedGroup 6 0x2460c881c51afa027c4a18d2b01520d240cd804f16860824aee8d75282e14a44618853052a4e1a033c19b0282013c5a1818703365cd4695804f168602446ad80e900ce35ec0d08357043e081400e939711e23ac40b0852b0ff21fec6ba920f11921d3c0e595bd22da04fc27184e90326056c0eb8d6e80cf06841ab804f1686081400e81f500ce34546b780a902d21242048c0912e1235ea048d7351a56087c0cd86ed0f7206cc6ba874f10560f4c04885191ade2904454845f09d2324a0d9c04f16865d4c462920f1caa32520cdc04f1686115c011819b178a06cc0e2c55303c506ce0cd8bc5036633c40e2809f009e2d0c23197091af602a422b8023041235f40f7854f1aea1cec6c5834f266e07442748d2b1ade4bcc20d96fe8367027c0278b4308ae008c231801d26120c6c3ce81b3222a3cbc04290de83df35f40e2819b178a027c0278b432e1235ec05484570046250c695834903a233c418d81b303cd07466be873d009e2d0c104892d2e5e4cdc68a84e30fd107160cd8bc5009e2d0c22b80230a46078c6be8529038235d20cdd7090336148c2b285410a5635f40e28d74833702a40f797091af607440cd41ef86a60d3410d8d7c8337013c5a180b12b4234ac22b802308c608146bb8e5503de066c6ba875b04320f4c6b785210d9e2dfc274931883a3483c4628809116e013c5a1820508ae118c01197091af65a7c5bf84e31ade0e5cb7d82192dfe117c7188d74828302a4a908cf1069a0744011804f168602c42a68d751b32483c462880d0ff6068c29195ad021e050427180711af60c840cb41d18a4602a4a908cf1069a013c5a180b1040a115c0e881f102221fecb8488c92e5a35ea0e8c04f1686115c05480b1040a0744ad69111101a138c3dc87fb1af6043c1908bf68167013c5a180b30a7e3ad20c8c1911929087e1a1821baa4233c210cc04f1056118a0f1c01d013e1f940ee80d3033e54840d388290152250c6958cf10682279c349928f0f8209dc1128377126212bc68a41dd813e04020e2c04f1686115c01184631af6024441583d3148222a46b7964929a905063dc804f16860824ade856f2ea6138c291827d178902466bd87b9118e222c0278b43003a1d3c2a6916d038a0f0c1e983d91ab6118c07495fd086210cc27184e9071218a46b7934b02e24b740a0879b0122166c1de808303af021423b41c58a9a53543a78d7b0f72231c0278b43038a57f46ad882b1a120dbc4ac41c58a9a53546bd888b009e2d0c27184e91ade20ac6ad846301d207141c484d3086a18a468941c58a9a16540fb93cb09bd06e629e91848367013c5a180cb01a6029c00e8f2d0d062004b8484e300e2020c6bd89c50dd6171423141a98f6a14f429a41918046013c145826503221f049008d750a4e013c5a1845704124a3c18280b52e12027c18a8d7b1a2a1ee42b79185118e23240388a51115221343fd8d6f27d613a4aab941310461b4a0c8c19119e2013c5a18023016a35f4239834f04c620dc465820908ae0a3a0c8d52108e635f4b5b8d7b01263f4c1a48d2b065a0c6c68a830b1f7d061e0588c948303027c0c8417f859a3c720b6c09f1085056604f8a92827b083c7cf4129893e435a08fc09f02fd04660d989d8818f1044a2940958ebe119a017d24511921fec104802f046e366a03fc665091101de10c83be80df05c4117402f88a64932011c0232e12351a011c04f1656082460a86ed004613c46a0806f2a42335c186802f1bd63774aab402f805e01be01184e30dda01746a4804f165608246a28deb1bba174c4648e8f18f5008e376804f1656008c6a4805f050a35146f58ddd18f60bd408d9329002a148c04f894303ae1fa46908cd72e5e343202fc7e500bb1f1c007835e80473054a908cd7061a1bb40278b2b041231ec02e82851a8a37ac6ee95571a825abc69b8a611b360b1c0388523014e008c6b3405d809e0a2c017c00f251d008e04f96aa802f027c528400f850a1f1c18d831506420c14027805d001e005c06d896b292a027c5288227004600bc3318d4f130a297c408823b1c8e26b41298c5519ae141c587402f809e0c14190831b00ba003c00b80db013e2944142831512d6089c01187c71dd244141e081870aee3cfc0378327035a047c063402380ca510c024805f2a8e448c1464017802e027c00782850636013c011930b009616b47748a5880470c5400b809f0636003c02e87c7064206341e085e50bd6198c6a78ac314162a646c38db507fe3144ae48b9c802f003c02e87c706360c8400b804d005e17942f586631a9e2b0c01188431532361c1ff95c9012a0052011c017005e17943e3866306420c6c6a785eb1586003c14283150046056c0b6898509e2409c037881107fe0964628406f8ac604a4553405f979a33dc54b4017801e0a1418d8315009e017c0ee81df03ce38bc84192f3074606b42918159250a005c13d8e3f20c6222202fc00f00ba0a143e3831b062a0c8401786631a9e2fd41d789f11532006493294270e46361c21097670f5a2f32017c00f00ba0a143e3831b062a0c84182804f1dd255dc3338c230c7a18fc5e584f1030e2a9c12c84492cca2a5a007c05d050a1f1c18d831506420c14027806f001e05fca87802f1dd255dc3338b390c7e589c5e5818708d100be0278cdf0b9e198c6a7898513e2204411d86df00be)) (q (ReplayFast.packedGroup 6 0x176c35440d787d240141378df904523fc41fe8eaf0132088a05dd0050ed23e7c09e82bb1f0e09bcb788fe700ae16d43aa85f30bee04147f8946316ee37bc1919001085642541aa8392811b0e3c00e804b21d635b41d380610316027c76e8073011a0b440af916704ea09bc1f58aa3012e263472e9709179a0a5a046c061013e05f40c5804f167e085c038872f1d7217a484b80310e1611a472e8c8d01862bfc102924d0fee485499281d1189501ce0e58158800307bc13282871fb201cc04680bb04de09d47c38061074e0ec476e8fff0766400c7f385b51e1a3f2406b8fb50dfa03747fe84b7091649dc45688b50f96201c000839481bb37b47ff90030e6607d44d587bd0805035e03083a7008a0ec476e83b320063f9c2da836501ae27648028f9f10b2167c2fc8121064a206c235866905d23ff205dcfd903de01cc04683b31e1a35b47b780bb06360ecc6b69003074e3f9c0c78fff1ede3e7c4de8ffd064207d205dc08d07660c6c1d38fe7031e3ffc786817501761bb418c91e31ffa267424589b88177400c10981f5047616bc33f8ffd0bb6192c35f84b70a8a33e2046c3b3011a35b40c78fff011a3c3402283a71e8a418c2d7867f0c963f9c7b782b101761634b1881d50f5502ee7e4900504ca047409d81331ffa09c44ce848b1f0e1c6443b85f9100e20cc8d982430686052a046cf0d04ca0a1c7e49063057e035c7da407793b65492039cfd9043207bc7ec808d00ee3ff40398e79200a01fc8038fc90ed23d142d285ad050a5c241d785f10b763ffc2de822104623f72046c57900e501de039807f200a117c8038e7901ba3f22039ce7916da0994b32826f1f0e04b403982251ffa08cc802808d243e01dc1f4841d0832400476a8ff0811b56bca25900101de03c47f840739f0e08348028f0d1d5e3974122808d10621fcc1128ffd06d2048c3eb80730176070c7e4422585621e94831412dacca09bc7c3820d1cf240147868b6d04ca08cc0968eaf048a02344189259044a3ff4127823902421a247cf42398fe6496411c87d6849f59941b283671fce3fc490f801b1f3e2474a4f42399d5e01cc0a494c3123a006c7f84225a4b239e41b481230fae015c0008fe709160e8c7ff412d9f0e4014801859f044a107420c90011fe223348dc88e7127204b2112c049200659940328fff232e3f2473c8f0d200a167c5b6900701ba08943b48901044108ce137871881df1064077807684630d74460827106220752117c2ed0ac252da112c2df05da47cc7cf42198fa206620f7cfd903de08643f742239cee191c1ae810681bb3c342d28b6d1ffa24246de890520023ffc06e8eae84433c344028f9e843f0bb41ae8fda83df3f641d981ef02be086600787e482bf057c6b641ef843207bc10dc18f1ffd08660f78321063608620f7c3b303de35b210cc3b3200645f4109d0071e8a50ea0fac23b0d021bdc80341efa85a0ec43f4411984264bb408c825483c737249b2924483af1aac37e820283a3007c3d541cba7ba11fc16b41c5ad96127c2e641b384e623020cdce711cbe0b1474241918c1210ba0b4c6c3267a19f426c41538cc616ea03fd70900fe5484189407f803a01fa0a8c71d001e1fb418d93ae82831ee438092bf0add044e2c883d52239036e06d8e4281f300740248c6680ff16ac556949900fe17c2060cb831e0d02ce1e28f0880570ebc1d4804f00561c6c2d580c1056e0a7c08985bd083e10a404d80b281831c6c3318665154a54846b140b3803a02cc0a9838c816716ec850828b27de344c1f3402b805602cc38d9499155a007403f82b6816700ac947800f056d021e81d807a805700ac08985e50056007438d80b2805700ac00e8153279d00ae027802b075e1c6c2d587c1053e16ec07c83ff0b7a0304689809b1c3d00ae0a08087009e054401597eb01f31f0400e83a9053e285c12780f91a21054604397eb056d050638d81130bca0074059d49900fd021e0078113001e0a7c2de871b0fda42842d585bb003a00ac1d4804f142e10fc68983de80571c6c1da83a90b5600ac00e90050166169c0438b6d06fa21ac43287eb23560544b3585c1257601fc32885f30c42050438c41519cf23f9c6fa8f0c8283169c1be886b0fd6218440f81411b5e59ac7b780271cf23f9c4d8822282830c14947953e810f02cc802801d00561c6c1da83a90b564f6404387191c7e234404c80472ece0a0caa340878b4e16ac73c808711f2170495d886500fe19443e940b3875e3f62043d66b1cf23f9c7b78f9f11f216e4170938510c100ae8028fb5003a00ac0c682b7075e3f6404385a705620b3c78690011f9205447cf402b875e194433186650bca166c2f98fd90b4e06341da8b6d06fa21948d5802b0ebe2cd2048c311078d019e0338091178a013c5a18d7d0336046c64a406781222f14027819b00ce050401180db016502460488d7d038a0642048c04f168608240488523013e066c3da856f118623144648853116e23bc3fd81910152153c0b48d7525e61cec6958349034a4e0c3ba9387273e0f0c12e825327d6110c6ad4187813e0e2a0b4c1c51afa1ed40488523009e2d0c00e80a71e5a2794070819b1d1902460278b430412027c00e819112860714054819b1a5635f41a48091014e3cb4b84819f1af606b46ba94170a5223240e887fb19e2043c18d80712c81) (q (ReplayFast.packedGroup 6 0xf62294d26319d1149e14087e48a43116c4478eb08a3f116c054420b8dea082a28ec45b261e3412146ccf500ce2e449c7831881f703ec00a8c8301620a3228cc529195d0a1e1e183d3050e4ac42788284870347c40f88e8c8587002c7e141ef87564fba094d3ef078d049603f83ad07663f64161818f025248ac02e80e707d2304c1c088610f96401c7868fff1fce07bc09284b523be3dba0f7c3b31fb20b0c0c781292456017407383e918260e0443087cb200e3c347ff8fe7024a3dbc4ce8ffd08fe07bc803412587663f6409293231f3e0b7c30d42c3876a0ecc7ec81291f6a304c4cb805d01ce0fa48038f0d1ffe0b0c37d811d024649d44578ffd0cd251c2289c1bb08f90e7e801839f1f69126624c8bce8a1b5b7ca92450b89d60a5a206cff90819141e51f8a4a8167422c05944fb85de418c38c874118a602a40f182cc89bb5c2499e410d973e2f4c5ca8c3f1749007600e9080809f013c0864175809e05d2109c04f0425036e02780da82d300740b44113803a044a02cc01d00b1034600e80d089b3013c84e44d5809e2dd2269c01d0d050e1e00e838681f7013c07d423f809e08fa268c04f0f0d133600e86348997013c39844b9809e161a07ac04f01e912be00e89988417013c105449f809e2682156c04f0559126e0278b96892f013c63c4493809e2a42248c01d1389123e00e8a46891700746474489803a2002242c04f1325120600e894488fb013cb134399803a0e6223dc01d194511de02785d488eb013c87a4473809e42d2238c04f163511b600e90de84db013c136446b809e37ea233c04f2b69118e0278ba688bb013c4bf4457803a3cf222ac01d1269114e0278660889b013c7a4444b809e3842224c01d1ea50e7600e839c887b013c66f4435809e3c82219c01d1e5910c6027896a885f007427d442b809e2b8a210c04f2a1d100e0278b3c87eb013c70d43ed809e38621f2c04f15990f7e027846287b7013c6f143d9803a2a8a1eac01d126d0f3600e8a1a878f013c6f443c5803a266a1d0c04f13e50dae027836a872b013c5de4393803a21e21c6c01d20810e2e00e885886e300744144369809e52521b2c04f27cd0d6e02793f686ab007438a40d9809e036206ac04f01a90d06027894e8657013c4a64329809e2502193c04f12d10c660278b0e8627013c58442ff809e2c6217cc04f160d0bd60278b108063007401842e9809e2b82171c04f15b90b860278ade85b3013c57b42d1809e2c02166c04f15dd0b2e0278afe8593013c59142bb809e2c9215bc04f15e10ad60278b268567013c58142a9809e2b3a14fc04f15c90a5e0278b46852b013c5a2428f809e2c82146c04f165d0a2e0278b14850f013c57d4285809e2be2141c04f161509fe0278ac684f7013c5764263809e2c7a12fc04f16a9096e0278ad484a3013c564424f809e2b5a123c04f163909160278b508487013c5a94239809e2b42119c04f15e508c60278b4c8457013c58942299b46180c44840238c32008a113c2bf000904c6098844a811f023ca2781bb0bee218443291bd23560f44a5084f72a21088e027832a8403107c7668428835302d40d44177860a027c953410da7c20ab43c240818ad234b201ac4d10b8d006e337867311a9002e7e9810d0026002c1df800b1fa2006c75480131ce23f241f68f67081219648268081006a167c1008a631f8e105c0bb4201ade25a2205ec04f27b5006e005801b010304346308fcc8037004c08683bf289602f47ea8fd1021a3f340098e711e0e0bfc04094591ece487c7cb400b874a088c7e78a531f923f142d6810d1f9a004c7388ea9209a080420b801b022e51547e58f07024601fc7ea800b113a11c2100cfc51f8e117410086511ece5c2495d42239f9204342b28fcc821b004c738810d1d5201947e483e9083a10647e98fcf07460ebc7e886590b3e3f1c7e289dd06b6521a086cfd31f92089c1d78fd1014e004c73883ed1ece088c78382291f8e105c7e787a9021908a61d78fd11f92004c7388659014e413422e82288447088c114c3a31f89088e05383af1fa23f240098e710cb2167c8268035044651fa113c3a3075e004c0538e71209a3f247e88fc51fa6102432c845d1f8e045c0bb4225809e2b62086c259021901a60348114844706346644221a856230a0fec1fd05b508662428022842f0d7418d83151309084e00e851f26de543a0fac09f0fcd07be2368f9e83ab0ac403e41d180fe0eda0e5c3730001016e39e805a838b0074437816682eb2c5452d80a882bf0ad41598f0505723e5209ed0b31c8904b676b82b113ae0712082c3732456169c2d1807f226503c67d38d7e819b033416d40ef8132013c62e40dd85a61b0205ec41d10b502ee158953e811b48fc13a822680db167c802400f8096040a000c0011fb201b40468151200e02ec0ac806d075e02347ff81510096027c007872524d621fc35c80bc801f01b404690051f921da405d8159075e3ffc0a885ad06ba5c240078315074a16ec50597b31c1208ec2748cfc81770c6c046406d80da0624046406d80da3f2203ac09f079101b6046966500da487c2c2406d811a599406b801d009602ec1699305031a05641df87cf240e08ac03685cb244201d486a40d7823e38fa05dce792006401c70496651c1a40147cf8a9f0ed202ec06b8f870bf2091c47388ff0c3e) (ReplayFast.packedGroup 6 0xfa420e818d1fe239e48018fe728ca40043e591bd286e12d40398ffd09f251447c3809f01dd012602480c7200d01260fa80c700ca107480080c71e1a12a4063806508320fa48028ff10ece17dc0248ffd102e13e444b887d117e0f442a580890a25012603280c7200a03d420c841d0092002c16287190f0a187404c8d8d05b6084cb2140f5818e019420e90051e1a40043b384a9083a1e1464c40c787460ec4063928f01e9031e03283830746075c1ae839500160c6c032841d05360d3c20184cf253a031a0ebc419083a0a9ca3084410f3a11f44f3811f06bd03d60e183af00ca0f7c20e81d7019603d43ef83c683af01241c641c3a7de017a0dfc05f0636110c14d8403069e002a095c12b0ad506f601b81491006477209bc0671abe3b8c14b412b85fe3b8c675411788460bba03dc47506b5008e011806680a323e443587eb037e06f4912805100f5041e3e0822881eb0f942a3840281b70c6c0ec40bd8cfe50fc710813706624f4a052c6b7014a181473c40a59fb25994b6d8e788143110c02f4029aa42008603f805f0ef600a42a680a1082e02943bc9709267a0f04010864d0822156c083402187ce008459c40a5814200a42a9841b082e15343bc877b2e120eac02f80bd014a390c061928f25e237dc26a851f0c9a10ec1998d9e814b00a405097090ef61de42a6805f014a546473596af0822156c76140bda67a02f412c80a52a3239ac3d496af08220dd476140bd979a5abc0b880f707cd02860508029082e154c20d854d0ef2148c0389709267a119412c80c3076e138c1038465078617342b688c3118a22dc90780bd05b20b3414395f11dda0ada05ec8c3116e02a40f18955017a4fbc6448eed270631c205ec8c3116e094c62381a32562140c622845f2f6502860148417077500a63bd80a12402241c03f80a12e1204ac99e877b240214443bc868d00520f8c07a816308221b241aa85af022e070c21d80bd04da00941cb82591d8649f45bc82a1225600c40eb883f01b5070e36485231c7e070a08bc523022e09b40e1c0a901863abc23b820701f6484c2ed802c81eb0db402f402980520f74a5289792a2e0bbc757906301e904ae3bd80a12402241c291875f2e121dec3bc80a10a12480435d86b5046604ac12c80c304da081c757849b0912030c757849b2e1203ec27580a90f6e148c3468373113e070c0054489880e3f62095c489025508ce9ec970d046512262e192ae84674c1409f868d16f2096405480c304da3abc2528fd9093603ec24487b709d6231c4618fff114200ac25886b7200a103c1198c6f1b3a0d5c0d086530ba2006c29992911f0d0286a909709267a37f48fb85310aad017602e80a0821b0174086420b80ba082a28fc05d0a3d13ee02e84fa851b0174146412980ba04a20bac05d02e9019e02e806681cf0174073409380ba024a045c05d0115136602e84d88153017405444d580ba135205cc05d0171173602e85fa8b9701742e9449780ba125a2e4c05d16f5121602e84848b8f017435e45c580ba423223ac05d08e909b602e826c88d70174235446380ba118a2dec05d1a49145602e851488a70174229444d80ba1132225c05d089516ee02e90568807017420143f580ba0fd21f6c05d07d90bbe02e82ee8537017414d43e580ba0f922dcc05d0fd90f7e02e83de87b701741ed43c780ba0f1a2dbc05d17910e5602e83948b57017485045a980ba55f21b2c05d06c902f602e80bc86b701741ad45a580ba4aea2d1c05d1729167e02e8cc685930174164459d80ba333a2cdc05d1749166602e8d308b170174673458780ba343a2c2c05d1a5d160e02e8d608aff017468c428b80ba0a2a12dc05d04b515e602e8cf8848b0174122424380ba090a2b9c05d1a1515ae02e8d068acb01746c1456380ba346a2b0c05d17a5155602e8bd08aa3017466e454580ba348a293c05d1b09141e02e8d3289bf01746c444db80ba33fa268d76b0f820c54356448980ba030c054826d129511964b9951888270b0c7f287691fc510262ac841287df1c141a9834d19c10f367c18e70855714fc15543c58d160112048ca8901210e762658e668503141c140438d891203521a5c70d28cd07fe132882c82cf00f475340a18fca29ec1ca40459f5e39bc7df83b11f6a15147dc838d078a1074bf58fbb083a10641d380450142134c1d383b3269e4d2c3cd87a10f4e07fc2b4838306960e72022c6ed008a29041c1816702e25b3404183cc878b0ecc1c683c5074e13441f78fb2878b01141e2438dafd615441d38fb9076611940b8934f207210240b883a709b6137c37087a7269e40e4041838d095e18249ba852688cb1bb4232816688130f6c26884091aa915467dc85512fd616bc1d386ed014205a4a908daa81431bb405081668aa33ee41d984468a8b39bc02e84652e120d6a1e2c62301360f1209ac061045a0e9c76e81348a87176c19fd7292b361e5419f40ed81da389a135c62904d5147e28f82cc81a310a421e842101a10d2e02095250e1e29ba0bcc7b902f10af62eb967280b70d2c02d41f983f20af20dcc7b50371134e06984d28a7b027c4c84535813e24f21e2c09f078913362c084cc8a63027c0ef44fd8f824802083c5e7020d08fe04f84fc845b160c11640b9817208fa266c5910999122604f84888903027c240452d886627921ecc443014a)))) (q (q (ReplayFast.packedGroup 6 0x1bb420d851f00321b0417f861714250226050829a80e7116c18c806504561494275844d0536118c4b38207118e230c4549215116e01b41e18443056618c4b7f82f50d9e11844d784c5071207cc21f826b0ace09a2036c1a30a4a0a6c958850305ea117c1cb97b280cb116c18c84eb0536114c37683d300ca107c2a7854d09725bfcb8540658536114c1e980fd0c9213ac3768373070a0e0c1c5839907aa115c2ca84630a46117c17f89672b8e231c45084ac80c74d8402f4055ab82154c347874b00324f4420f40458c4e0154517403f81822dcc25397a680633ed4038804500023efc200806d06e601fc17b83b7012602140008fbf00e201140318f05007e00c4039853d0e1e5bc424f8ea709320192039cfbf1efa3a54377406d80c600c403683ad024a070c1ef406d806200047dc872f088e125c7da4065807e169c07540639f7e00c4032807100da018c03f82f700cd01b6022837301123b1a032c09f093d018e0318071008a169c018837910ca46ac433890310c2224c7e08083008600047dc94a10c4a3ecc2bd8387095e1a9c0818fb7088e3e54a1a84b7075a3ec2031cfc10ed23eb2018c07100020f140188071008a020c04f838702fa11ec24f84690e16059c02f8f7d1f7e07fc7d9403180e200041e280451f72121c0988fb6804b116c3db83cf0dfa4e5200ac0010e5e1cb41d68125088a0f7a000c001006201040c2801507d2063c1d883b5004a25bc35b818b080a5d6c4358807007e35b41d5805f27de13d423483df003a0354152811d03764a3c36082b1029100c600083b5031e00946b683b1002a062c1d5805f27de108c21484f1010a0614041806501ee00c41ca830308ca182497689290361009602f8275031e018400a83b1010a06144ea849107160344947855880030094031806d000238fa036c09309c601c45f08abb01d21472031c025078d014e132805e802b0054177802583de017a00ac18f251e0ec46ac83b5031613d40428083002a1574a5f81de802b3abc24083ff01f6361c2498015225a44bc2ed80b90151006e44280198f8213f400d868f0e4a58147128e1f004a006404d816c803713f4947802924964a743a5801b00a610e4069809f0402442c2364053ae125d3c08082d327a1006e9e5929d09fa1f0449f80a303c9000600d800100223f641d5804901de3c34053807109c600ac801807300da129c8008a751826018c1be886110821bb40c78fb51ada13c4029401b800200447ec83ab009203bc78680a700e2138c015900300e6006c03684a70522230c3dc900114ea304c031837d10c240147f385b506c6378404986530dd60ca4174841b1fe217dc40e86cb11aa19d40848f9e80db400c03385db0dd60a7a00dc049000200ac0088a751fb20eac0778c1300c60df443088930f96400c78680731fce01c40538ffd080e401480185b51bc2019c3db85db0ca60a7c4e0810f0fee1fec00d90e529ae17d425e879680c700041d580490056400c00880ef1e1a01cc376900514ea3f641f4840d0ed6188c01481bb0d8252641588845080e267a000c14d1e1a03d41f48fff00020e9c7ec885f10ca46ac2508063024a400c06386fd1f6a01b4802804113b600c408e92b304ae3f240dd834d06a21c3cb8c8f86800303d41f48fff029a04948018f0d018e1bf47da86ed00da40140248643076e0dcca258419000240047f89433093a3e7c7e48939038e19b46158b631f0e4f2c027810681eb3ffc0a6812520063c3406386fd13da3ed2077c18b03a102261b9808880e73f9c2da80730b9e031c7ff813f1fb2304c53a80490082029c0c78fb501de35b40c2806109e213d41168469006203d4430886b10c6210440388df0bba014c80084a7029e0a547cf852101c204ca029c04100c2061423480310092014c5ae929b1f920bf409982df057e3ff4b6c8f9e81eb401409f8fd918265d6c1bf840d0ed651a420340ef8b9e031c7ff818f1f6a3f9c2da8073027e3f646098a750bc21b1c47283e9081a188c0dd82271f91031e03985cf09c60edc8028063018e400409f80731fb2304c250864510ca46ac43388b110d6201c43091b90b9e29d402084ed096a03bc7f8840d1b763dbc2648fb513b63f24018811d029606ec83d870f1f0d03be99d8c4d0725031e09f80731fb2304c250864510d6201c063809b07260474409814a818f148c09f80731fb2304c250864510c246f402480411fe20fcc063867d083e2d5c7c39451115e13dc29584b5002a0b9c24140c79fb23fc41f98523083e0862039c0490022512c802806d1ffe400424e807320023fc47ff83730002173c1d38fe72962237447188b3018e3ff433e84ed096a5a841b78a111dca26ac18f926e818f0fe42374073ae0201260a681252006401c0638fd900923ffc37b8f0d0946401400085a1074e3f9ca5888e1120601ca063c0c7029a401c09290030dee086c1cf40c7829a3c34803874310ce240c25590051e8a15d43b48fc881131034111876a80e7004c7a28b6e80cb1424a348e170b22372a008c0c7076200440fa8b6c802301cc063804900fe400c032900508323fc42fb83a31fce0ec473c841d20023c341b9800107d2002c0e380111f6a1c5c8318f9f024206f2008c2bf0f3e06f43f180110242048c8de83d11f3e27ac7fe407380920e8c1d880c700fe0dcc00080650832) (q (ReplayFast.packedGroup 6 0xc18a835d00d239dc06883770a0a14b48d889d90d1a0544ba08d9f16f2318c04580270b8e0f6c1b5809309d208240788c3081173c9c04589950bb616a2068c27100bd032e18d970927fa1e643d18ef7066601f402f80ff0006027c3608f4508960e54063c403069e3f5205cc6c1016b272c057c2dd0005028e5c58f230ac10286360807d8ea21f043bf808900fa4a3a044c2ad27c101f63a8924b00be1f043bf807f0052512c210807708862ce2039c6cf09ce0c72036c3f111f624849ab40238d9e139caf54007a4de01fc7ac40038006001c62a4003800e2f64166820900465c2411d84eb0bb6367400181eb00f9000e0118003000e0b342a18bd880ab1b4418585db14ed013e46388a90da60e24220843f01c21e8c1ac40238152001e02f8685000e0a2c0118551016a114c04982090f72013c2d1811b0a7e15ac2b78e8d230a4a3c46388c503e60c1418a884d241e167cad186d1039e16746428140809f1ee4376828b0412027c02788c71192213448687fb021e044403881f30b26167c00b86d10616073c2e28706809f1ee4104856f2b7a148c271827c8047001c145820900460a6c2c5804f2e1208ec3dc84f100aa23243fd924d27d601c400b817480ab001c14582090ade148c13e85a302365d4c2b5867709b5013e00397090af20a2c11d85c52b7a230c46488b70ff64fac0538175013e14c408092f3035a019c2b5859d1486136a011c00705160824027808927de110cb5784db071215e4b84823b0b8a008c2b58019251e118c18283150a5605e4642821c80470a2c1048023137d013e342800705161bb4b5793ef26c215e42e2838909b61b3cade88c711521304011c46100cd001e00397090476000c027802300e6138c05186eb009e01cc2718055000e008c051852101ca000cb84823b00da186430996db0141028e00197090476028c036c2090bb601b2050c023009e0284051c0b116b5028603980031d5e00447ec40738046013cb84823b00aa1864309800300e60284375852100e20394721839d01465b6c7ec40a38412176c0cb8305067d02860538e4280e7008c0279709047613ac6799709135a01ccb57805e80e75c2411d84eb009e338c16385db0145008e0278209000e5c2411d80550c32000c02f807309fa336c05084e309e2341466c8023118e11846cb86cf1152246466684c519864f549f08161054609c40f040a180aa1864039800709fa336c027970904fa08fc291817102de49140118cd91e9a02bc6614073800e154c0cf81a7013e0404065868f0d1a013c10497090476000c13e801d09c613c40bb8d9d224e176c5fe404f800e015430c828300e609fc3478553009e027c13e810100220c6426e8691007d01ce003970904760284b84823b0f76000c54088c7121a4a3c18a82e3060a0be42ed8ff480db07ac19f4007800e0bfc02a9609017208243dd800319ea031c92288c9276e1fec658809f01a233ac0f193eb2f720f0c053807325e601b2068d6af27de4d8467e83891a06139423084c2818f001c17f80552c1202e4291819f035a40fa051d70921f501560019004800f1eec001861700aa028c10480d1248a32bc4f0932901e2231446493b7069218b431585a1106a220c47b80c7016a06e40d49179082a038c003836704c208341248831105e21a4469869506fd031e0638bf881a31d7c50240a380aa0a0c05184e300064fd413f827d2e1211cc06881db030d034629884bf2361028e00186172ba6232447b82e30cb61a1202ac61700064fd43af90a90692034413f83130356028c89480012e1208ec04f80d3033e13c42c982910a9e11c417a8319118608ac230805481475c2405140d38a46070422e40d1ae12000c30b90a901a208ec2ed86c1226e571c5fd40d18c2e4ca4899807f131d01ce2a781ad00e6079a05cc0b91732034406985390519034e5cc87bb000608249228d81276e18bc5c29361171d034605c8b990c2e000c1048b93282e232447b8b5b018f1ca434240b98f76000c058938f018e02e468181a30a5647c47208b37027e32c40388c050b265c24b5793ef199608ec67e838906160cd205cc0c7271e02c43dd800307a602e4669875726ba5c3429191e3166e0e04038813f0b2502e69c78347017248da063d38f01621eec0018ceb01d23a3405cc53b19e9028e11d80a189d60c62044d36108a501ce28d8159084d01b60368ceb0a323392036c29b0c5e01cc47d806d1c6e340a039c7bb0412232c81f856e80db03a431787bb04120a6c42b88fb1c6e5ad432f8a451492334c309860f06ae06943a3938723d6236412e86710b6604ac07693970afa1bc425d82e50dad019601881968007000c3424055914a22dc120400388b6114c376831909d60194115852500060dcc1c1805505fe1cecae3806d05ea1b3c230852f095a1dbc451865912221bfa036c29b08a60e5c08984492c350156376805505360c642318967118622dc03683c30141015602a84528007116c03980890006006417f4003800601cc22d83190dda027c04a400381120f0c03981bb08b60194115831909d61134229834106561edc37680a32e9e1b0417f873b2b8e02e432c86550c2e184430680c71c463b7c46b90850005031e09f87cd2486001443540b98e761494878876f092a248442e850081470224039845b06320194115852508a6) (ReplayFast.packedGroup 6 0x1b043ce802b02ba055c2428e3e80c300dc03f802b0002017c101826500c100d601a8c9c809f0d741994037809e13c4002800109ea5484001807900fe022c02f818d062a0994a1f829318c602440b187db2246030447a8ab3006e0112048c04f2a42000c03c807f0116063418a943f18c613d4278829300be01f413287c1000a0004925874b27a202cc0488229224623d40228ab2812310a40064079809e022ca9080790005022e947804e80f358140c6805b89a22042027c4f10032000427184f50b76013c02d85610486019c28380b1068e0dea02dc00109e213d402785bb09c6016c045832704be08c415a829712ce1b3c1a381a1118e5e24ac692d31152243405580b7000604fc0a194010b26058413184c71ce2015403c408b89c63c8c058852103e203a4048807d04a6022c65b4091826e349c045c3472f11016e00c84e3044a2f54045820900fa2dac2278bbe809f0064271804f0c2e016c04883f517460aa4998820904a6542403e8bb68123185c29c809108b608249a180f10d363baa048c53904a2093c11c83570e7a0d2434d86cf0cad016e30b8353040e4e3c2708ae7051e1a6c15d404f80ce14e40488dcd118a23bc027824500b60b22027cdcd118a483c10383530162046c1e58e5503a64cfc2de85450b3204fc2c283d30b26013c2b940918b36155412d873d069224ca045c0a3044902062ac80cf112a5c2a01ac0051d0e396a00cc0350032000418d8534803300d400c825900be09c4139809f2a7e011c01f403581160204001805f005600cc00c8035012209c4139809904aa0ddc303834a8123022c0018001005600cc002809106d2026c891807f2e1216e471a409b800600642e38c111fa5024602f80011566001447a801116e6022c0018033016600ac03e826500320fa404886b722460df460888612a6e3f42048c00300fe5c2438c84d9018d022e0158033002206ec15896b7011601fc2d585b905b602d41f08da306222dcc06082af288a04747238e28811700cc008805f000202cc13280050d6e02445b988f51566022c1f4837d10c2207c3138a1c81235adc02f802b00660064138827301320954a4c803e8117017c000802b00fa0014891842b0e3102061ae80348033020400c805e8103017c94787191c7e035c1388273005626a401f952109b9006600c844305de00642a9841f0022109203ec005228101860028a3d22a201141fd405185ae456c001404780564bca002c5b7000a0962006c2ef1c7d0016002805f04ea011c1ae82770822003409c805100fe278c18a8004801b0b3c21b4005805628e4023803300d219fc030807f00a21adc0158b731d2a030400683e9156623e4435885100fa0ac400281bb087a0abc16f8a21061d01f6015943f2e223a22034c2d502be000a030c02b0066011c030970900be4a3c0008275032a1fa4475974d05aa38aa006c02b0066011c0068369120e10c41af879900d2010402f822d06e235649ba91b104fa122c15786a10a463a4c16a84fa80d3241c019802b272601f2028c05100660044023944b001a066494797db053204d413e851b2f4e082c38c4051808e16bc1ae805f04ee1044b849526808f017c019802b04ee09d401fc0b506ba0142006c04700d2026c00680612a4a010402f843306e209d405f400d801a1ea4559400d80be09d413b80690056011c20c80810f52003474a835d007e0c544f1405186ee0244001403f80fe17041bb822f05b6000a006c081008e01a420c80b30836029c1f4808b0d6e00fc11b80a11e1a40047ec84a72db600346f0805104ad028601f823700be0204094859322ed00fe045805f008e01a420d841901021ea4801803f07be164c6b9408b860a020403f80b481031ea40198258808f1ea402f827704ea011c1ae82590136241c21889ef0502020470f404780be09d402387a90115025e014855c81170964b778907006600ac03ec03505aa1f640aa404780d2026c483843108725c2403e85b1008e0d744f7805f0c02387c13b848f0103143c0e0404780d2026c06c8047016901f621889072dde17045d785ab16ba48248b48445017e0ea4179819680d31ea412c4035a51e00cc69a80b88067047c04f87e7029a065a015c06903ea00d4019802b035601a403e8011063615dc1fb80030116017c23f80ff1e8a391c1ef403589e201a2019c02b035601f405a835f0f3200cc19e402b80be241c034802b29de5c349b0824d0212233a015c05f120e01a4000807d002200ac1dd8035015202041ca84430836025c22d8aba812f50347fb87df22ee487c1968317000602846314081a81a025a01ac069000200ac03e8421006a1c6408a966516ca025a01ac0690022000401583bb00be01f44838421006a03fcb5784430836164c2af91771ae602041f6848d07ee00ca01ac03507ca100c1e38353057a34f4b8a92e48057017c03e806900560ea49f780cb01aa0f9420183531e0e0384001814707bd038618d80b481ab02d47a280d38636000a065c0a9281a119c04bc559200101a603481ab03ee10d404b952524c9028600180a9018650347e7826706a2176c654406980d202841af87990a7a0cf2050c069032e0bc4bf1833c81170d84138833680d301a403b843d06360c5408f8003011620443438e77042d022e18d9709014101a6b84807d047a027c29180cb0636))) (q (ReplayFast.packedGroup 6 0xb62ec90248057103cb1b400f8642023c1ae80d30562003c01583c1267a0e440ac8479079214540fc83be80570114007808f07ee1de406982b100424cf418a835d0016099401c811f00c2009c06f802d00560d342758b6280c333dc7938a95155e13fc5e683fd085e16bcb3b80610bf9003e047800b00d2017c18a835d01a60ac400796052ed6134483680de801f047c06982b104ce3c9c8368f8f09fe2a545059355001e551413983232cee497432e4091ace63da40cd8f8f046a0b1477f408f86ba002c06982b126fa0c54932808d1c4201f402f82650072099c94a80de811b064c0b5926526fa034c158881106ee1a1c139805e808b0114005805f062a034c15882650072047c0468ff7152a072427f40458016034c022805e80fb01f4b3940458562099401c8045011b099cb9a80de808b4df41588375008a388403ecc631cda0ae40474045832605ac932937d05620dd41ae851706ee09cc3434039ace60b0c7388039008901a6b399069004d002e06982b1001601f4014804f10220d7438f86c10ef20c5438f892b09e201a203ec0d3056201f41e08315011a0f2203ec0d300fa0242005c0d30562002c014804f10221c7c06982b1001600a40278097102102667e78f971f9654ec7e3406b9f223dfc0358f8c812f13c404b404f843e09d413b804e812f0c5414983f70e8a2e04294929d1a2613ca03ec31711e501067e98f7f105a3f1a005c32106ba034c04b807d23da0ac48bb83bd02b21f3c00593e901b9002e00582b1146a3d6c3c28db50ad2393482e83450bb613a408680410a4d025e0698091800a0ac49328193062a056c52b890f246a09bc19b8c63001602a406180df0bb60852047ce5f046a3bfa045c03908161f543b3857b03d9021e2c78ffe808b3f4473880451ecd0206110857080fb0d74176821f04ee282a03dd709286501360268842800f001c2dc407984e20a244ec406b9f0a1b12015c02d00560034721403f805a5cd45ee4009801a021c0cb8081010e01e403580b1000a002402584ff08b6024a004c081010e01e4035825900be002493e807d022d002603c800d010e0f040dd808100d609641ae83b92e1201fc2dc805f01a200240fd8b9d000a5c3403d92ef1c650026139804d06ee00fc001832d05b607f40d98009053a29ca035c00d005600cc04583c10772017c2df807d00d5022e0478439037d01e603c802b01165c242d58da30e31022e03c81bb0115023e0068196810f5c24043845b010200340dd805f011e100c26f864d2d5e143429384e91c85023e043845b0126017c2288071001a02c4002820503760d4c048808f1b9a165c46481f10215024603b8ea8811f00c40418085011e0d6c18584e90b0e5e2c2c1408f81fe0f64760408780e202040588205021e046c3fd88c92e12172c2e4853b00be06ec0428eaf087a0e842c691b11305020604081bb0f825dac04396050efe023c0198259013a07a41f5408f816a00fc068807704b1021e040976b001a58140cb807504b200cc9be803e80eb1f043bf96050e4a5dac04e81e9024e01d2040c07f03760204a908003010e01dc9474087869a3f440dd800d000a065cb398e7100be047c1328f07028a011404388f48117003438c82f1010f132c1e0408181625484be3800280f302c4757405989d613942b24047813e011a021c23109d2097a020c541040e1a7402085850ae60c240bc40418d3a5cbc27784e90afd001e27a8006802b070c1ca4007832e01fc2f6804b075a039c0008079000e000c00a8125025a0f7a00ac0030002010c041817d002a108c23489c322b50056021898d095e270c06480f307bd001e03f80010e5a001c07385ed0096005421184d300821c3c3058058802b0054041838680f3133402c401580fe00041d6804b2e262a0c17d801480eb00fc1bb976b23ca0334001404b80960ebc1d285ad00be5c249f785ab072a07140b2802b1c85012eb84838f02a20ebc2d683b302a60d7418d83150e463824001403da7de0e52014c18d00520034136803d013e13c40fa80030096042403a83ff20fe155ca9c80972e1501d6006802904da027c06184f5031a04fc94785cd0aba0fbc6eb89b7283a31fa025c18d005200341369167000500f60019305001e0322014c4f5001a063402f80810052012c00780750b1a09d40b988ba8053020403c805f013e48fc4bc84f503ea000c214808b07d23f640828eaf007a0df443587eb031600a404782752cd602941d480871cf1023e27a818b13fe2aac2c4858103221694b0f40298852063404f92ef005241fa045c00d06ca0c34016408180f213d400681f5031a027c001808108523ed41ca846b06ca4bbc35180291f81020600680a9031a0ebc17b407980be00340fa818d0006108c221800f072a459a036c0a915760bac5f0406984ee0cea030c86b0fea00f4047405181262aec5f68be30d36367200cc019016900de3d984590c2a1524036403584120aaa00cd65d00d100362788037005613d400682590d560d7402f831b031a0c541388273000615dc1bb81e906750036182803500c2014405a8019006e4a3c27889490ad200ac000812f04b20b04197800313fe05745038455112a10940064061806a00dc182928f09e200642ac80cf010206dc13889ff016900d618280370056000403f803500c20d7c01b84f5251e) (q (ReplayFast.packedGroup 6 0x142c12f4007802200540098001000a002c03f80030012001c0078560802b0004002800b00fe000c1a789fc80270004002800b00fe000c0078001000a003400597090b7201fc00183150a6e001c004952d14fa004600880012e12002400385548023000c0008005001654b403f97090012001c5ea800f801e01d408f8258800f001418a800b2e1216e403f8003013e011ca2d8810800b0004006801100ca0004003800500060c24186837505c10046000800d00ca0004003800500065c24013830706ea091a003c0010012001c006800300221bb40cb8031061a020c947803f007a2daa008c0010012001c0068003032e00c40419709004e0c1c9478bd5007a347a003c001001a000c0038011032e004c0494011800e0004004800d0006065c049803101060c1c0089709007a158a008d7090aa9001e000952d00050006001800100220d7400580532e1201fc2dc82cb002a001c16896050e4a236cbb5801d09d247fcace800e800f0054000801100165c24165807f0006014c003869d09d23f548ff8351003601bc0614015802a00460008003157600440cb97090596004e186803080230004008928f05a1000605480032e120004005807f0b72116c009976b1681004e00b970900020c141ae800b0b9e01fc2dc8019002632a42758c98802702a422d820900063c447ad833f002652d4654401d9e2205fc7ad401980020056005807f000600a400a4001ae12005c0018001032e00c49478ca9061a2fb2000d709002e02a400184e3005200042c98d05118e243494780a91952008c5f640178152000cb848019002e002c2e7804b00fe16e420983e106c60c5400d8021079a204404f80c306a200dc7e98fd51f2e23e434b8767041e218487195008037002c03f8003031201747a2401780a6000c0cb8031002e020c04287e902de0d7c01e80330f36030c180874906a20a644c682c31d5202b40204019800600a4008800b00fe00561d4806080235c243af80030052000405d859303aa005c7e0400381a6000a003d0171f9a1da480c4003800600340cb8083000e012c03f80e7015e00cc0224007800a003401d8197003a021401c8011006201c4b848007003e178c26b97db0fd201348d880150c2e01640334015808600245d040078126009c00386fd2042171c30b802d04f630841e383ce800f024c006808680070064025807f0006065c073805d007600740928049131a108a001c019000e01fc0258001075213c40e18003002a28a49158fd90152401c7da90051fce39e471e808b00ae2f8c8ac802f190d0066008801b032e00ec01c9709004a0074018801f2fb61fa48d8802b00320b2a015c0a90bb60c2c54e9014803f00e40cb809f07d6007c0da8408803302a422d8197039600c401d801d00e21fa401580c3008e0062015c0a908b61eec6a88035166e00bc6df80a707ae3232012c19700e202a455d8bed004e082422d8031010a092c012868d17c200b45ef85c7033a03c200dc0110035008e02a8c6c803702a427a800100362aec16882cb1eee176c278802305b20a140618a870d361b3c1039212803713d400084e30152082422d8d05118e230c454890d116e43ac00d4023830200ac023809f02d6006200dc0a90f76138c5f6802709e22f8c0288be50d3614e403980230de603c45f386530b8e018c040806d17ba0f0c00d4045808a108a014c2b10051000e02f8a070005013606d8002808b0e1c001401f803e017a01fc2b1160900f6245805e807710b4001403980be21cc001402d8966017a015c21100bd00861588fee80372b140014017856222ea009c2b11be50046a908002801f0ac4b02805a8017034c005800f06ba0ac40c4800103060c540ad808504fa08fc023805f0922154c13c83f70d5a2042007c00b00ee002c06982b10312003c00886d90642004c99e81188027002c069800f062a0ac40c48011102201e402f401184b2030c68e832100760ac400881471e2e3a6c7848f01012a00aa008cdf10151003e069800b001e002c36c83a701a60ac40c4800103060c8400e80110b5e05a499e807b035e0952008c00b0026034c0c4800110223d147b4802d0276196409e8066801f004c1d3825900be030c01e83510686072c01f8bec8017003c00680d3056200a400580210022006c01c871f10ea13f404482ad00fa005c0138be717ba2f949118be280730ac40148811001a0424034401b81a60ac400780290042004405986b7001a0d7400585b7009e20446ed871f0e8a21d45ae82f309fa02fc4f281a712c63c7c1bf886110ca224c8d580670d1a3bdc35b8017062a3244632801b18e6325c5f18721018a0264192806a8043034c158800f0052002c97981df210638bc0f39115035a148c01c804510ea545c26e81dd004226a427d81cd1b8a0132022d08325e60ac44088315217500e6158802903ce148c0ef81ad25e6013c408887509ba0774010805f1352110c27d400f81a6002c0078039077e01141e083bf013e03e42d7839b00f6418c03e83c6808b47b48bb40398016027c1ae83150119003e0c3800b808a003c00680d3056200a400584f5062a00e4084806902f64cf405e40698122391c5f14039862a13d427882b1005201f4408805f10ea0a4c132833901be00e2022c00f01a60e8c00682b10052011438b8061802a3d12022c01520c5) (ReplayFast.packedGroup 1 0x5000e0004b8480032a5a0054122400580020014005807f0006003c0008005001a002cb8485b900fe000c18a8537000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36345 : (runProg 6 (evenMask 217) (s36345,get4 s36345 0) p36345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h82 h84 h86 h88 h94 h96 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R (R (R Z7274 u18 18) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z4308 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1936,(R Z5232 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2738 113),(R Z6424 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3670,(R Z7670 u104 104),(R u100 Z174 100)⟩,⟨(R Z1181 u95 95),(R Z4596 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2134 u106 106),(R Z5387 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z3843,(R Z7794 u118 118),Z349⟩,⟨(R Z1392 u95 95),(R Z4798 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2316 u47 47),Z5579,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3093,(R (R Z7038 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z595 76),Z4138,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1737,(R Z5086 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2526 113),Z5856,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),(R (R Z7192 u18 18) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3500,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u65 Z24 65)⟩,⟨Z940,Z4364,Z940,Z940⟩,⟨(R Z1972 u104 104),(R Z5291 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,(R Z6564 u118 118),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R Z7707 u94 94),(R u65 Z237 65)⟩,⟨Z1273,(R Z4652 u106 106),Z1273,Z1273⟩,⟨Z2151,(R Z5410 u86 86),Z2151,Z2151⟩,⟨Z2980,Z6900,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R Z7819 u104 104),(R u1 Z414 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z4842 u106 106),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2347,(R Z5673 u106 106),Z2347,Z2347⟩,⟨Z3114,Z7067,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z621 15),Z4188,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z5126,Z1817,Z1817⟩,⟨(R u49 Z2543 49),Z6016,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,Z7387,(R u65 Z62 65)⟩,⟨Z1038,Z4414,Z1038,Z1038⟩,⟨(R Z2025 u104 104),(R Z5318 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6640 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z271,Z3756,Z7735,Z271⟩,⟨Z1301,Z4732,Z1301,Z1301⟩,⟨(R Z2210 u47 47),(R Z5493 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3014 u106 106),Z6929,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z465,(R Z3981 u84 84),Z7841,Z465⟩,⟨Z1505,(R Z4884 u106 106),Z1505,Z1505⟩,⟨(R u48 Z2364 48),(R Z5796 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3137 63),Z7144,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z686,(R (R Z4225 u84 84) u106 106),Z686,Z686⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5172 u106 106),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2624 113),Z6136,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7237 u18 18) u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7612 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4464,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2084,(R Z5340 u86 86),Z2084,Z2084⟩,⟨(R Z2885 u24 24),Z6735,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z300,Z3797,Z7755,Z300⟩,⟨Z1343,(R Z4775 u84 84),Z1343,Z1343⟩,⟨Z2241,Z5558,Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R Z7009 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨Z1659,(R Z5065 u84 84),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5825,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R Z7173 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z719 u80 80),(R Z4264 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1919,(R (R Z5200 u84 84) u86 86),Z1919,Z1919⟩,⟨(R Z2671 u36 36),(R (R (R Z6205 u18 18) u82 82) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3341,(R (R Z7254 u18 18) u82 82),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R (R Z7278 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4316,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1940,(R Z5245 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3682,(R Z7683 u118 118),Z194⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4616,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2139,(R Z5392 u86 86),Z2139,Z2139⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z3855,(R (R Z7801 u104 104) u118 118),Z366⟩,⟨Z1398,Z4814,Z1398,Z1398⟩,⟨Z2326,Z5586,Z2326,Z2326⟩,⟨Z3097,(R (R Z7043 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z605 76),Z4153,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1765,(R Z5095 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2530 113),Z5872,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3509,Z7306,(R u65 Z28 65)⟩,⟨(R Z965 u84 84),Z4372,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5296 u84 84) u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2806,(R Z6576 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z249,Z3719,(R (R (R Z7716 u94 94) u104 104) u118 118),Z249⟩,⟨Z1283,(R Z4668 u106 106),Z1283,Z1283⟩,⟨Z2155,(R Z5417 u86 86),Z2155,Z2155⟩,⟨Z2987,(R (R (R Z6906 u18 18) u82 82) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R (R Z7825 u104 104) u118 118),(R u1 Z426 1)⟩,⟨Z1456,Z4868,Z1456,Z1456⟩,⟨(R u48 Z2351 48),(R Z5688 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3118,(R (R Z7121 u94 94) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4192 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1852 100),Z5157,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2549 49),Z6064,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7413,(R u65 Z68 65)⟩,⟨Z1049,Z4419,Z1049,Z1049⟩,⟨(R u48 Z2032 48),(R Z5324 u86 86),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z277,Z3761,(R Z7741 u104 104),Z277⟩,⟨(R Z1313 u18 18),Z4756,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2215 u47 47),Z5519,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3018,(R Z6975 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u12 12),Z3990,(R Z7849 u118 118),(R Z480 u12 12)⟩,⟨Z1509,Z4891,Z1509,Z1509⟩,⟨Z2368,(R Z5801 u106 106),Z2368,Z2368⟩,⟨Z3149,(R Z7153 u104 104),Z3149,Z3149⟩⟩,⟨⟨Z691,(R Z4241 u84 84),Z691,Z691⟩,⟨Z1885,(R Z5177 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6152,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7629,(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),Z4480,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2093,(R Z5349 u86 86),Z2093,Z2093⟩,⟨Z2912,(R (R Z6748 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R Z7761 u118 118),(R u15 Z309 15)⟩,⟨Z1364,(R Z4781 u84 84),Z1364,Z1364⟩,⟨(R u48 Z2248 48),Z5564,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3063 127),Z7015,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4045,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z5835,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3195,(R (R Z7178 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R Z4280 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1924,(R (R Z5205 u84 84) u86 86),Z1924,Z1924⟩,⟨Z2684,(R (R Z6220 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3357,(R (R Z7259 u18 18) u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R (R Z7282 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4336,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R Z5257 u84 84),Z1944,Z1944⟩,⟨Z2764,Z6476,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R (R Z7690 u94 94) u104 104),(R u1 Z213 1)⟩,⟨Z1238,Z4628,Z1238,Z1238⟩,⟨Z2143,(R (R Z5397 u86 86) u106 106),Z2143,Z2143⟩,⟨Z2968,Z6847,Z2968,Z2968⟩⟩,⟨⟨(R Z377 u24 24),Z3863,(R Z7810 u118 118),(R Z377 u24 24)⟩,⟨(R u96 Z1421 96),Z4820,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2330,Z5631,Z2330,Z2330⟩,⟨Z3106,(R (R Z7048 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4162 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1787 u36 36),(R Z5108 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2534 113),Z5956,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7338,(R u65 Z34 65)⟩,⟨Z978,Z4388,Z978,Z978⟩,⟨(R Z1999 u47 47),(R Z5302 u84 84),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u63 Z2815 63),(R Z6604 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3729,(R Z7723 u94 94),Z261⟩,⟨Z1288,Z4688,Z1288,Z1288⟩,⟨Z2159,Z5430,Z2159,Z2159⟩,⟨Z2991,(R (R Z6911 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7829 u104 104),(R u65 Z441 65)⟩,⟨Z1491,Z4875,Z1491,Z1491⟩,⟨Z2355,Z5699,Z2355,Z2355⟩,⟨Z3122,Z7128,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z657 79),(R Z4200 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1859 100),Z5162,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6080,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u63 Z3265 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3587,(R Z7469 u104 104),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),Z4436,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 Z2039 48),(R Z5331 u86 86),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2859,(R Z6684 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z288,Z3765,(R Z7746 u118 118),Z288⟩,⟨Z1324,Z4762,Z1324,Z1324⟩,⟨Z2223,Z5530,Z2223,Z2223⟩,⟨(R u63 Z3025 63),(R Z6987 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,⟨Z1519,Z4901,Z1519,Z1519⟩,⟨Z2384,Z5810,Z2384,Z2384⟩,⟨(R u127 Z3154 127),Z7159,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,(R Z4245 u84 84),Z695,Z695⟩,⟨Z1896,Z5190,Z1896,Z1896⟩,⟨Z2652,(R (R Z6172 u18 18) u82 82),Z2652,Z2652⟩,⟨Z3321,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z7640 u94 94),Z141⟩,⟨(R u88 Z1158 88),Z4496,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2107,(R Z5355 u86 86),Z2107,Z2107⟩,⟨(R u49 Z2927 49),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7768 u118 118),(R u79 Z331 79)⟩,⟨Z1371,(R Z4787 u86 86),Z1371,Z1371⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5569 u106 106),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3079,Z7023,Z3079,Z3079⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4125 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5075 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z5841 u106 106),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3199,(R (R Z7182 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),(R Z4292 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1928,(R Z5219 u84 84),Z1928,Z1928⟩,⟨(R Z2695 u84 84),Z6264,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3375,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R (R Z7286 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨Z1957,(R Z5283 u84 84),Z1957,Z1957⟩,⟨Z2769,Z6540,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3703,(R Z7694 u94 94),(R u65 Z226 65)⟩,⟨Z1262,Z4640,Z1262,Z1262⟩,⟨Z2147,(R (R Z5402 u86 86) u106 106),Z2147,Z2147⟩,⟨Z2976,(R Z6881 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z391 88),Z3873,(R Z7815 u118 118),(R u88 Z391 88)⟩,⟨(R u76 Z1430 76),Z4825,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,Z5640,Z2342,Z2342⟩,⟨Z3110,(R (R Z7052 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4172,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u100 Z1797 100),Z5114,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2538 113),Z6000,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7361,(R u1 Z39 1)⟩,⟨(R Z995 u24 24),Z4401,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,(R Z5311 u84 84),Z2015,Z2015⟩,⟨(R u63 Z2824 63),(R Z6624 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z267,Z3735,(R Z7731 u94 94),Z267⟩,⟨Z1294,Z4708,Z1294,Z1294⟩,⟨Z2193,(R Z5474 u106 106),Z2193,Z2193⟩,⟨Z3004,(R (R (R Z6915 u18 18) u82 82) u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),(R Z3946 u106 106),Z7833,(R u65 Z450 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4880,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u48 Z2360 48),Z5790,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3126 63),Z7132,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,(R Z4208 u84 84),Z669,Z669⟩,⟨(R (R u100 Z1866 100) u104 104),Z5166,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2610 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7233 u18 18) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R Z7486 u118 118),(R u1 Z103 1)⟩,⟨Z1084,Z4452,Z1084,Z1084⟩,⟨Z2046,(R Z5335 u86 86),Z2046,Z2046⟩,⟨Z2871,(R (R Z6714 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z296 u86 86),Z3773,(R Z7750 u104 104),(R Z296 u86 86)⟩,⟨(R Z1338 u82 82),Z4767,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2236,Z5553,Z2236,Z2236⟩,⟨(R u127 Z3045 127),Z6996,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4018,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5058 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5818 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z7166,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R Z4254 u86 86),Z704,Z704⟩,⟨Z1905,(R (R Z5194 u84 84) u86 86),Z1905,Z1905⟩,⟨Z2662,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2662,Z2662⟩,⟨Z3326,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3661,Z7646,(R Z164 u36 36)⟩,⟨(R u88 Z1165 88),Z4508,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2125,(R Z5382 u86 86),Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7783,(R u79 Z341 79)⟩,⟨Z1382,(R Z4793 u86 86),Z1382,Z1382⟩,⟨Z2300,Z5574,Z2300,Z2300⟩,⟨Z3086,(R Z7032 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4130,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1733 u36 36),(R (R Z5081 u86 86) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2515 49),(R Z5846 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3209,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R Z4302 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,(R Z5226 u84 84),Z1932,Z1932⟩,⟨(R u49 Z2707 49),Z6312,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3393,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R (R (R Z7275 u18 18) u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4310 u86 86),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1937,(R Z5233 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2739 113),Z6428,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3672,(R (R Z7671 u104 104) u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4600,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2135,(R Z5388 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z3847,(R Z7797 u104 104),Z353⟩,⟨(R Z1393 u95 95),Z4799,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2317 u47 47),Z5580,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3094,(R (R Z7040 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z599 76),Z4140,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u100 Z1750 100),(R Z5087 u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2527 113),Z5860,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7193 u18 18) u82 82),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,(R (R Z7291 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z941,Z4366,Z941,Z941⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5292 u84 84) u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2777,Z6565,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z238 65),Z3713,(R (R Z7713 u94 94) u104 104),(R u65 Z238 65)⟩,⟨Z1274,(R Z4654 u106 106),Z1274,Z1274⟩,⟨Z2152,(R Z5411 u86 86),Z2152,Z2152⟩,⟨Z2981,(R (R Z6901 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R Z7822 u104 104),(R u1 Z415 1)⟩,⟨Z1447,Z4846,Z1447,Z1447⟩,⟨Z2348,Z5677,Z2348,Z2348⟩,⟨Z3115,Z7108,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4189 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1846 100),(R Z5131 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2544 49),(R Z6024 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R (R Z7222 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,Z7394,(R u65 Z63 65)⟩,⟨Z1045,Z4416,Z1045,Z1045⟩,⟨(R Z2027 u104 104),(R (R Z5320 u86 86) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z272,Z3758,Z7736,Z272⟩,⟨Z1304,(R Z4751 u84 84),Z1304,Z1304⟩,⟨(R Z2211 u47 47),Z5512,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3015 u106 106),Z6936,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z466,(R Z3982 u84 84),(R Z7842 u118 118),Z466⟩,⟨Z1506,(R Z4886 u106 106),Z1506,Z1506⟩,⟨Z2365,(R Z5797 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3138 63),Z7146,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z688,(R Z4232 u84 84),Z688,Z688⟩,⟨Z1871,(R Z5173 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7613 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4466,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2086,(R Z5343 u86 86),Z2086,Z2086⟩,⟨(R u88 Z2892 88),Z6738,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3799,Z7756,(R u15 Z302 15)⟩,⟨Z1356,(R Z4776 u84 84),Z1356,Z1356⟩,⟨Z2242,(R Z5559 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3057 127),Z7011,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4038,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5066 u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5826,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3186,(R (R Z7175 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4266 u86 86),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1920,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1920,Z1920⟩,⟨Z2678,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2678,Z2678⟩,⟨Z3351,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R (R Z7279 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4318,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,(R Z5246 u84 84),Z1941,Z1941⟩,⟨(R Z2750 u118 118),Z6464,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3683,Z7684,(R u1 Z199 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4617,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2140,(R Z5394 u86 86),Z2140,Z2140⟩,⟨Z2961,(R (R Z6832 u94 94) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z3858,(R Z7802 u104 104),(R Z374 u24 24)⟩,⟨Z1403,Z4817,Z1403,Z1403⟩,⟨Z2327,Z5595,Z2327,Z2327⟩,⟨Z3099,(R (R Z7044 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z606 76),Z4155,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1782,Z5101,Z1782,Z1782⟩,⟨(R u113 Z2531 113),Z5882,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3514,(R Z7321 u94 94),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4374,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R (R Z5297 u84 84) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2808 63),Z6580,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z255,Z3722,(R Z7718 u94 94),Z255⟩,⟨Z1285,(R Z4672 u106 106),Z1285,Z1285⟩,⟨Z2156,Z5422,Z2156,Z2156⟩,⟨Z2988,(R (R Z6907 u18 18) u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7826 u104 104),(R u65 Z434 65)⟩,⟨Z1470,(R Z4869 u106 106),Z1470,Z1470⟩,⟨(R u48 Z2352 48),(R Z5690 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3119,(R Z7123 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4194 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1853 100),(R Z5158 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2569 113),Z6068,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3260 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7417,(R u65 Z70 65)⟩,⟨Z1063,Z4420,Z1063,Z1063⟩,⟨Z2033,(R Z5325 u86 86),Z2033,Z2033⟩,⟨(R u127 Z2850 127),(R Z6668 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z282,Z3762,Z7742,Z282⟩,⟨(R Z1314 u18 18),Z4759,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2217,Z5520,Z2217,Z2217⟩,⟨(R u63 Z3019 63),(R Z6980 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z481 u12 12),Z3992,Z7850,(R Z481 u12 12)⟩,⟨Z1510,Z4892,Z1510,Z1510⟩,⟨Z2373,Z5804,Z2373,Z2373⟩,⟨(R u127 Z3151 127),(R Z7154 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,(R Z4242 u84 84),Z692,Z692⟩,⟨Z1892,Z5180,Z1892,Z1892⟩,⟨(R u113 Z2636 113),Z6156,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z7630 u118 118),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z4484,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,(R Z5350 u86 86),Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3816,Z7762,(R u15 Z315 15)⟩,⟨Z1366,(R Z4782 u84 84),Z1366,Z1366⟩,⟨(R u48 Z2254 48),Z5565,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3068,(R Z7017 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4048,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z5836,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3196,(R (R Z7179 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),(R Z4282 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1925,(R (R Z5206 u84 84) u86 86),Z1925,Z1925⟩,⟨(R u100 Z2685 100),(R (R Z6224 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3359,(R (R Z7260 u18 18) u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R (R Z7283 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4340,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1948,(R Z5277 u84 84),Z1948,Z1948⟩,⟨Z2766,(R Z6488 u118 118),Z2766,Z2766⟩⟩,⟨⟨Z218,Z3697,(R Z7691 u94 94),Z218⟩,⟨Z1239,Z4632,Z1239,Z1239⟩,⟨Z2144,(R (R Z5398 u86 86) u106 106),Z2144,Z2144⟩,⟨Z2969,(R Z6863 u104 104),Z2969,Z2969⟩⟩,⟨⟨(R Z378 u24 24),Z3866,Z7811,(R Z378 u24 24)⟩,⟨(R u76 Z1423 76),Z4821,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2339,(R Z5632 u106 106),Z2339,Z2339⟩,⟨Z3107,(R (R Z7049 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4164 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1788 u36 36),Z5110,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2535 113),Z5960,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3240 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7348 u94 94),Z35⟩,⟨Z979,Z4392,Z979,Z979⟩,⟨(R Z2001 u47 47),(R Z5304 u84 84),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z2820 63),Z6608,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z262,Z3730,(R Z7724 u94 94),Z262⟩,⟨Z1289,Z4692,Z1289,Z1289⟩,⟨Z2162,(R Z5436 u106 106),Z2162,Z2162⟩,⟨Z2992,(R (R Z6912 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z3914,(R (R Z7830 u104 104) u118 118),(R u65 Z446 65)⟩,⟨Z1492,(R Z4876 u106 106),Z1492,Z1492⟩,⟨Z2356,Z5706,Z2356,Z2356⟩,⟨Z3123,Z7129,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z658 79),(R Z4202 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1860 100),Z5163,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2596 49),Z6084,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z7475,(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),Z4440,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,(R Z5332 u86 86),Z2040,Z2040⟩,⟨Z2860,Z6688,Z2860,Z2860⟩⟩,⟨⟨Z291,Z3767,Z7747,Z291⟩,⟨Z1330,Z4763,Z1330,Z1330⟩,⟨Z2229,Z5531,Z2229,Z2229⟩,⟨(R u63 Z3036 63),(R Z6988 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4000,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1520,Z4902,Z1520,Z1520⟩,⟨Z2394,Z5814,Z2394,Z2394⟩,⟨(R u127 Z3162 127),Z7160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,(R Z4246 u84 84),Z696,Z696⟩,⟨Z1899,Z5191,Z1899,Z1899⟩,⟨Z2656,(R (R Z6176 u18 18) u82 82),Z2656,Z2656⟩,⟨Z3322,(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z147,Z3647,(R (R Z7641 u94 94) u118 118),Z147⟩,⟨(R u88 Z1159 88),Z4502,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2108,(R (R Z5356 u86 86) u106 106),Z2108,Z2108⟩,⟨(R u49 Z2929 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3827,(R Z7776 u104 104),(R u79 Z334 79)⟩,⟨Z1375,(R Z4790 u86 86),Z1375,Z1375⟩,⟨(R u76 Z2278 76),(R Z5570 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3080,Z7026,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z550 79),(R Z4126 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R Z5076 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2510 49),(R Z5842 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R (R Z7183 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),(R Z4294 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1929,(R Z5220 u84 84),Z1929,Z1929⟩,⟨Z2700,(R Z6268 u104 104),Z2700,Z2700⟩,⟨Z3378,(R (R Z7267 u18 18) u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R (R Z7287 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z925,Z4358,Z925,Z925⟩,⟨Z1959,(R Z5284 u84 84),Z1959,Z1959⟩,⟨Z2773,(R Z6544 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3704,(R (R Z7695 u94 94) u118 118),(R u65 Z227 65)⟩,⟨Z1265,Z4644,Z1265,Z1265⟩,⟨Z2148,(R Z5405 u86 86),Z2148,Z2148⟩,⟨Z2977,(R (R Z6884 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3874,Z7816,(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z4832,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2343,Z5650,Z2343,Z2343⟩,⟨Z3111,Z7058,Z3111,Z3111⟩⟩,⟨⟨Z618,Z4178,Z618,Z618⟩,⟨(R u100 Z1798 100),Z5118,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2540 113),(R Z6004 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3539,(R Z7363 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z4404,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2016,(R Z5312 u84 84),Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z268,Z3738,(R (R Z7732 u94 94) u118 118),Z268⟩,⟨Z1295,Z4724,Z1295,Z1295⟩,⟨Z2197,(R Z5481 u106 106),Z2197,Z2197⟩,⟨Z3009,(R (R Z6916 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),Z3950,Z7836,(R u65 Z452 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4881,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u48 Z2361 48),Z5791,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3127 63),Z7133,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R Z4220 u84 84),Z671,Z671⟩,⟨(R (R u100 Z1867 100) u104 104),Z5167,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2621 113),Z6108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7234 u18 18) u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3603,(R (R Z7581 u94 94) u104 104),(R u1 Z104 1)⟩,⟨Z1085,Z4458,Z1085,Z1085⟩,⟨(R u48 Z2050 48),(R Z5337 u86 86),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2882 u24 24),Z6715,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z297 u86 86),Z3774,(R (R Z7752 u104 104) u118 118),(R Z297 u86 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4768 u84 84) u86 86),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2237,Z5554,Z2237,Z2237⟩,⟨(R u127 Z3049 127),Z6997,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4020,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5059 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2398 u112 112),(R Z5820 u106 106),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3166 127),Z7169,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4258 u86 86),Z706,Z706⟩,⟨Z1906,(R (R Z5195 u84 84) u86 86),Z1906,Z1906⟩,⟨Z2665,(R (R Z6196 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3327,(R (R Z7251 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3663,(R Z7650 u118 118),(R (R Z165 u12 12) u36 36)⟩,⟨Z1167,Z4510,Z1167,Z1167⟩,⟨(R Z2130 u106 106),(R (R Z5383 u86 86) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7786,(R u79 Z343 79)⟩,⟨(R Z1388 u95 95),(R Z4794 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2302,Z5575,Z2302,Z2302⟩,⟨Z3087,Z7033,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),Z4132,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1734 u36 36),(R Z5082 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2518 49),(R Z5850 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R (R Z7187 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z750 79),(R Z4303 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,(R (R Z5228 u84 84) u106 106),Z1933,Z1933⟩,⟨(R u49 Z2712 49),Z6332,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3395,(R (R Z7271 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4312 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1938,(R Z5234 u84 84),Z1938,Z1938⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3675,(R Z7672 u104 104),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4604,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2137,(R Z5389 u86 86),Z2137,Z2137⟩,⟨(R u113 Z2955 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z360,Z3848,(R Z7798 u104 104),Z360⟩,⟨Z1394,(R Z4806 u106 106),Z1394,Z1394⟩,⟨(R Z2318 u47 47),Z5584,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3095,(R (R Z7041 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z600 76),Z4142,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u100 Z1751 100),Z5088,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2528 113),Z5861,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7194 u18 18) u82 82),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u65 Z26 65)⟩,⟨Z960,Z4368,Z960,Z960⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5293 u84 84) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2778,Z6568,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R (R Z7714 u94 94) u104 104),(R u65 Z239 65)⟩,⟨Z1280,(R Z4656 u106 106),Z1280,Z1280⟩,⟨Z2153,(R Z5415 u86 86),Z2153,Z2153⟩,⟨Z2984,(R (R Z6902 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R Z7823 u104 104),(R u1 Z421 1)⟩,⟨Z1452,Z4847,Z1452,Z1452⟩,⟨(R u48 Z2349 48),Z5684,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3116,Z7112,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4190 u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1847 100),Z5135,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2546 49),Z6028,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R Z7395 u118 118),(R u65 Z65 65)⟩,⟨Z1046,Z4417,Z1046,Z1046⟩,⟨(R Z2028 u104 104),(R Z5321 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6652 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z273,Z3759,Z7737,Z273⟩,⟨Z1307,(R Z4752 u86 86),Z1307,Z1307⟩,⟨(R Z2212 u47 47),(R Z5514 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3016 u106 106),(R Z6939 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z476,(R Z3984 u84 84),(R Z7844 u118 118),Z476⟩,⟨Z1507,(R Z4887 u106 106),Z1507,Z1507⟩,⟨Z2366,(R Z5799 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3139 63),Z7151,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z689,(R Z4234 u84 84),Z689,Z689⟩,⟨Z1873,(R Z5175 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2633 113),(R Z6144 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7614 u104 104),(R u65 Z126 65)⟩,⟨Z1129,Z4468,Z1129,Z1129⟩,⟨Z2087,(R (R Z5345 u86 86) u106 106),Z2087,Z2087⟩,⟨(R u88 Z2903 88),Z6742,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3800,Z7758,(R u15 Z305 15)⟩,⟨Z1357,(R (R Z4777 u84 84) u106 106),Z1357,Z1357⟩,⟨(R u48 Z2243 48),Z5561,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3061 127),Z7012,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4040,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2465 48),Z5829,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3188,(R (R Z7176 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4268 u86 86),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1922,(R (R Z5202 u84 84) u86 86),Z1922,Z1922⟩,⟨(R u100 Z2679 100),(R (R Z6212 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3352,(R (R Z7256 u18 18) u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R (R Z7280 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4320,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,(R Z5255 u84 84),Z1942,Z1942⟩,⟨Z2755,(R Z6468 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R Z7687 u118 118),(R u1 Z200 1)⟩,⟨Z1235,Z4620,Z1235,Z1235⟩,⟨Z2141,(R Z5395 u86 86),Z2141,Z2141⟩,⟨Z2965,(R Z6835 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z375,Z3860,Z7804,Z375⟩,⟨Z1409,Z4818,Z1409,Z1409⟩,⟨Z2328,(R Z5618 u106 106),Z2328,Z2328⟩,⟨Z3101,(R (R (R Z7046 u18 18) u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z607 76),Z4156,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1783,Z5106,Z1783,Z1783⟩,⟨(R u113 Z2532 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7328,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4376,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,(R Z5300 u84 84),Z1978,Z1978⟩,⟨(R u63 Z2811 63),Z6584,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3725,(R Z7719 u94 94),Z258⟩,⟨Z1286,Z4676,Z1286,Z1286⟩,⟨Z2157,(R Z5424 u106 106),Z2157,Z2157⟩,⟨Z2989,(R (R Z6908 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R Z7827 u104 104),(R u65 Z437 65)⟩,⟨Z1471,Z4873,Z1471,Z1471⟩,⟨Z2353,(R Z5692 u106 106),Z2353,Z2353⟩,⟨Z3120,(R (R Z7126 u94 94) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z648 79),(R Z4196 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1854 100),Z5159,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2570 113),Z6072,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3575,Z7422,(R Z87 u82 82)⟩,⟨Z1064,Z4422,Z1064,Z1064⟩,⟨Z2034,(R Z5327 u86 86),Z2034,Z2034⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z3763,Z7743,Z284⟩,⟨Z1317,Z4760,Z1317,Z1317⟩,⟨Z2218,Z5523,Z2218,Z2218⟩,⟨(R u63 Z3023 63),(R Z6982 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z482 u12 12),Z3993,(R Z7851 u118 118),(R Z482 u12 12)⟩,⟨Z1517,Z4893,Z1517,Z1517⟩,⟨Z2382,Z5805,Z2382,Z2382⟩,⟨(R u127 Z3152 127),(R Z7157 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,(R Z4243 u84 84),Z693,Z693⟩,⟨Z1893,Z5184,Z1893,Z1893⟩,⟨Z2645,(R Z6164 u118 118),Z2645,Z2645⟩,⟨Z3319,(R (R (R Z7243 u18 18) u82 82) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7638 u94 94),(R u65 Z130 65)⟩,⟨Z1155,(R Z4488 u106 106),Z1155,Z1155⟩,⟨Z2104,(R Z5351 u86 86),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R Z7764 u118 118),(R u15 Z320 15)⟩,⟨Z1369,(R Z4783 u84 84),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5566 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3071,(R Z7018 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4122 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5073 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5838 u106 106),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3197,(R (R Z7180 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),(R Z4284 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1926,(R (R Z5207 u84 84) u86 86),Z1926,Z1926⟩,⟨(R u100 Z2687 100),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3366,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R (R Z7284 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4344 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1950,(R (R Z5278 u84 84) u106 106),Z1950,Z1950⟩,⟨Z2767,(R (R Z6508 u94 94) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z221 65),Z3699,(R Z7692 u94 94),(R u65 Z221 65)⟩,⟨Z1259,Z4637,Z1259,Z1259⟩,⟨Z2145,(R (R Z5400 u86 86) u106 106),Z2145,Z2145⟩,⟨Z2971,Z6870,Z2971,Z2971⟩⟩,⟨⟨(R Z379 u24 24),Z3868,(R Z7813 u118 118),(R Z379 u24 24)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z4823,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2340,(R Z5635 u106 106),Z2340,Z2340⟩,⟨Z3108,(R (R Z7050 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4168,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1789 u36 36),Z5112,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2536 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R (R Z7351 u94 94) u118 118),(R u1 Z36 1)⟩,⟨Z980,(R Z4396 u106 106),Z980,Z980⟩,⟨(R Z2002 u47 47),(R Z5305 u84 84),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z2821 63),Z6612,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z263,Z3732,(R Z7726 u94 94),Z263⟩,⟨Z1291,Z4700,Z1291,Z1291⟩,⟨Z2189,(R Z5447 u106 106),Z2189,Z2189⟩,⟨Z2998,(R (R Z6913 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),Z3926,(R Z7831 u104 104),(R u65 Z447 65)⟩,⟨Z1493,Z4877,Z1493,Z1493⟩,⟨Z2358,Z5707,Z2358,Z2358⟩,⟨Z3124,(R Z7130 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R Z4204 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1864 100),Z5164,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2597 49),(R Z6096 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7478,(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z4444 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 Z2044 48),(R (R Z5333 u86 86) u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2862,(R Z6696 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R Z294 u86 86),Z3769,(R Z7748 u104 104),(R Z294 u86 86)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4765,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2231,Z5551,Z2231,Z2231⟩,⟨(R u63 Z3037 63),Z6993,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4004,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1525,Z4903,Z1525,Z1525⟩,⟨(R (R Z2395 u106 106) u112 112),Z5816,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),Z7162,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,(R Z4250 u84 84),Z697,Z697⟩,⟨Z1900,Z5192,Z1900,Z1900⟩,⟨Z2658,(R (R Z6184 u18 18) u82 82),Z2658,Z2658⟩,⟨Z3324,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z153,Z3649,(R Z7642 u94 94),Z153⟩,⟨(R u88 Z1161 88),Z4504,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2109,(R Z5360 u86 86),Z2109,Z2109⟩,⟨(R u49 Z2930 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R Z7781 u104 104),(R u79 Z335 79)⟩,⟨Z1376,(R Z4791 u86 86),Z1376,Z1376⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5571 u106 106),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3082,Z7027,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z551 79),(R Z4127 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1729,(R Z5079 u86 86),Z1729,Z1729⟩,⟨(R u49 Z2511 49),(R Z5844 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R (R Z7184 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4296 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1930,(R Z5222 u84 84),Z1930,Z1930⟩,⟨(R u49 Z2705 49),Z6276,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3380,(R (R Z7268 u18 18) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u65 Z22 65)⟩,⟨Z926,Z4360,Z926,Z926⟩,⟨Z1968,(R Z5289 u84 84),Z1968,Z1968⟩,⟨Z2774,Z6548,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R Z7696 u94 94),(R u65 Z232 65)⟩,⟨Z1267,Z4648,Z1267,Z1267⟩,⟨Z2149,(R Z5406 u86 86),Z2149,Z2149⟩,⟨Z2978,(R Z6894 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z406,Z3875,(R Z7817 u118 118),Z406⟩,⟨(R u96 Z1433 96),Z4836,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2344,Z5651,Z2344,Z2344⟩,⟨Z3112,Z7062,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z619 15),Z4180,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1799 100),(R Z5120 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2541,Z6008,Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R Z7378 u104 104),(R u1 Z42 1)⟩,⟨Z1023,Z4410,Z1023,Z1023⟩,⟨Z2022,(R Z5313 u86 86),Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R Z6632 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z269,Z3739,Z7733,Z269⟩,⟨Z1298,Z4726,Z1298,Z1298⟩,⟨Z2203,(R Z5488 u106 106),Z2203,Z2203⟩,⟨(R Z3012 u106 106),(R Z6921 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z455,Z3954,(R Z7838 u118 118),Z455⟩,⟨(R (R Z1497 u94 94) u95 95),Z4882,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u48 Z2362 48),Z5793,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3128 63),Z7136,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,(R Z4222 u84 84),Z678,Z678⟩,⟨(R u100 Z1868 100),Z5169,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2622 113),Z6120,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3291 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R (R Z7586 u94 94) u118 118),(R u65 Z115 65)⟩,⟨Z1086,Z4460,Z1086,Z1086⟩,⟨(R Z2053 u36 36),(R Z5338 u86 86),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2883 u24 24),Z6728,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z298 u86 86),Z3793,(R Z7753 u104 104),(R Z298 u86 86)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4770 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2238,Z5556,Z2238,Z2238⟩,⟨(R u127 Z3050 127),(R Z6999 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4024 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5061 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z5821 u106 106),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3175,(R Z7170 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z715,(R Z4260 u86 86),Z715,Z715⟩,⟨Z1912,(R (R Z5196 u84 84) u86 86),Z1912,Z1912⟩,⟨(R Z2668 u36 36),(R (R Z6200 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3328,(R (R Z7252 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3665,Z7651,(R (R Z166 u12 12) u36 36)⟩,⟨Z1171,Z4512,Z1171,Z1171⟩,⟨(R Z2131 u106 106),(R Z5384 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7790,(R u79 Z344 79)⟩,⟨(R Z1389 u95 95),(R Z4796 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2303,Z5576,Z2303,Z2303⟩,⟨Z3091,(R Z7036 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z593 76),Z4134,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1735 u36 36),(R Z5083 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2524 49),(R Z5851 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3224 u118 118),(R (R Z7190 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4304 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R Z5229 u84 84),Z1934,Z1934⟩,⟨(R u49 Z2717 49),Z6348,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3397,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R (R (R Z7277 u18 18) u82 82) u104 104),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4314,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1939,(R Z5244 u84 84),Z1939,Z1939⟩,⟨(R u113 Z2744 113),Z6456,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3680,Z7677,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1218 88),Z4612,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2138,(R (R Z5390 u86 86) u106 106),Z2138,Z2138⟩,⟨(R u113 Z2956 113),(R Z6777 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z3854,(R Z7799 u104 104),Z364⟩,⟨Z1396,Z4813,Z1396,Z1396⟩,⟨(R Z2319 u47 47),Z5585,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3096,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z601 76),Z4144,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1763 u106 106),Z5093,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2529 113),Z5867,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R (R Z7195 u18 18) u82 82) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3508,(R Z7296 u94 94),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z4370,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z5295 u84 84) u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2779,Z6572,Z2779,Z2779⟩⟩,⟨⟨Z247,Z3718,(R (R Z7715 u94 94) u104 104),Z247⟩,⟨Z1282,(R Z4664 u106 106),Z1282,Z1282⟩,⟨Z2154,(R Z5416 u86 86),Z2154,Z2154⟩,⟨Z2986,(R (R Z6905 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7824 u104 104),(R u1 Z424 1)⟩,⟨Z1454,Z4848,Z1454,Z1454⟩,⟨(R u48 Z2350 48),Z5686,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3117,Z7117,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4191 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1848 100),Z5136,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2547 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R Z7412 u94 94),(R u65 Z66 65)⟩,⟨Z1048,Z4418,Z1048,Z1048⟩,⟨Z2029,(R Z5322 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6656,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3760,Z7740,Z275⟩,⟨(R Z1310 u18 18),Z4754,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2214 u47 47),Z5518,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3017 u106 106),Z6972,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z478,(R Z3988 u86 86),Z7845,Z478⟩,⟨Z1508,(R Z4888 u106 106),Z1508,Z1508⟩,⟨Z2367,(R Z5800 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3140 63),(R Z7152 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R Z4236 u84 84),Z690,Z690⟩,⟨Z1880,(R Z5176 u106 106),Z1880,Z1880⟩,⟨(R u113 Z2634 113),Z6148,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7628 u118 118),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),Z4478,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2089,(R Z5346 u86 86),Z2089,Z2089⟩,⟨(R (R Z2906 u104 104) u118 118),Z6747,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7759,(R u15 Z308 15)⟩,⟨Z1363,(R Z4778 u84 84),Z1363,Z1363⟩,⟨Z2245,Z5563,Z2245,Z2245⟩,⟨(R u127 Z3062 127),(R Z7014 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4044,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2469 48),Z5831,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3194,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z4278 u86 86),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1923,(R (R Z5203 u84 84) u86 86),Z1923,Z1923⟩,⟨(R u100 Z2681 100),(R (R Z6216 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3353,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R (R (R Z7281 u18 18) u82 82) u118 118),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4322,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,(R Z5256 u84 84),Z1943,Z1943⟩,⟨Z2757,Z6472,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z201 1),Z3686,(R Z7689 u94 94),(R u1 Z201 1)⟩,⟨Z1236,(R Z4624 u106 106),Z1236,Z1236⟩,⟨Z2142,(R Z5396 u86 86),Z2142,Z2142⟩,⟨Z2966,Z6842,Z2966,Z2966⟩⟩,⟨⟨(R Z376 u24 24),Z3861,Z7807,(R Z376 u24 24)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z4819 u106 106),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2329,Z5629,Z2329,Z2329⟩,⟨Z3105,(R (R Z7047 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z611 76),Z4160,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1786 u36 36),Z5107,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2533 113),Z5922,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7336 u104 104),(R u65 Z32 65)⟩,⟨Z969,Z4386,Z969,Z969⟩,⟨Z1989,(R Z5301 u84 84),Z1989,Z1989⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z259,Z3726,(R Z7722 u94 94),Z259⟩,⟨Z1287,Z4684,Z1287,Z1287⟩,⟨Z2158,Z5429,Z2158,Z2158⟩,⟨Z2990,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R (R Z7828 u104 104) u118 118),(R u65 Z440 65)⟩,⟨Z1490,Z4874,Z1490,Z1490⟩,⟨Z2354,Z5695,Z2354,Z2354⟩,⟨Z3121,(R Z7127 u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z656 79),(R Z4198 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1858 100),Z5160,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2575 113),(R Z6076 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3264,(R (R Z7228 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R (R Z7437 u94 94) u104 104),Z88⟩,⟨(R Z1070 u86 86),Z4424,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2038 48),(R Z5328 u86 86),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2855,Z6676,Z2855,Z2855⟩⟩,⟨⟨Z286,Z3764,Z7744,Z286⟩,⟨Z1318,(R Z4761 u106 106),Z1318,Z1318⟩,⟨Z2219,Z5529,Z2219,Z2219⟩,⟨(R u63 Z3024 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u12 12),Z3995,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1518,Z4897,Z1518,Z1518⟩,⟨Z2383,Z5808,Z2383,Z2383⟩,⟨(R u127 Z3153 127),Z7158,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R Z4244 u84 84),Z694,Z694⟩,⟨Z1894,Z5186,Z1894,Z1894⟩,⟨Z2647,Z6168,Z2647,Z2647⟩,⟨Z3320,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R Z7639 u94 94),Z139⟩,⟨(R u88 Z1156 88),Z4492,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2105,(R Z5354 u86 86),Z2105,Z2105⟩,⟨(R u49 Z2926 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7765,(R u79 Z328 79)⟩,⟨Z1370,(R Z4785 u86 86),Z1370,Z1370⟩,⟨(R u100 Z2276 100),(R Z5567 u106 106),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3073,(R (R Z7020 u104 104) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4124 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5074 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z5840 u106 106),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3198,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4288 u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1927,(R (R Z5215 u84 84) u106 106),Z1927,Z1927⟩,⟨(R u100 Z2690 100),(R (R Z6232 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3372,(R (R Z7264 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R (R (R Z7285 u18 18) u82 82) u118 118),(R u65 Z19 65)⟩,⟨Z917,Z4348,Z917,Z917⟩,⟨Z1955,(R Z5282 u84 84),Z1955,Z1955⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3701,(R Z7693 u94 94),(R u65 Z225 65)⟩,⟨Z1260,Z4638,Z1260,Z1260⟩,⟨Z2146,(R (R Z5401 u86 86) u106 106),Z2146,Z2146⟩,⟨Z2972,Z6873,Z2972,Z2972⟩⟩,⟨⟨(R u88 Z382 88),Z3871,Z7814,(R u88 Z382 88)⟩,⟨(R u96 Z1427 96),Z4824,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2341,(R Z5636 u106 106),Z2341,Z2341⟩,⟨Z3109,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4170,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u100 Z1796 100),Z5113,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2537 113),Z5980,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,Z7356,(R u1 Z37 1)⟩,⟨Z990,Z4400,Z990,Z990⟩,⟨(R Z2003 u47 47),(R Z5310 u84 84),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2823 63),Z6616,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z264,Z3733,(R Z7729 u94 94),Z264⟩,⟨Z1292,Z4704,Z1292,Z1292⟩,⟨Z2191,Z5453,Z2191,Z2191⟩,⟨Z3002,(R (R Z6914 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z3938,(R (R Z7832 u104 104) u118 118),(R u65 Z449 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z4878,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u48 Z2359 48),(R Z5789 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3125 63),Z7131,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4206 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5165 u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2598 49),Z6100,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7485,(R u1 Z92 1)⟩,⟨Z1075,Z4448,Z1075,Z1075⟩,⟨(R u48 Z2045 48),(R Z5334 u86 86),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,(R Z6712 u118 118),Z2865,Z2865⟩⟩,⟨⟨Z295,Z3771,(R Z7749 u104 104),Z295⟩,⟨(R (R Z1336 u82 82) u94 94),Z4766,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2235,(R Z5552 u106 106),Z2235,Z2235⟩,⟨Z3042,(R Z6994 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z488 76),Z4016,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5057 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5817 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z7163,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,(R Z4252 u84 84),Z702,Z702⟩,⟨Z1901,(R (R Z5193 u84 84) u86 86),Z1901,Z1901⟩,⟨Z2660,(R (R Z6188 u18 18) u82 82),Z2660,Z2660⟩,⟨Z3325,(R (R Z7249 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3651,(R Z7645 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),Z4506,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,(R Z5361 u86 86),Z2122,Z2122⟩,⟨(R u49 Z2932 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7782,(R u79 Z340 79)⟩,⟨Z1381,(R (R Z4792 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2295,Z5572,Z2295,Z2295⟩,⟨Z3085,(R Z7029 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R Z4128 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1730,(R Z5080 u86 86),Z1730,Z1730⟩,⟨(R u49 Z2514 49),(R Z5845 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R (R Z7185 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z747 79),(R Z4301 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,(R Z5223 u84 84),Z1931,Z1931⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3392,(R (R Z7269 u18 18) u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7289 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z937,Z4362,Z937,Z937⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5290 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2775,Z6552,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R Z7700 u94 94),(R u65 Z233 65)⟩,⟨Z1268,(R Z4649 u106 106),Z1268,Z1268⟩,⟨Z2150,(R Z5409 u86 86),Z2150,Z2150⟩,⟨Z2979,Z6896,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R Z7818 u104 104),(R u1 Z408 1)⟩,⟨(R u76 Z1436 76),Z4837,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2345,Z5652,Z2345,Z2345⟩,⟨Z3113,Z7063,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z620 15),Z4184,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1800 100),Z5124,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2542 49),Z6012,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R Z7382 u104 104),(R u1 Z44 1)⟩,⟨Z1025,Z4412,Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z5315 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6636 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z270,Z3745,(R Z7734 u104 104),Z270⟩,⟨Z1300,Z4728,Z1300,Z1300⟩,⟨Z2204,(R Z5492 u106 106),Z2204,Z2204⟩,⟨Z3013,Z6927,Z3013,Z3013⟩⟩,⟨⟨Z459,Z3980,Z7839,Z459⟩,⟨(R Z1499 u95 95),(R Z4883 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2363 48),Z5794,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3136 63),Z7139,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z684,(R Z4224 u84 84),Z684,Z684⟩,⟨(R (R u100 Z1869 100) u104 104),Z5171,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2623 113),Z6132,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7601,(R u65 Z116 65)⟩,⟨Z1096,Z4462,Z1096,Z1096⟩,⟨Z2083,(R Z5339 u86 86),Z2083,Z2083⟩,⟨(R Z2884 u24 24),(R (R Z6731 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z299 u86 86),Z3794,Z7754,(R Z299 u86 86)⟩,⟨Z1341,(R Z4771 u84 84),Z1341,Z1341⟩,⟨Z2240,Z5557,Z2240,Z2240⟩,⟨(R u127 Z3051 127),Z7000,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4028,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R Z5064 u84 84),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,Z7171,Z3177,Z3177⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z4262 u86 86),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1918,(R (R Z5199 u84 84) u86 86),Z1918,Z1918⟩,⟨(R Z2670 u36 36),(R (R Z6204 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3335,(R (R Z7253 u18 18) u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3668,(R Z7668 u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨Z1174,Z4592,Z1174,Z1174⟩,⟨(R Z2133 u106 106),(R Z5385 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,Z7793,(R u79 Z346 79)⟩,⟨(R Z1390 u95 95),(R Z4797 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2312,Z5578,Z2312,Z2312⟩,⟨Z3092,(R (R Z7037 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z594 76),Z4136,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1736 u36 36),(R Z5085 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2525 113),(R Z5852 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z7191 u18 18) u82 82) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4306 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1935,(R Z5230 u84 84),Z1935,Z1935⟩,⟨(R u49 Z2719 49),Z6412,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3399,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36345 ok36345)
