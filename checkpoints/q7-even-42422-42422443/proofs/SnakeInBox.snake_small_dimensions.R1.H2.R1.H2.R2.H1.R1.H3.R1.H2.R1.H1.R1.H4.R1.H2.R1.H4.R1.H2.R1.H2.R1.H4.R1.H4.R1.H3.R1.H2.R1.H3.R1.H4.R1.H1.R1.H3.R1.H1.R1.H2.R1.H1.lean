import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s23448 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136349643374616) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 891817741928415288) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441649815) (lf 972878685990748202) (lf 119311441649815) (lf 119311441649815)) (lf 141304224653501)) (node (node (lf 702640716170477700) (lf 1753174) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308953267) (lf 1099005860212703327) (lf 16308953267) (lf 16308953267)) (node (lf 1990891) (lf 9003056046445689634876) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 5838675991) (lf 105012488036360) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184537) (lf 8560199052099731406856) (lf 136902151184537) (lf 136902151184537)) (lf 7584210991) (lf 3457359)) (node (node (lf 103914386186389) (lf 860288693830090772) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023044231) (lf 7453331363877431509012) (lf 127008023044231) (lf 127008023044231)) (lf 16712130803) (lf 9297861653864642740240))) (node (node (node (lf 1105927) (lf 8264961085922410414108) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 103360469106748) (lf 1908903) (lf 1908903)) (node (lf 136354006220952) (lf 9002902918560800620594) (lf 136354006220952) (lf 136354006220952)) (lf 909407)) (node (node (lf 7600842263877932630150) (lf 138554572243056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187365) (lf 8559955857719852957704) (lf 16443187365) (lf 16443187365)) (node (lf 15638257831) (lf 1098993765584699474) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 860290892048072712) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 972858892767887372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1657395039200723052) (lf 3473761)) (node (node (lf 221207) (lf 860280998322323492) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 118757188665364) (lf 120410416439435) (lf 120410416439435)) (lf 13872528070710125199416) (lf 9297996761853464100880))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 102266259726474) (lf 945866978798223434) (lf 102266259726474) (lf 102266259726474)) (node (lf 6241869853) (lf 891813887463702584) (lf 6241869853) (lf 6241869853)) (lf 8658067569)) (node (node (lf 10805715081) (lf 7600923351756606799930) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407757334) (lf 972870987127537672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8255283307) (lf 3506479)) (node (node (lf 7969714099905612644488) (lf 1098953083654496264) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091067) (lf 972886380558991372) (lf 16980091067) (lf 16980091067)) (lf 2105585) (lf 3506545)) (node (node (lf 1564815) (lf 1098983323445657636) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 972886382169604132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445854497302812360888) (lf 8264843990133075312664))) (node (node (node (lf 11476770955) (lf 105565599039546) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 14496292956) (lf 131403384971431) (lf 131403384971431)) (node (lf 1585337444088922204) (lf 8707908139066776682552) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17248952545)) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732695576) (lf 8560117987306438590472) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 68727060930667) (lf 3440961)) (node (node (lf 12550627467) (lf 118756651819020) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 8560027921910960783380) (lf 1581121) (lf 1581121)) (lf 9224480056519836713138) (lf 3539325)) (node (node (lf 15100813469) (lf 118760074985514) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970954113170) (lf 9002812839971183280166) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16846250171) (lf 7084369463003828371480)))) (node (node (node (node (lf 1138821) (lf 102265050841116) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 105015709237304) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 135804116066455) (lf 972886382572257322) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606975676)) (node (node (lf 85771571798148) (lf 2031736) (lf 85771571798148) (lf 85771571798148)) (node (lf 12685090995) (lf 6936606350433440595976) (lf 12685090995) (lf 12685090995)) (node (lf 16443613413) (lf 1044943972181180486) (lf 16443613413) (lf 16443613413)) (lf 3490065)) (node (node (lf 12282175639) (lf 127556167467103) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 9002956938666584981512) (lf 67623924949035) (lf 67623924949035)) (lf 16175194343) (lf 3342675)) (node (node (lf 103914654638221) (lf 891794096455729172) (lf 103914654638221) (lf 103914654638221)) (node (lf 126458200121478) (lf 8560136008302017871892) (lf 126458200121478) (lf 126458200121478)) (lf 16577880279) (lf 105562780467216))) (node (node (node (lf 2617434119) (lf 7600923335263932383260) (lf 2617434119) (lf 2617434119)) (node (lf 1908901) (lf 909835989198389318) (lf 1908901) (lf 1908901)) (node (lf 104576584825608357357961242) (lf 1044953872751984690) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105583)) (node (node (lf 1224988445433233416) (lf 117659421818926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443220117) (lf 7305649318299359805448) (lf 16443220117) (lf 16443220117)) (node (lf 16577781927) (lf 127557845188700) (lf 16577781927) (lf 16577781927)) (lf 3195173)) (node (node (lf 119307280507029) (lf 909801897895477256) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 972870987395973132) (lf 1548349) (lf 1548349)) (lf 16175194349) (lf 3162467)) (node (node (lf 778255) (lf 846766896274964516) (lf 778255) (lf 778255)) (node (lf 128656686538890) (lf 1062930883168403476) (lf 128656686538890) (lf 128656686538890)) (lf 136905775456473) (lf 9298023783451228373008))) (node (node (node (lf 10268778631) (lf 113261375242286) (lf 10268778631) (lf 10268778631)) (node (lf 1053944579064422538) (lf 1044946171204460618) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725987057693) (lf 972888582535069752) (lf 68725987057693) (lf 68725987057693)) (lf 8658034785)) (node (node (lf 3422740499) (lf 113262583201856) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 7305712368694143107080) (lf 135801968320663) (lf 135801968320663)) (lf 7181262891) (lf 3359031)) (node (node (lf 7969822190145161560200) (lf 738667311078342668) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 139101174472861) (lf 9002902897670079692812) (lf 139101174472861) (lf 139101174472861)) (lf 7986896947) (lf 3252619)) (node (node (lf 2214830097) (lf 945847187588923430) (lf 2214830097) (lf 2214830097)) (node (lf 15034073232) (lf 9002902910864219226148) (lf 15034073232) (lf 15034073232)) (lf 9445854496202495295672) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 123157785346106) (lf 11476885643) (lf 11476885643)) (node (lf 1974447) (lf 129756868477023) (lf 1974447) (lf 1974447)) (node (lf 17248821465) (lf 8560181066288524214332) (lf 17248821465) (lf 17248821465)) (lf 3162371)) (node (node (lf 1243008891927830546) (lf 123159664394326) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16711622839) (lf 7748479262460251439112) (lf 16711622839) (lf 16711622839)) (lf 200119438647402) (lf 3547567)) (node (node (lf 1286173) (lf 1044912086343999500) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 9002776801278559600660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1675407239156768882) (lf 3506559)) (node (node (lf 15100813457) (lf 1062954526829281322) (lf 15100813457) (lf 15100813457)) (node (lf 7852417045) (lf 891803991859052582) (lf 7852417045) (lf 7852417045)) (lf 68727732084845) (lf 7084387477402337886232)))) (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 1098983324787834936) (lf 12282290311) (lf 12282290311)) (node (lf 9076798002144061472918) (lf 8560199070791429079082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056891)) (node (node (lf 5301985295) (lf 138552290541646) (lf 5301985295) (lf 5301985295)) (node (lf 12685041813) (lf 8559919828922833928200) (lf 12685041813) (lf 12685041813)) (node (lf 1892455) (lf 9003074066341757288518) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 12282159239) (lf 666607518017028104) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 1098997065461956616) (lf 103916399648923) (lf 103916399648923)) (lf 16040943791) (lf 3473751)) (node (node (lf 846764701413228692) (lf 118757188689940) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 860169) (lf 891794096254402580) (lf 860169) (lf 860169)) (lf 16577650871) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (node (lf 1908873) (lf 118760544133190) (lf 1908873) (lf 1908873)) (node (lf 138003407790235) (lf 9003056040948131495986) (lf 138003407790235) (lf 138003407790235)) (lf 2056383)) (node (node (lf 9731956877) (lf 9297996782744185028662) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675520901268) (lf 8707601867903835865096) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8121098345) (lf 1099005866923688040) (lf 8121098345) (lf 8121098345)) (lf 3326245)) (node (node (lf 101715631349909) (lf 118756383383560) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311901) (lf 9002812825677532119052) (lf 68723839311901) (lf 68723839311901)) (lf 1974511) (lf 3244397)) (node (node (lf 1319055) (lf 945860936114782244) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339945998) (lf 9002812838871671652388) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141303956283577) (lf 131951059927056))) (node (node (node (lf 1138699) (lf 138550143057966) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 115461539463250) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778331) (lf 9002956965054864048184) (lf 778331) (lf 778331)) (lf 8657838145)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8707664918298619166728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906726059) (lf 3326265)) (node (node (lf 6107144219) (lf 860288693293219852) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1098997065730392076) (lf 532543) (lf 532543)) (lf 16846332147) (lf 3473785)) (node (node (lf 4362346521) (lf 1044940128051331110) (lf 4362346521) (lf 4362346521)) (node (lf 16107962512) (lf 1044953871812460580) (lf 16107962512) (lf 16107962512)) (lf 8255135803) (lf 1245208))) (node (node (node (lf 1155085) (lf 1572928) (lf 1155085) (lf 1155085)) (node (lf 131954281660560) (lf 127550328922204) (lf 131954281660560) (lf 131954281660560)) (node (lf 942183) (lf 8560235109484052758588) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 86321931657349) (lf 123159932829786) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581241) (lf 8707709954294892953608) (lf 1581241) (lf 1581241)) (lf 1135039063399416036) (lf 3342663)) (node (node (lf 51129237020685) (lf 1098955282677751820) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559201) (lf 7453313349478921994260) (lf 12953559201) (lf 12953559201)) (lf 139104933028069) (lf 7084234350616960499728)) (node (node (lf 2392101) (lf 118760075051058) (lf 2392101) (lf 2392101)) (node (lf 958485) (lf 118758396624934) (lf 958485) (lf 958485)) (lf 68727329235005) (lf 8265006119719660945432)))) (node (node (node (node (lf 10000375941) (lf 7084333436405832597532) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 945860937725395004) (lf 11208532105) (lf 11208532105)) (node (lf 136903762043033) (lf 1044953872215113770) (lf 136903762043033) (lf 136903762043033)) (lf 1007727)) (node (node (lf 13892706443) (lf 131956428636256) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 7305577260705321746440) (lf 16443138197) (lf 16443138197)) (node (lf 6912794663) (lf 118761349414994) (lf 6912794663) (lf 6912794663)) (lf 3473693)) (node (node (lf 1253401) (lf 747672311309844488) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 9003056017858387312648) (lf 138001260109995) (lf 138001260109995)) (lf 8855513644349823500462) (lf 3178845)) (node (node (lf 270363) (lf 1044916484390510612) (lf 270363) (lf 270363)) (node (lf 1486246156383641610) (lf 972892978165727252) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 13872528070710259515496) (lf 7084369458605781860368))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966160039946) (lf 1062958376529264710) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1126021967331803290) (lf 8560136028093227171896) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1958079)) (node (node (lf 9731940489) (lf 113261912113206) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 6789167505832317108232) (lf 31339772796967) (lf 31339772796967)) (node (lf 16712081641) (lf 1099008059235991644) (lf 16712081641) (lf 16712081641)) (lf 3244331)) (node (node (lf 119309428007061) (lf 1044909887320743944) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559227) (lf 8560117989505461846028) (lf 12953559227) (lf 12953559227)) (lf 1974509) (lf 3408241)) (node (node (lf 1564827) (lf 90166329573412) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 8560118002699601379364) (lf 13893197967) (lf 13893197967)) (lf 141303956185305) (lf 6715317487938654404632))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (node (lf 16040452267) (lf 1062964968028889170) (lf 16040452267) (lf 16040452267)) (node (lf 1827035) (lf 1098997068683182136) (lf 1827035) (lf 1827035)) (lf 17249050817)) (node (node (lf 14161207443) (lf 8855446067257749012544) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 7453313342881852227592) (lf 66524279136281) (lf 66524279136281)) (lf 16846250155) (lf 3277117)) (node (node (lf 12550643867) (lf 909804096918732812) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 6789140490831622602772) (lf 1581247) (lf 1581247)) (lf 16577880243) (lf 3219847)) (node (node (lf 6510092321) (lf 860288695306485802) (lf 6510092321) (lf 6510092321)) (node (lf 133055538446547) (lf 8707908128071660404772) (lf 133055538446547) (lf 133055538446547)) (lf 16980598971) (lf 136349643374616))) (node (node (node (lf 147336437301261) (lf 131954281152576) (lf 147336437301261) (lf 147336437301261)) (node (lf 1378164161762451474) (lf 134148203995228) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1925349) (lf 1044938474623041596) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 702645114753925252) (lf 138554572243056) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 2039993) (lf 891787499184635912) (lf 2039993) (lf 2039993)) (lf 138554371817700) (lf 3342667)) (node (node (lf 85837127663781805736280076) (lf 747678908379611156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854511622) (lf 8560117993903508357140) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1135043461982863588) (lf 85771570872336)) (node (node (lf 2392101) (lf 1044932977064927282) (lf 2392101) (lf 2392101)) (node (lf 119311441748167) (lf 7305712387385840779306) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245757) (lf 117657945423896))))) (node (node (node (node (node (lf 155659) (lf 138548666662936) (lf 155659) (lf 155659)) (node (lf 1324087980348203014) (lf 118760075100216) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 135804250415255) (lf 8560118005998136262698) (lf 135804250415255) (lf 135804250415255)) (lf 139104664527037)) (node (node (lf 79174300680324) (lf 1785946) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 1099008059235991647) (lf 12550824083) (lf 12550824083)) (node (lf 133056612319460) (lf 118760544108614) (lf 133056612319460) (lf 133056612319460)) (lf 3408145)) (node (node (lf 5838921751) (lf 105013293342740) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 972892977360420872) (lf 16711622809) (lf 16711622809)) (lf 7449927727) (lf 3490127)) (node (node (lf 103914386186381) (lf 860290892853379092) (lf 103914386186381) (lf 103914386186381)) (node (lf 126458200178887) (lf 7748479269057321205780) (lf 126458200178887) (lf 126458200178887)) (lf 16712130791) (lf 95667175669776))) (node (node (node (lf 2617319431) (lf 8855256896282189807644) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 1044940129527726140) (lf 15637733513) (lf 15637733513)) (node (lf 1117015867454570648) (lf 9002920932959310135346) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 115457138689183988937637950)) (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (node (lf 16443187349) (lf 9002677715489687502856) (lf 16443187349) (lf 16443187349)) (node (lf 16040911047) (lf 8707908153360427843666) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 10330428900450345598984) (lf 846751503112175624) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 8707529812508821061644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1657395039200723048) (lf 3490145)) (node (node (lf 778267) (lf 860285396368900132) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 1044953870738718740) (lf 129206509461643) (lf 129206509461643)) (lf 136905775554793) (lf 105562780467216))) (node (node (node (lf 1140924423) (lf 102266258800686) (lf 1140924423) (lf 1140924423)) (node (lf 128655344124075) (lf 118760813355082) (lf 128655344124075) (lf 128655344124075)) (node (lf 68725718605853) (lf 8560181064089500958776) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 1187977) (lf 117660227125306) (lf 1187977) (lf 1187977)) (node (lf 93696104730988573316399126) (lf 8560054936911655288840) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7315742795) (lf 3522863)) (node (node (lf 7969822190145161576596) (lf 860268902083624972) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021021) (lf 891789698207891468) (lf 139100906021021) (lf 139100906021021)) (lf 1990771) (lf 3539313)) (node (node (lf 8191210140627507527822) (lf 1098968476817285156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16175079631) (lf 891802892347424804) (lf 16175079631) (lf 16175079631)) (lf 9445854497302812229816) (lf 8855139800492854706200))) (node (node (node (lf 13624254603) (lf 1523770) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 127557845901416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1585320401457348640) (lf 9003074058645175894072) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17248952513)) (node (node (lf 1220629) (lf 119860592590926) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 8707691939896383438856) (lf 12953526455) (lf 12953526455)) (lf 1639378441600868458) (lf 3473729)) (node (node (lf 14698111115) (lf 105012756447244) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010401) (lf 9002749779680795328532) (lf 35738222010401) (lf 35738222010401)) (lf 2007157) (lf 3359103)) (node (node (lf 10805780625) (lf 118758665084970) (lf 10805780625) (lf 10805780625)) (node (lf 761939) (lf 972878685722312742) (lf 761939) (lf 761939)) (lf 16846119099) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 101161445851192) (lf 12282355879) (lf 12282355879)) (node (lf 9076798002144061571270) (lf 8560181056392919564330) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606910140)) (node (node (lf 3154255887) (lf 2064508) (lf 3154255887) (lf 3154255887)) (node (lf 12416606357) (lf 7305541231908302716936) (lf 12416606357) (lf 12416606357)) (node (lf 15906676901) (lf 1098987168514932806) (lf 15906676901) (lf 15906676901)) (lf 3522833)) (node (node (lf 14429659287) (lf 860264503768612872) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 118756383358984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175194319) (lf 3359063)) (node (node (lf 103914386137229) (lf 945860935041040404) (lf 103914386137229) (lf 103914386137229)) (node (lf 860231) (lf 8707709960891962720276) (lf 860231) (lf 860231)) (lf 16577880247) (lf 1179664))) (node (node (node (lf 4765048839) (lf 8043645193033766928412) (lf 4765048839) (lf 4765048839)) (node (lf 15637717129) (lf 909835982755938374) (lf 15637717129) (lf 15637717129)) (node (lf 138003407855819) (lf 1098997068280528946) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 1224996691971784716) (lf 136351119769646) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16443023509) (lf 972867688592605192) (lf 16443023509) (lf 16443023509)) (node (lf 15503777959) (lf 129756868477020) (lf 15503777959) (lf 15503777959)) (lf 3227941)) (node (node (lf 119307280507017) (lf 945860934235734024) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738222026781) (lf 8560054939110678544396) (lf 35738222026781) (lf 35738222026781)) (lf 16175194349) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 891817740586237988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128657491845258) (lf 1098959680724238356) (lf 128657491845258) (lf 128657491845258)) (lf 136905775325369) (lf 117657408552976))) (node (node (node (lf 10268778629) (lf 117659421818926) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 1062960575552520266) (lf 1433647) (lf 1433647)) (node (lf 8389369885) (lf 972892980581646392) (lf 8389369885) (lf 8389369885)) (lf 8658034753)) (node (node (lf 3422773267) (lf 117660629778496) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 7748434226463977652232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040960235) (lf 3424567)) (node (node (lf 1269787) (lf 860280996711710732) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 8560235083095773691916) (lf 16980091037) (lf 16980091037)) (lf 8255332403) (lf 3375481)) (node (node (lf 4362346525) (lf 118760074952742) (lf 4362346525) (lf 4362346525)) (node (lf 16107815056) (lf 972892979239469092) (lf 16107815056) (lf 16107815056)) (lf 2056315) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (node (lf 1581201) (lf 134154915668084) (lf 1581201) (lf 1581201)) (node (lf 15101272225) (lf 8560199080687033729084) (lf 15101272225) (lf 15101272225)) (lf 3187075)) (node (node (lf 86321931657363) (lf 131955757547606) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639129) (lf 972880882732335112) (lf 12416639129) (lf 12416639129)) (lf 200119438671981) (lf 3162439)) (node (node (lf 33537051025421) (lf 1062954524816015372) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 9002812830075578630164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 139104933028083) (lf 5756068777307456864272)) (node (node (lf 15101075617) (lf 1098983323848310826) (lf 15101075617) (lf 15101075617)) (node (lf 958557) (lf 8707755006783841157158) (lf 958557) (lf 958557)) (lf 70926889492541) (lf 9150422813661565763608)))) (node (node (node (node (lf 80273610948740) (lf 131951865233436) (lf 80273610948740) (lf 80273610948740)) (node (lf 15503646887) (lf 891816086688284732) (lf 15503646887) (lf 15503646887)) (node (lf 9076798001593970114710) (lf 8707773023381373927466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056887)) (node (node (lf 9731956875) (lf 123159664394326) (lf 9731956875) (lf 9731956875)) (node (lf 16443220147) (lf 6051198663690790535176) (lf 16443220147) (lf 16443220147)) (node (lf 7047274535) (lf 8560235117180634153034) (lf 7047274535) (lf 7047274535)) (lf 3490073)) (node (node (lf 14429642887) (lf 860277697908342792) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 1044909887320719368) (lf 103916399583387) (lf 103916399583387)) (lf 16040911055) (lf 3490135)) (node (node (lf 846764701413228684) (lf 105013293318164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663051) (lf 8560181044298291658772) (lf 1663051) (lf 1663051)) (lf 9150697582724241866934) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279761125512) (lf 108858027245638) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1126021967331868874) (lf 9003074055346641010738) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2023663)) (node (node (lf 9731956873) (lf 105565330604086) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476094877844) (lf 9002749773083725561864) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1621361844068098150) (lf 1099008065946943596) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3162407)) (node (node (lf 119307817394325) (lf 105012488011784) (lf 119307817394325) (lf 119307817394325)) (node (lf 1423172670715281436) (lf 6936804511016068513804) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 16175177961) (lf 3342701)) (node (node (lf 1564833) (lf 118760074936356) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339913230) (lf 7305739405685070168100) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905641238745) (lf 136349106503696))) (node (node (node (lf 1006739467) (lf 102266795671606) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 115455097012306) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778327) (lf 118759604584504) (lf 778327) (lf 778327)) (lf 17249050873)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9002812823478508863496) (lf 1515577) (lf 1515577)) (lf 16040943819) (lf 3359035)) (node (node (lf 6107389979) (lf 860290892316508172) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1044912086343974924) (lf 516155) (lf 516155)) (lf 16443662547) (lf 3506553)) (node (node (lf 6509830169) (lf 1044926379995160614) (lf 6509830169) (lf 6509830169)) (node (lf 6107619411) (lf 1098997067341004836) (lf 6107619411) (lf 6107619411)) (lf 16980599027) (lf 113259898847256))) (node (node (node (lf 1206980094371930122) (lf 113262583201856) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 129755190755420) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 118759873019964) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 10537345173) (lf 138553095848026) (lf 10537345173) (lf 10537345173)) (node (lf 12953526425) (lf 9002857859474782650376) (lf 12953526425) (lf 12953526425)) (lf 1135039063399416036) (lf 3162443)) (node (node (lf 51131384569877) (lf 860277698713649172) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559293) (lf 7748461254658811691028) (lf 17248559293) (lf 17248559293)) (lf 16980582645) (lf 83572547584016)) (node (node (lf 2392101) (lf 105015306584114) (lf 2392101) (lf 2392101)) (node (lf 12617996332616565440534) (lf 1044953871946678310) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 68726792364093) (lf 9150449835259330035736)))) (node (node (node (node (lf 11074117765) (lf 6863008536317934354460) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 118760075132988) (lf 15637733541) (lf 15637733541)) (node (lf 136904298930329) (lf 972886383109128242) (lf 136904298930329) (lf 136904298930329)) (lf 1007711)) (node (node (lf 11745222791) (lf 136354475212896) (lf 11745222791) (lf 11745222791)) (node (lf 12685090965) (lf 7748299118475156291592) (lf 12685090965) (lf 12685090965)) (node (lf 16040927463) (lf 1098997070428012626) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 31337759285257) (lf 860280996443275272) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 9003074032256896827400) (lf 138001260109979) (lf 138001260109979)) (lf 1974385) (lf 3318163)) (node (node (lf 270359) (lf 1062954525352886292) (lf 270359) (lf 270359)) (node (lf 1486246157188947978) (lf 945837291782946836) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 13872528070710259515448) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 7896134290838605381660) (lf 13355901063) (lf 13355901063)) (node (lf 1342130966965346314) (lf 1062958370959122502) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 9224371956382669815962) (lf 8707709980683172020280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445859000902036996286)) (node (node (lf 10805715085) (lf 117659958689846) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 6936741458422261956616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117024664621465828) (lf 9003074085033454960744) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867)) (node (node (lf 119307817394313) (lf 1062954524547579912) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115557187741) (lf 972880883000770572) (lf 106115557187741) (lf 106115557187741)) (lf 17248952553) (lf 3441009)) (node (node (lf 1826971) (lf 1044940127917113380) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 8707691955289546227748) (lf 16040714439) (lf 16040714439)) (lf 141303956054201) (lf 6862891440528599253016))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (node (lf 11745419407) (lf 1098993770618060882) (lf 11745419407) (lf 11745419407)) (node (lf 1827031) (lf 1044936275599786040) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 12013756563) (lf 9150593972437638709312) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 7748461248061741924360) (lf 66524816023577) (lf 66524816023577)) (lf 15772246187) (lf 3350935)) (node (node (lf 14698127515) (lf 945860934504169484) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 6936714443421567451156) (lf 1564859) (lf 1564859)) (lf 16846315731) (lf 3375485)) (node (node (lf 10805813401) (lf 860290894329774122) (lf 10805813401) (lf 10805813401)) (node (lf 119861130453138) (lf 9003056033251550101540) (lf 119861130453138) (lf 119861130453138)) (lf 16846315739) (lf 138548666662936))) (node (node (node (lf 86321394720907) (lf 136352327729216) (lf 86321394720907) (lf 86321394720907)) (node (lf 1378164162030886930) (lf 1062977068226936936) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1990885) (lf 1062952873400959036) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 1237015) (lf 8265105228598277226574) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 8707754990291166740488) (lf 16711622809) (lf 16711622809)) (lf 138554573168868) (lf 3359055)) (node (node (lf 85837127663780156267462668) (lf 860280997248581652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 8707691946493453205524) (lf 127008023109831) (lf 127008023109831)) (lf 8121147479) (lf 6715317483540607893520)) (node (node (lf 1351813) (lf 1062954527366152242) (lf 1351813) (lf 1351813)) (node (lf 135804250415315) (lf 972875387455815722) (lf 135804250415315) (lf 135804250415315)) (lf 139105067180221) (lf 119856968712216))))) (node (node (node (node (node (lf 141838208024582) (lf 9298086838244058185752) (lf 141838208024582) (lf 141838208024582)) (node (lf 1324114369164197927) (lf 118759604609080) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 135804116164807) (lf 8560136020396645777450) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609606975724)) (node (node (lf 85771571798154) (lf 1835104) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308986035) (lf 5460866824533992112136) (lf 16308986035) (lf 16308986035)) (node (lf 15906709733) (lf 1044953874094161990) (lf 15906709733) (lf 15906709733)) (lf 3440913)) (node (node (lf 10268893331) (lf 14497079391) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 945830694713180168) (lf 33539064487979) (lf 33539064487979)) (lf 7449731119) (lf 3539279)) (node (node (lf 88521223348365) (lf 846758100181942292) (lf 88521223348365) (lf 88521223348365)) (node (lf 117661570228358) (lf 972880883537641492) (lf 117661570228358) (lf 117661570228358)) (lf 16712130775) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 9150404801462079504412) (lf 4764803079) (lf 4764803079)) (node (lf 1515685) (lf 1062954528037240892) (lf 1515685) (lf 1515685)) (node (lf 136354476007576) (lf 8707809056576439468082) (lf 136354476007576) (lf 136354476007576)) (lf 2105595)) (node (node (lf 9346855575561) (lf 100067235512366) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684927125) (lf 6789140484234552836104) (lf 12684927125) (lf 12684927125)) (node (lf 16040911015) (lf 9003056058540317540434) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 84122774184073) (lf 891817738707189768) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 9002677717688710758412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1657395039200706664) (lf 3514795)) (node (node (lf 188431) (lf 860288694903832612) (lf 188431) (lf 188431)) (node (lf 128657491869899) (lf 1098997066267262996) (lf 128657491869899) (lf 128657491869899)) (lf 136905775554777) (lf 8265006115321614434320))) (node (node (node (lf 1677860873) (lf 105564793733166) (lf 1677860873) (lf 1677860873)) (node (lf 128654538793098) (lf 118760812568650) (lf 128654538793098) (lf 128654538793098)) (node (lf 8389402717) (lf 8707755016679445807160) (lf 8389402717) (lf 8389402717)) (lf 8658067521)) (node (node (lf 1319057) (lf 119859250413626) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 6789203534629336137736) (lf 101717107957927) (lf 101717107957927)) (lf 7315742763) (lf 3162419)) (node (node (lf 7969822186296669536392) (lf 666609717040283660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 8560181039900245147660) (lf 12953559197) (lf 12953559197)) (lf 7852679251) (lf 3277173)) (node (node (lf 1318945) (lf 891817740720455718) (lf 1318945) (lf 1318945)) (node (lf 15101190289) (lf 8560181053094384680996) (lf 15101190289) (lf 15101190289)) (lf 9187586568371679461560) (lf 9150287705672744402968))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (node (lf 1581231) (lf 127557845188703) (lf 1581231) (lf 1581231)) (node (lf 12987084341976450695200) (lf 972886383780216892) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248821441)) (node (node (lf 1946329107) (lf 138552290541646) (lf 1946329107) (lf 1946329107)) (node (lf 1515703) (lf 9002839845076273135624) (lf 1515703) (lf 1515703)) (lf 1639378441600868458) (lf 3506497)) (node (node (lf 14698373275) (lf 76972190040076) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 7748380189865518874644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8389566579) (lf 3383707)) (node (node (lf 12953329817) (lf 105014769713194) (lf 12953329817) (lf 12953329817)) (node (lf 958547) (lf 8560136018197622521894) (lf 958547) (lf 958547)) (lf 9298289549712696230074) (lf 8264961083723387158552)))) (node (node (node (node (lf 1138823) (lf 1277980) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 1044940129259290680) (lf 11745419399) (lf 11745419399)) (node (lf 8191327264458147414166) (lf 972888581595545642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054703804)) (node (node (lf 5301739535) (lf 119860592590926) (lf 5301739535) (lf 5301739535)) (node (lf 16443187379) (lf 972854494452875272) (lf 16443187379) (lf 16443187379)) (node (lf 16443547813) (lf 8707908146763358076998) (lf 16443547813) (lf 16443547813)) (lf 3293461)) (node (node (lf 12282159251) (lf 630578720997998600) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1044953869933412360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194287) (lf 3408215)) (node (node (lf 6936696433977169445004) (lf 945837291984273428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581641) (lf 9002857866071852417044) (lf 581641) (lf 581641)) (lf 16577781975) (lf 113259361976336))) (node (node (node (lf 9597689991) (lf 8265006121918684200988) (lf 9597689991) (lf 9597689991)) (node (lf 1515657) (lf 945864786217418822) (lf 1515657) (lf 1515657)) (node (lf 120410684874907) (lf 1098976173398655026) (lf 120410684874907) (lf 120410684874907)) (lf 2056439)) (node (node (lf 1224996691971784712) (lf 9150593962542034059310) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 846777896962130068) (lf 738665111853760520) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9076870068535266164902) (lf 134154915053660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709)) (node (node (lf 119309428007063) (lf 945830694914506760) (lf 119309428007063) (lf 119309428007063)) (node (lf 68723839311931) (lf 972875385442549772) (lf 68723839311931) (lf 68723839311931)) (lf 16175194345) (lf 3211625)) (node (node (lf 1319067) (lf 891802892548751396) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212746) (lf 9003056024455457079316) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 141303956283625) (lf 119856431841296))) (node (node (node (lf 10268844169) (lf 123156980039726) (lf 10268844169) (lf 10268844169)) (node (lf 25841409253391) (lf 1098989367538212938) (lf 25841409253391) (lf 25841409253391)) (node (lf 12839492374438441861148) (lf 945857082992246840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8657969249)) (node (node (lf 5570453523) (lf 119859653066816) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 972875385174114312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16846266603) (lf 3211577)) (node (node (lf 1946378259) (lf 765688908842614796) (lf 1946378259) (lf 1946378259)) (node (lf 1135012671898730652) (lf 118756651794444) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7718199347) (lf 3424633)) (node (node (lf 6509830173) (lf 105014501277734) (lf 6509830173) (lf 6509830173)) (node (lf 131956429406352) (lf 945846087875969060) (lf 131956429406352) (lf 131956429406352)) (lf 8389615707) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (node (lf 1974465) (lf 134154915053663) (lf 1974465) (lf 1974465)) (node (lf 1153045214564909216) (lf 972892980850081852) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3219847)) (node (node (lf 10268876947) (lf 136353804124246) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 846751502910849032) (lf 16711622839) (lf 16711622839)) (lf 139104396091627) (lf 3211591)) (node (node (lf 33537319477269) (lf 1062926485121916940) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806492703664705568800) (lf 6936804515414115024916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16712114419) (lf 83572547584016)) (node (node (lf 8265006124671490523280) (lf 860290894866645042) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 761877) (lf 9002902911963730853926) (lf 761877) (lf 761877)) (lf 68727329366109) (lf 9297996766251510611992)))) (node (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 909832140706365500) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 136904298930391) (lf 9002920928561263624234) (lf 136904298930391) (lf 136904298930391)) (lf 1056879)) (node (node (lf 9731956871) (lf 136353804124246) (lf 9731956871) (lf 9731956871)) (node (lf 12013838485) (lf 6789068426640514777096) (lf 12013838485) (lf 12013838485)) (node (lf 7449927719) (lf 1044953874362597450) (lf 7449927719) (lf 7449927719)) (lf 3375389)) (node (node (lf 14429905047) (lf 738665112055087112) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 1098953083654471688) (lf 138001394393259) (lf 138001394393259)) (lf 16040911023) (lf 3359067)) (node (node (lf 846763051944411276) (lf 81370236551188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1486246157188972619) (lf 9002902902068126203924) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2039929) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973322) (lf 1044943978019749958) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 999919527894007962) (lf 7748479288848530505784) (lf 999919527894007962) (lf 999919527894007962)) (lf 2023615)) (node (node (lf 1187983) (lf 8855301946572114755638) (lf 1187983) (lf 1187983)) (node (lf 1098981675118133396) (lf 6789149491433807593480) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16712016103) (lf 1062977062656868444) (lf 16712016103) (lf 16712016103)) (lf 3326247)) (node (node (lf 101715094446217) (lf 74773166784520) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423205656265465914) (lf 972878683977482252) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 16175177961) (lf 3285391)) (node (node (lf 1269911) (lf 118758262431780) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 972878685588095012) (lf 13893198023) (lf 13893198023)) (lf 136905641238713) (lf 138548129792016))) (node (node (node (lf 2885787659) (lf 105565330604086) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 1044950569250971730) (lf 11745452199) (lf 11745452199)) (node (lf 778319) (lf 1044953873154637880) (lf 778319) (lf 778319)) (lf 17249050865)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 6936804508817045258248) (lf 35737953558553) (lf 35737953558553)) (lf 16040943787) (lf 3391803)) (node (node (lf 10537361555) (lf 891789698409218060) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 1062926485121892364) (lf 516151) (lf 516151)) (lf 16443662515) (lf 3539321)) (node (node (lf 4362346513) (lf 1098983323579875366) (lf 4362346513) (lf 4362346513)) (node (lf 6107586579) (lf 1044925280483508260) (lf 6107586579) (lf 6107586579)) (lf 16980599019) (lf 123155503644696))) (node (node (node (lf 147335631970314) (lf 117660629778496) (lf 147335631970314) (lf 147335631970314)) (node (lf 1378133375436873746) (lf 129749620613212) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 194621209395302) (lf 1044953873423073340) (lf 194621209395302) (lf 194621209395302)) (lf 3211529)) (node (node (lf 10268876933) (lf 131956428636256) (lf 10268876933) (lf 10268876933)) (node (lf 16711688377) (lf 7453376393276635529224) (lf 16711688377) (lf 16711688377)) (lf 131957302051044) (lf 3195211)) (node (node (lf 51131384569869) (lf 738671709124853780) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 972878684514353172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712114405) (lf 8264825971336519286800)) (node (node (lf 2392101) (lf 97862910967858) (lf 2392101) (lf 2392101)) (node (lf 12618104422856248672278) (lf 1098997067475222566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 114852675792889672658288700) (lf 9298023787849274884120)))) (node (node (node (node (lf 11074183301) (lf 7084369465202851627036) (lf 11074183301) (lf 11074183301)) (node (lf 1515687) (lf 118759873044540) (lf 1515687) (lf 1515687)) (node (lf 136354476007638) (lf 8560181060790966075442) (lf 136354476007638) (lf 136354476007638)) (lf 974959)) (node (node (lf 13892706439) (lf 138553498501216) (lf 13892706439) (lf 13892706439)) (node (lf 16443220153) (lf 972858892499451912) (lf 16443220153) (lf 16443220153)) (node (lf 16577798375) (lf 1044950569250947154) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 31338296188937) (lf 860285394489851912) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260044443) (lf 6789068428839538032652) (lf 138001260044443) (lf 138001260044443)) (lf 13577380161132323242088) (lf 3375457)) (node (node (lf 270351) (lf 1062930883168428052) (lf 270351) (lf 270351)) (node (lf 12175328519692063694858) (lf 8560235087493820203028) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 13872496543863466164280) (lf 9150404794865009737744))) (node (node (node (lf 13356032135) (lf 8855446047466539712540) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 1098987173548294214) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510321755) (lf 9002857885863061717048) (lf 6510321755) (lf 6510321755)) (lf 2105473)) (node (node (lf 10805715085) (lf 131953610063926) (lf 10805715085) (lf 10805715085)) (node (lf 65424633258023) (lf 7305676339897124077576) (lf 65424633258023) (lf 65424633258023)) (lf 1925227) (lf 3359023)) (node (node (lf 119309428072601) (lf 1062924286098661384) (lf 119309428072601) (lf 119309428072601)) (node (lf 139101174472891) (lf 8560136003903971360780) (lf 139101174472891) (lf 139101174472891)) (lf 17248952553) (lf 3457393)) (node (node (lf 1237135) (lf 1044925280483532836) (lf 1237135) (lf 1237135)) (node (lf 13893165199) (lf 9002839860469435924516) (lf 13893165199) (lf 13893165199)) (lf 136904835801273) (lf 7084252369413516525592))) (node (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 1098993765584724050) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 1062950674377703480) (lf 1827023) (lf 1827023)) (lf 17249018081)) (node (node (lf 14161240211) (lf 9150666030031676768320) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058732695606) (lf 972878683709046792) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 9224444023324234301610) (lf 3375425)) (node (node (lf 12550627475) (lf 945832893937762316) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 7748371182666264117268) (lf 1564855) (lf 1564855)) (lf 16846315699) (lf 3391869)) (node (node (lf 10805813393) (lf 891817740988891178) (lf 10805813393) (lf 10805813393)) (node (lf 133055269986450) (lf 7305676356389798494246) (lf 133055269986450) (lf 133055269986450)) (lf 16846315707) (lf 95667712540696))) (node (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856883) (lf 1062977062656868447) (lf 12550856883) (lf 12550856883)) (node (lf 1925351) (lf 1098981670956793916) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 1677910035) (lf 9298122896727891165262) (lf 1677910035) (lf 1677910035)) (node (lf 12953526425) (lf 9002902895471056437256) (lf 12953526425) (lf 12953526425)) (lf 1957999) (lf 3408207)) (node (node (lf 85837127663781805736230924) (lf 765693306889125908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 9002839851673342902292) (lf 118211393151111) (lf 118211393151111)) (lf 8121147447) (lf 6862891436130552741904)) (node (node (lf 1876133) (lf 1098983324385181746) (lf 1876133) (lf 1876133)) (node (lf 119311441748119) (lf 9002812842170206535722) (lf 119311441748119) (lf 119311441748119)) (lf 141304224719085) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 122610043519032) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 118211661586583) (lf 7453376411968333201450) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131196)) (node (node (lf 85771370446980) (lf 1966192) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089973376620322962) (lf 6789032397843495747592) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443580645) (lf 1062968272603676742) (lf 16443580645) (lf 16443580645)) (lf 3457297)) (node (node (lf 10268893319) (lf 12818571356) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 8707809033486695284744) (lf 32439015923739) (lf 32439015923739)) (lf 16175194347) (lf 3195219)) (node (node (lf 103914654638229) (lf 891817739512496148) (lf 103914654638229) (lf 103914654638229)) (node (lf 126457663250566) (lf 846758099980615700) (lf 126457663250566) (lf 126457663250566)) (lf 16712130743) (lf 102264245534736))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (node (lf 1351817) (lf 1098983325056270396) (lf 1351817) (lf 1351817)) (node (lf 1794139) (lf 118759201931314) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 18143082815497) (lf 105564793733166) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443220133) (lf 6936714436824497684488) (lf 16443220133) (lf 16443220133)) (node (lf 16577781959) (lf 9003074072938827055186) (lf 16577781959) (lf 16577781959)) (lf 3178789)) (node (node (lf 101715094462613) (lf 891787499385962504) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 972868788372684812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132507192107241) (lf 3539297)) (node (node (lf 778263) (lf 860290893927120932) (lf 778263) (lf 778263)) (node (lf 119860593516682) (lf 1044916484390486036) (lf 119860593516682) (lf 119860593516682)) (lf 136905775554745) (lf 9150449830861283524624))) (node (node (node (lf 1188963496839159814) (lf 1425454) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 128655344099466) (lf 1044946177043005514) (lf 128655344099466) (lf 128655344099466)) (node (lf 6510321693) (lf 9002902921859335503928) (lf 6510321693) (lf 6510321693)) (lf 8658034801)) (node (node (lf 3422724115) (lf 7896134307331279798330) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 6936777487219280986120) (lf 100617327796375) (lf 100617327796375)) (lf 8255266859) (lf 3277107)) (node (node (lf 7969822190145161576584) (lf 860277698176778252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980123837) (lf 8707754992490189996044) (lf 16980123837) (lf 16980123837)) (lf 7852679219) (lf 3342709)) (node (node (lf 2214830105) (lf 945860936248999974) (lf 2214830105) (lf 2214830105)) (node (lf 16107962574) (lf 8707755005684329529380) (lf 16107962574) (lf 16107962574)) (lf 9445854497302006923448) (lf 9297861658262689251352))) (node (node (node (lf 13624270987) (lf 119859250413626) (lf 13624270987) (lf 13624270987)) (node (lf 1433745) (lf 129756869156972) (lf 1433745) (lf 1433745)) (node (lf 1585337444088922144) (lf 891816086486958140) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 9482761497348356702400)) (node (node (lf 1946361877) (lf 119861129461846) (lf 1946361877) (lf 1946361877)) (node (lf 12416639129) (lf 7305757404690416893960) (lf 12416639129) (lf 12416639129)) (lf 200118633341034) (lf 3522881)) (node (node (lf 8043618171440365453450) (lf 1044940126306500620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 9002758786880050085908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8389599349) (lf 3441023)) (node (node (lf 15100813465) (lf 1044940128319766570) (lf 15100813465) (lf 15100813465)) (node (lf 679957) (lf 972886382303821862) (lf 679957) (lf 679957)) (lf 2072701) (lf 8855256894083166552088)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1062954527768805432) (lf 15503581351) (lf 15503581351)) (node (lf 9076798002144061571222) (lf 909820589391822890) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609204256956)) (node (node (lf 3154239499) (lf 136353267253326) (lf 3154239499) (lf 3154239499)) (node (lf 12685041829) (lf 630578720796672008) (lf 12685041829) (lf 12685041829)) (node (lf 1099008067021611172) (lf 9003056051943247773766) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3408153)) (node (node (lf 14429642899) (lf 860268901815189512) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1062968268442927112) (lf 103916399648939) (lf 103916399648939)) (lf 16040943823) (lf 3424599)) (node (node (lf 720662262378037388) (lf 118760074805268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047012361) (lf 972886381095862292) (lf 7047012361) (lf 7047012361)) (lf 16577781943) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 9150449837458353291292) (lf 10134560903) (lf 10134560903)) (node (lf 1908921) (lf 945864779774967878) (lf 1908921) (lf 1908921)) (node (lf 138003407855771) (lf 8707908135768241799218) (lf 138003407855771) (lf 138003407855771)) (lf 2056431)) (node (node (lf 1224996691971768328) (lf 9150422830154240180278) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098981675520901284) (lf 8560027915313891016712) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1908841) (lf 1062977069904658536) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 88520954912905) (lf 118760074706952) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860061) (lf 8560090967907697573900) (lf 68723570860061) (lf 68723570860061)) (lf 16175194345) (lf 3178861)) (node (node (lf 1319063) (lf 909832139095752740) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 9003074038853966594068) (lf 1695823) (lf 1695823)) (lf 141303956283609) (lf 123154966773776))) (node (node (node (lf 684626317392527492) (lf 136351119769646) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049810471) (lf 118761350226002) (lf 61026049810471) (lf 61026049810471)) (node (lf 794719) (lf 8707809059874974351416) (lf 794719) (lf 794719)) (lf 8657969217)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8560090965708674318344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906726091) (lf 3277113)) (node (node (lf 3959660571) (lf 860285394758287372) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1044953870201847820) (lf 1564735) (lf 1564735)) (lf 16577896691) (lf 3449251)) (node (node (lf 2214797329) (lf 91265841201190) (lf 2214797329) (lf 2214797329)) (node (lf 131956429406352) (lf 9002956954059747770404) (lf 131956429406352) (lf 131956429406352)) (lf 8389615675) (lf 105563317338136))) (node (node (node (lf 7453250302387237781643) (lf 138550948364346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974417) (lf 127556167467100) (lf 1974417) (lf 1974417)) (node (lf 876647) (lf 945859282015502396) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 10537312403) (lf 138552827412566) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297241) (lf 8560136001704948105224) (lf 136901614297241) (lf 136901614297241)) (lf 139104396091621) (lf 3227975)) (node (node (lf 33537050976269) (lf 1098983321835044876) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559225) (lf 7305739396888977145876) (lf 12953559225) (lf 12953559225)) (lf 16980549875) (lf 6715299469142098378768)) (node (node (lf 1351717) (lf 891817741525762098) (lf 1351717) (lf 1351717)) (node (lf 7852498965) (lf 9002956955159259398182) (lf 7852498965) (lf 7852498965)) (lf 68727329366077) (lf 105563317338136)))) (node (node (node (node (lf 10000343173) (lf 6715398554930970476572) (lf 10000343173) (lf 10000343173)) (node (lf 1368229) (lf 909830485197799484) (lf 1368229) (lf 1368229)) (node (lf 123709622509721) (lf 8560235099588448108586) (lf 123709622509721) (lf 123709622509721)) (lf 1056863)) (node (node (lf 11745222795) (lf 138552827412566) (lf 11745222795) (lf 11745222795)) (node (lf 16443138213) (lf 6936642379230459625480) (lf 16443138213) (lf 16443138213)) (node (lf 7986798631) (lf 1044946171204436042) (lf 7986798631) (lf 7986798631)) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 860278797419986952) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 8707908112678497615880) (lf 102816351084699) (lf 102816351084699)) (lf 16040714415) (lf 3391835)) (node (node (lf 846764701413179532) (lf 1044940126843371540) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1486237360290619402) (lf 9002920916466635718676) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 66528306077753) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965370923) (lf 1044943972181205062) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1126021967331868826) (lf 846777891189915704) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1958111)) (node (node (lf 9731940489) (lf 9150449851752004452406) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520786580) (lf 6936723444023752441864) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16712016101) (lf 1099005860212703324) (lf 16712016101) (lf 16712016101)) (lf 3162411)) (node (node (lf 119307280490633) (lf 1044940126038065160) (lf 119307280490633) (lf 119307280490633)) (node (lf 1423205656064114716) (lf 828739303424589836) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 17248952557) (lf 3375473)) (node (node (lf 1269903) (lf 105014367060004) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 828752497564123172) (lf 16040714443) (lf 16040714443)) (lf 136905641107641) (lf 85772107743256))) (node (node (node (lf 5033271307) (lf 1490998) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 1062964973599031378) (lf 11745452175) (lf 11745452175)) (node (lf 1843423) (lf 1062968271664152632) (lf 1843423) (lf 1843423)) (lf 17249050849)) (node (node (lf 12013723795) (lf 9298086860234290741312) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 7305739390291907379208) (lf 66524816023607) (lf 66524816023607)) (lf 16846250187) (lf 3506491)) (node (node (lf 10537361547) (lf 909832137485139980) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 8707908114877520871436) (lf 516143) (lf 516143)) (lf 16577880275) (lf 3187075)) (node (node (lf 6509830161) (lf 860285396771553322) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668972421138) (lf 1098968476817260580) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16980599003) (lf 131951596797976))) (node (node (node (lf 147336437276682) (lf 123158187999296) (lf 147336437276682) (lf 147336437276682)) (node (lf 1378164162030911539) (lf 134153237332060) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1892581) (lf 1098997068951617596) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 10537312389) (lf 136355548954736) (lf 10537312389) (lf 10537312389)) (node (lf 1515673) (lf 972886380290555912) (lf 1515673) (lf 1515673)) (lf 138554573168874) (lf 3244363)) (node (node (lf 85837127663781805736280084) (lf 860278798225293332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839118407) (lf 828743701471100948) (lf 5839118407) (lf 5839118407)) (lf 16980549861) (lf 9150269686876188377104)) (node (node (lf 2392101) (lf 1044940128856637490) (lf 2392101) (lf 2392101)) (node (lf 12618104422856248573974) (lf 9003074048749571244070) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139105067245805) (lf 113259898847256)))) (node (node (node (node (lf 738671712145571973) (lf 100066027552796) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1368201) (lf 105015977672764) (lf 1368201) (lf 1368201)) (node (lf 123159866687640) (lf 8707755013380910923826) (lf 123159866687640) (lf 123159866687640)) (lf 974943)) (node (node (lf 13892968591) (lf 136355548954736) (lf 13892968591) (lf 13892968591)) (node (lf 12416491669) (lf 666607517815701512) (lf 12416491669) (lf 12416491669)) (node (lf 15638257863) (lf 1062964968028864594) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 10330320810210796666888) (lf 860288693024784392) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 6936642381429482881036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1657386792662171752) (lf 3440993)) (node (node (lf 778273) (lf 1098983322371915796) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 9002956945263654748180) (lf 129207314800843) (lf 129207314800843)) (lf 13872528070710259417144) (lf 7084387473004291375120))) (node (node (node (lf 7305658333200028598407) (lf 9150593952646429409308) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 1098987168514957382) (lf 129205167055019) (lf 129205167055019)) (node (lf 8389369947) (lf 972886383511781432) (lf 8389369947) (lf 8389369947)) (lf 8658067577)) (node (node (lf 1187981) (lf 138550679928886) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 7453250292487068925960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449976939) (lf 3408175)) (node (node (lf 6789122479188201341064) (lf 1098983321566609416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107357) (lf 8707709956493916209164) (lf 12685107357) (lf 12685107357)) (lf 1974505) (lf 3482023)) (node (node (lf 1564823) (lf 1062954526426628132) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 8560136017098110894116) (lf 16040714383) (lf 16040714383)) (lf 9445854497302812360920) (lf 7600761203478323494936))) (node (node (node (lf 10403029131) (lf 138550679928886) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 14497079388) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843297) (lf 1098979471933538360) (lf 1843297) (lf 1843297)) (lf 17249018049)) (node (node (lf 14161436819) (lf 9298239982621621616704) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262908952) (lf 828737104401334280) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 1941613) (lf 3408193)) (node (node (lf 14698111123) (lf 118760074739724) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 738671708923527188) (lf 1564847) (lf 1564847)) (lf 16309182643) (lf 3416479)) (node (node (lf 12953329821) (lf 909832139498405930) (lf 12953329821) (lf 12953329821)) (node (lf 133055538421906) (lf 972870989140803622) (lf 133055538421906) (lf 133055538421906)) (lf 16846250203) (lf 6863008534118911098904))) (node (node (node (lf 702640716170477700) (lf 1687630) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 1099005865245966440) (lf 12282388627) (lf 12282388627)) (node (lf 1990887) (lf 8707908141265799938108) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 3691192343) (lf 9150666047623862812768) (lf 3691192343) (lf 3691192343)) (node (lf 16711688377) (lf 972888579313844232) (lf 16711688377) (lf 16711688377)) (lf 7584211023) (lf 3440975)) (node (node (lf 86322065875085) (lf 860285395295158292) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173319) (lf 7305757411287486660628) (lf 127007486173319) (lf 127007486173319)) (lf 7986667575) (lf 7084252365015470014480)) (node (node (lf 1368103) (lf 846777891391242296) (lf 1368103) (lf 1368103)) (node (lf 135804250415303) (lf 7305739408983605051434) (lf 135804250415303) (lf 135804250415303)) (lf 141304224719037) (lf 131951596797976))))))
set_option maxRecDepth 524288 in
private def p23448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd921d8c45507611b9e37486e68d871ba4361468b8dd21a2a0d5c72503551a6e392869a8db71c9438146898e4a1a22349c7250d251ac636d86b08cff1b6c33f40058e36001233ec71b0cf91cd639f873c8e031cfc380470f8e9e1c3a38bc75f0e2d1b563af86d48d4b1d9435246718eca19c238ac7650e291c2e3b2870a8df71d9437d46d38eca1b4a364c7650d911cae39a87448db31cd436c46cf8e6a1b3a37bc7490ded19ee3a4867a8d9b1d6436644758eae11d2334c7570cd1188e3b486228e531d9c31146a58ec6188a23ac72908e91a8e395847483571a940d546a18d4606aa34fc6a1035519c634f81aa800b19c400246698cd20012185c35306150c361a9830c8853114421443f588a60fd21f9c45307e50fde22983f6876711541d94461889e1182231c44f08c535de22c8d7688cb07642324d6b86b635aa672c45919c9353e1ac8d4e9a77116c69d4b5f86b62d7a669c2f319a534563288d149a73132469c4d078066341a66cc35b19b1098e1af8262878311741e0443388b210ca166c35d05990b461ae82d0864f0d6c193432186b60c8218fc35b063d097e032825e8827116c209441188b61042207c45b081d0b2e1ae82ca859f0d74167440b88b6102a206c45b08190dd61ac837488db115c236443b88b210ea21bc459086d10d622c84348873116421c4d7385de35ca678c35d19e12d9e38f86918e9e1a4234ac69502ed174622285d08e271c9438946cb8e9e1b2a5b2cb6516cd35ee12b8d7980ca0912254c4a909421702277c4ed09de120a6bbc16319c935d62ec85d3050d026e04d8097002535ce1ae858702120b3a232c44f0ca211925ccc3e507e22e626b8c5d70c112d961f283f116c935be0a781769513058c04981c28e4f19242238a89039a1c9c0bb869d8dd21a722e8c1d91ac1054e0a985d107a610a26b6c1e3027d35ae2ec832088cf113c2334d698a12141c2414d6786ba04241654d658e3e1d363a7874c9513113c0e6844708c92a165448d6502e605d45424d65953e05bc5474a89952e2a240b88aec99432eac1f38ca09ac7189c316860497df157c6b1486d90da20525b3cb6707ce2fba6b1c0df07b93586227865108ca345c1b5486d90f60cac4364d5f8032338a191c35b064535760d681b5027d356e6a981db036a06426acc0d507bd355e1438013047a05841924d5588b2116c1ec44a58952129431d4d5383b604fa6a8c0d507b92d7e2ec832296bb35445ae83e316bd35461f683e71799341632a8d049a9f19641ba46778e3619da6a6c49f070d334e1ac81e5068e0dd235eccd30d79352e04582528ce7125c2a482bd08ea0824339872a864b0d6c1924d4986b617641924d4782b2064a6a2c4db00da091a6a1c5150a22120a6a0c055047532161c8838d190934fe31686250b8d34f632085f49a77042c2074d3980b608ea346c1ad036a051a29ec71b0d1914be29e852f0c752c1658283e51629179623e847f0bc934de23c847b0bc934d61ac866503d60dd23aec50106ae022c12847398eba1d7c39c4d338c8a0da2698c5ef09d134be262805503f208e435b86a69a5b348c329863a8d8b016c11c41498eae1b120a2c145035e052215fc355057d34561a88d149a57056c0ab83a69a53116c27d801302aa070a693c7650d791a5e3af86969a4b042c0a34d238baa34862e984828113134c28c4085810a00240444d1f80c60ea268ec5010a45346e03183aa9a33121426784f49a2f1b94391c7250e4534560ec836c9a27006466b80129a230d6c2f08d058a0e18ea0cbc45906b6178c31d4195832a06b40cb4cf988ea341427446758d521d6433a40c1818233e2687c0bf01050306060839115b917262ec863a8b8b172431385c49a1b19543024d0b89d6342639886aa8de717b427440c18de60302683c477070d341639787570e51340e26184e699ff005467e40c18182316467f801707e22dd267fccff0182316400983f116ea0f9406a8c4a9a03131427347318e921cc267fc033071630fa67ec0b70105030637980c099ef1abc0fa40c199ee2dd42438c5508ee280c503838b072230fc56e8033070e005c1de801319ae04bc060804e99ef0fb46294cf18b22045416746f38de633dc62446f388ee01440068cf118b21224243848d18ae31545da84c3071630fc1c383af073219ae379866b19f71a9c0fa4cf799ee30fc1c58cf998aa121c6788c5899ef11dc0068cf5876a0e1a679c6f30eae1a9a678c3eb18a533be0978125038533b637987570cf133ae2d185ad0c7533a62cf87538d261c943a94ce786aa03fc2be82c10b3e1b243b2874a99cb175c21b4ce380c201fa670c4bb19bf16a42dc863a99bb130c2744cdb89b601b41d44cd98bc20c8266bc0d1019e070a307c45d0a2e0f02306c60d0c4a183a35ac10905ce04fa339c6730d69335631185230ec6334e3b287368e5b1d5c37946eb8cd61baa35bc7570d6d1b4608581c28d8f19cc368466d8cda1cb2337c66f0d8d1bb633686ec99a31bcc3ab872e999f190429146b38eae1aca35cc7490d71333639086878e7e1a1a27dc10f0226004a27bc4fb08f213da665c111021a004a664c107020a004a663c08b01590dae1a8836a84bf097c1204cc587c6312a661c1af036a064a660c15702b60eaa628c3eb07c6314257bc38b07222bda65fc0350072070a65ec1d906d1) (q (ReplayFast.packedGroup 6 0x3ae6011811b008d3ade26284e49d3f0a647278e9f07ca0fac5284e9f94b60f8c53b4cfd922e07fc1194a3d8a7e12ea270ce4f122e124c67e82991d0a150c14581f70d4e1ab435484750e5619b451e84e1072224ac1f2893e947b256c1f2896e89c30e2c25789c5147a13842cb8a631d3e2802270c917092612cc2b483e509c2295a51eca3d14d63a7e0198e8099fb07bc727835b06ba3a7c4c5894307ca267c2aa8287001600441468eb519fa243a75ac917095e3ace0ff804104653a7e1f88e4f1d3e0f9c4ad4eb18016003c7164e9f9c9e0f9c74f800b002233f41c8892a9d5f002c00880bf010139f61ad835f09a239f2756c0bf1c691bce26286f2948f131426189e71cee291a755c94b1cee255a018c0311cfd1aee71d86bb1d5319f471e4ea78aa60f72752c2d50f09399616a8840922f245c1108e649d4712041244ea18b6612ea74fc35b06ba393c143855514b53a7629984ba9d370b6474cc2db10a93a5e1c5839112493a5623e84f89d270d6c1ae835f1a13090c68482409d2311f42784e659cca245a747c2b71d0a0aba746c66d09653a2e06686689d1312242bc848109e13a1e23b847d09e93a161ad835d1d07034c1434e81817239fe00b8137009d39e61f689b69ccb39e410f8e65126d39f603082489ccb39941c68a349cf7015403a4e79872239941c5821f124939de1ad835f1ceb136c03682488e271c4c3114e73898a11d2738c4c90731200672088009cdf11f41d4476f8ede0b5c3b84e6d875e028c28d83ca800b00143574e6586ba0d7c72dc4ab007a0852531ca0314d6165c5314d0988fa003410a49d5899e346a4e6c1f51a1233724e5c04f138f003404049c586be0d6429c8977817e09c248bc9cd1cb625dc1f183eb1396271c4ea85531c662714732838d122d274627387330d6207ca48bc9d10462245a6f0cde102ed39ae02b8e698d5e19f403b4e6781e6109266dc3b519b5399672d897707160e444e289171c6611fc1c589c51cc70fe4730c0330711397e02d84c90735397602b80769cb70fb44e64e598a6a13da72bc0b9009d395617b87e890c30cbc4304e538d5a1cac2b44e518aa615e2727c35b06ba393606f855f050d392e39884e49c9338e403a4e478a7e09c2722c7370a45390e1ad835f1c6d390643d82d510b938fe1ad835f1b8138f602a80769c770c146a0c4c51a8138e633d86aa9c6f01841204e3586be0d641384e3387f23542718c3f91c5f127c1c44e2d8186013a715c5531ab11a961a985cf0d4915662ae85589c53079c085846d0c4e1042388c57b0b310ec604883b08283042c0a04701811a1c4438587010e3a0ecc30a8dd28ceb19d40fa4e2782ca178c21b4e258cba170a049c093012a004a6c1cd8306d9388e0a7830b8b9e0c2a710c1e108d9387e3288dd29c3b09cc2b182b484ff332c009827f059d1a6639a86989a2701846894b2182e605d45904e1b822a104a70cc0dd01b2070a186c14f0619385e1e083c69c2b03fc08088ba9b6b19240e98db49c270bcc09f4e1182b20cfc0c64e0f86b605640e14e0d82b20c92705c0451bb9382610582629c0f061c66b46df8daa1b7a702c0611c0713441224d49868635226a5c1d91a9538060f08d469baf1a946eb46a18d4202aa6d7c1d71b5e02b203fc01500fd37fe01182089bfb01140914dfb89b2091a36bc6d702ed37e600b804e821b04341654df7821610426fac159032136f66de86fe9be7057c0e14df1808202b236bc69b0dad1a7e348869e9bdf1a742fa4ded82a210a26e5c35b1b9537ae00b8757002537a634886e106d9379e25383889bcb04240a14de384de13da0bcc36b02f2378634d86e49a5301f46944ddf82aa055c0094ddd81fe048a6edc15b032537662a98d508d431a1c35046fd8e2e1bf26ebc7370a41375617e8d349a9305646a44dd383ae119a6e8c6270c5a182a33fc4e90cfe1cca6e7c6570bb2182a6e6c5890c750ec628283b09b97177419185598ab218ea6e4c50504a1371e2f083249b8b175c3054d938662364a6e1c08b015535861988d609b83134412146d188b61b426dfc0f101d6004a6dec70f07ed36ee20b8d249b73011405647698ed214826dbc1d7008a36d62338b67024536ce28087618c9e1d826d8c6910d0936be66684669b5b349c3404dab837a04fa6d4c1e708d9369e66582d09b4b02441d94d61839611246b04da38bc610ea6d0c3771b3f15fc08183f69b3b04241674d9b811a0ecc1c785229b33006404047619b0e2a24290469d8d3a1d826cbc10905a1365608081229b2719141b54d9182b610e26c7c4ab071136360fc8d0909d1362e69382509b1305942f184388a4b039c0bb451f8a4a185428f4d8783963616327836a9b071a243724d8183b219446bfc36b1afb1b9439184669a9719441b54d33801a091a682c6870159339e39a8522998f018c0434cbd8bae10e2544c6e70e851da63b384668d271a4c37247678e461d02345c68b01591d9637d86808ec71414129475f815a1a2c2914759837a051a3abc02d005e070a3a7c1ab0c451a2e34587428e930234056474585b2339a39fc4591511054e22881528e7b1754682472586ae352a38dc3511a651b1626486c486db0d441b6425186ae0942381c1d5198d0b061aa82c084a70d5c12942c386aa0b0a374c35119790da61a8836886cf0d441b3436586a2) (ReplayFast.packedGroup 6 0x3c0e0888f029cfb042473e4e29882e38a2711c32f1c45364e0e58d929bb707846ed4dbb83ce36ea374c6510dd1334e32c8cd29e230154787c4c504713c3624d849d0c750afe2be82be9e1700ec1c24f09836a06bc0c74f0789460e1a782c03703853c0e10882d09e03077404a81c28ceb0fac1f88ba6808f19d40234eff83a2048277ec4ab1a451dae0e581d503a21daa6cdc4ff011a1b9437186890db61cd46cd80ac8a1f143c2414efb83d619942364ef98aaa15e277bc061048d37ce314862f0c0916fe32985be88b311646f94ef583be0dd2779c18b1abd3bc603082449ddf099c6714eed8a7213da775c17500ed3ba6138821d04c53b9e26882469dcb1a7c08f4ee3811a36ba770c4d109e53b7e32687689dbb095410a4edb860a34e2394c74d0e513b661e4826f078d35966b2859e9d2b11dc74a43e189020f8276bc06d09b60eb276ac2cf05a20a04769c213090537260488dc888bb3b4c137845d08ae0f22769c45708ba0f1a768cce706d93b3e3b3852299cf339c3714d558aa63552766c0d507b50e9626783a49d9700cc1c24ec98cae3882762c57b0202192c16d836d0dc21a44387874d02460fdc1c7859e8fd3178c0b283248a970cc419787e884f7152c2e7827a9b1f00f46c74ec386822d7a75ac65b0b8d172632a85c89cfb0bac1684e6d9c320f72103c02b040d33de33e8cf69caf175c2194e5589a213d270dc53909e9380626783a894b7136c1d54a1f85f21092273c4c30732139c4c949f3875e0e624c9c05700e904f609e812d0385262e2128585083d139e73684e692ff124c01182068733015c261839892b70f141c349338aee181a458c5911c3519be00683a885bf0d0c7004205819a081413d417983e61a9c35b814902f1081633786ad03e100064a780010552254a000c2a303ea1a9c35b8149040a252c73b8eab0e5a1acc48b86310372254415c800104f2150c2a6895b08723562000c91700060004066820912b611bc2a98d59084e0e6a102c917060a05e415c82a312a105e613b827508e6000c11d416d99f61acc0a4820480b3016436383e905be05b4458893302f20fb41f583e3132e267c4c5898f090e154c2d985790bce180c4cd8977898a36320bcc8b112660ca448b835b06ba0d644c983e707e229dc5378a5114be121c2a985b30af20a741a58a090572214c42a880710ba0c1c0e5864b02f124ce4998993122e0d741f5899f053a26044a1c2b910ad24ce06383ed07e207d435386af0d6614f4481816901d229dc08c829d122e124c5048eb5057224cc10480150042395a481c0bf010922c672184e594b625ea199c35f06b214fc4bb405980b2260c1f68a1e80b3016416fc94307da258a02cc6c707d2016211bc2b905bd016615682b500b205b64bf83ed13e501660fa86ab0e621ab436c86a702921adc358816d11620c1402c8237046a11cc100c00304f5016618289c51336131402c823b000609d202cc91704020af415d824d049e0c14481834f098a08ec35180590a960ccc2728335066e193c0e5874e920f12242f5c4cf09f10cce2f9899282db07d435686d90d5e14f435381490d6e0b4c48b835b069e031c1f68e7d060a09d413d82bb08e6150c11b823b049a01640b682f9120e15e42438ec30bd63954073833303a20db437086e50d2206ac0918391121139561ad835901d20cc472a4ec3866e039c17b87ec920f137c3f5c6310c56182a0b6c7eb05f205b42bc47eb891229ca0b6c2d30bce0cdc073816d120e1faa73ece4314b70fb44f248b19c8625ea363c3e9128e1b1c4588a5b12e626941518ec894b7268c0d981b901c606444d38a5b13491fae48b835b069e0d6415d81ab0dca0bdc3f487eb1cf3192c1b64a5b86b6390c4d083051012039c17b87cc90df0cc443748b187d21b1c4d2829b053a25cc1f889c08d8f251c45886c71cf20d6c1ac818b069922c64d1891705720d6c1ae89a71c8626843a3c30510a51b1e52d89a3122e0ae416986c71d8a269c4d1835b06ba0ab41578573115e22c41828e7d13411b1e2f38ec313620d2c36382a91cf11b1e52d89a3122e0ae416989c10566151c2b4801901aa1d1c07c86c702320b7a52dce7914b6268c48b82b91d9222c47624ec188f212042bc48b1937e18c431581b901aa154c1ef89b7087239dc4d088b10552182a458c35b06ba0aa44d385f3060a22c252dc5951346296c7608e799cf225ca760c9a31d823b264e08ec787d626da760c91705723b04762c9b11d870f8c4db4ec18912006473e89a1122e07fc0df863106b607040dc835d01aa154c1ef85790c0610e44d38063060a26cc3ef8e33026e3a6601f801294b7245c15c835d06b23a62102c20508e209e21f4c35b06ba0fa452d89471d8227042aa82871a1f002c0088d0e9d830fa47278a5b1d7f0f944d84ebd8a6a13d274fc3b50795296e52d82951c9e0fc41f2898a94b70a5c14a8e4f133e0f9c52d44e18d66081a1f4ce4f1d3e0fa4270895b07ce250a270c4e11c9e0f9c1f68a509d77013c75cc00d0105272e00a89ca89c3393c4c584e106b60d742aa82870cef0044005808289c30f944cf43e99d3e0fa405f894287d3245c1f480a309c2393c0fa86af0cee3ae475d83e7016e24aa75dc917014607d435786771d72259c118890a87d33a7c72780bf12b6250c4a883e9051a25ba74ec4851d39))) (q (ReplayFast.packedGroup 6 0xb5c16d87e28a3f3cfc3b3851e8a3b074408f446781a603e20e6c0c308ce09bc133826b0996137c27e84f503fa3e341608485078a1d0c17b851d046607fc43b852111ba20bc32681cd0ed1148643c86490ed214840ce81cd0e6e206469382528e87099c13784cb09ea3e341e282c108ce09ac26f851d09fa1d0c3a888768ec30e345a247519f3219243b488788e871fcc46e88db03a63b7a233c46704de132c27a851d869618bc31485770c11119e41080c3018a3ec4137826704d6132c26f86390c5e18a427e863309ea11ec0fe8f8d058215dc24282330776119c3d3813f028e03d420e84131ab21cfc304827f065214746c0883e8a3b192c28e81d91afd147628e876111e9119e26f84fd0c663ebc3a8864b08ce3dfc3a18d7d0c960db41b582db0fce1f0a3a1c64b113214843a186e706da0dac16d87e70f81119e26f87511f5e13f43f2846690433ec4137826b05a60be417b8466900335f468a44679f5e137c27e87510c960db437286e30e461cd4290846711311d4627e8633113e200228ec64b104220f43a884b10a393d662b985c09e4f15cc2e14db395123612456c32b10d520fe45688ff1b6620fa76ac2e51da93b4e17281151e6a3c9c76947e585b60b5c3f24d4b9ad63d945af489f8dc61cd47ac86510a4223da400cfaf113e0b4c4008f7f10da352c6c288fe9eb323fc78fc64f0a41227e1b6864f113d1f9e19587cc8f871f0478f87c28fcb1f9478f87e69043192c4108f5910793ec61378267099613d41e28f8c9f5f3e640e881cb0f811f1641282d50f893eb60af84388eab18cc3aa47a98efa1ea23cfc1b5037a01bc664477f80560822292c44b0a491df63be877f065e1e7a7d5c1af08d91df619683310ef93ea620b81429f4f07440e3877e9f4b07642334fa381be0f7a7c2c38d15c93df62bd84128f4f04247c2479d81e6354a3ccc27d1efa0c8a1bcc02b06f11dde00a804e8edf1ddc3b782db05b21e623bbc7a70eee0b543ce4fa186fa00fa3aac3bb0ea905ee34d817a866f17cc19b47b98f7a0b5c3dc4f9f987e0e2c62a4f9d81aa03e246cc6490c96236204ac095007d3e1601c8f849f3700940118be69f3307640e681d30f7909fe781827e99072c2c1c68c829f2f31d41c88aea9ec3121c7b04f9589460e0a7c9c1e908d93e3623b8f8c9f2300f47834bc197822aac1c78bd0905b1fc40e3882c9f1f18e431786370c523c347b08f8d88f214627c2c6390c5e18dc3148f8499130e346444f8b80be01740e14c85800e0024050457b806e0e1a1fbc57b06ee32141fb4f8989aa09127c3c06903853e1625282149ed333247b480129f070a3c1934f8183b603cc17b8d5b0322012c0248dde9eff09f47618f7d836a0b3a043c007001a021a7bdc39115193de600c8f77810e3dd600880f883430b6c0d04f73801a0e1a7b8cf210b393dbe26a824299c7006c6714f25867e0a147924f6d839e011437fc3770202369437f86910e1e047c1f9c3e707e53dae17b81449ed303b409f461385ce184a7b3c08b10911c6e23f84810a31068607381d10662112c38d86e10dca1a4434d81a09cdb0c8473683229ecb058412245f5889617d27b1c4cb09e506860d081208daf112c711832f029e1b5a7b0c49b09753d7e26584f48a1f144c2874f5d850a0c8a5b3cb67023d2e3e5c7838d15393d6e17c856d1c493d56172820b1ea93d662588bc49eaf006407c4f5585020b3274dc6290c660be42b685c09c833a6c7204f2785020b3a5e2c2d71e4d184e1408d9c8b430e345e2459d8b42184c2ce4f5382b60f7a7a8c15b031d3d1e222888a8d3b10447a3840a88cb0f7421d41038122040c23245f58bea1a740bb446586ee15fc2324f4f86622042160c2f905813d3632484669e97004400780a087eb040c1fa4f4991360b6442c4dbd86720a1c15944659b7a0eca224c449066211927a3c10f07bd3d1613e8ec2857f03fc15f4f43887210cc0af83dc9e8319342334f3f8c9a118278fc4b11e3d32160d283b295ef321457b474589621d1279eccd7022d22de25888b69e3f193478f84668d3f1a7c0904f3b91163ce62f985ef18bd3cde42282db0f910de624c83788ea7048c3a9859a9e6b04541684f33882a171a3a2c6470e89138627086a69e63003c0274c8d962e0e346464e4b9c961aaa103c499040d3cbe2b2847499ef33dc73d4d6599ee01e2643cb0f071a321a679c38d17d50666679839a82fb0c3c159417b82f606640be49338c5e18a449941a1834205da674c30f06992f665ec839115613186630839115c52c663248d64961b15f46748e0a95ef2bdc5864afd95fa0e2c58c4f2d807610041c44f178cea2eb26fbc6491793074c23349c7800e271a3e5c0091e2d1d5620b8df68e972acc1c68bc88d932aac1c68bc086d30b5c3e542c18c5218cc2ba84b70b81066e3a587550d921b9c160819b06d1345e18982468dd30ddc1fb446588ca345c3744d659aca119a795c20b05a139f61058e7c9e5316dc2124f278afa167a792c15906453c8e02880748e531ca42cf4f218e9a1cea78fc7210a3b1cd428e4f1d80c2020a78dc88b1e33218c19688709e2f00340274f15876e347a789c033070d39b603482448ef31de43c3832f0f2908162a682049aab3554736400187d20002775c0551dd5382e0e78e0a8b930d6c2e44e1383ca384a6e1c1d51b85) (q (ReplayFast.packedGroup 6 0x167e32386e10dc61d3439a8fc70b3d40ee0da83229ebb17747ae4d8b833a362c39b503982b63b140c88ff703253e1e12080651f0d40de2b985c4a06b161c2e34ecf8a0219347678dd2a067087c7384de983a237a2818c5c108413f9e0668fe6a05f12d425b8482800300044a34f3d9e7a070a290c82d1c560aba1b4c3690a4138e60fa8e3900e5312e62583e716e940ae438888905b61f42351c47d08f212ea311c4b90cb60bb42e341ab8b0e0b3a014c1f10d4e1adc788824d098a1aac39881490d661ac467b8d01039219040d58209005240ac35141ab88e2125c13c8623019206aa816c6b719f540ae2a4874ea05305bc03b502785aa1f5a812c85710e20b5c444436986c20da23bac1d103aa1dd2081c5050205408e26284e8a043018c67f501f80aa19a280ec06119fd3af624284d11d79406e0309019831602fc6cc5017890a14d4279501580aa08e60fa84e10d4e11bc35b823889c313840fa4ded82b607840c84b5f888237b2350c08b0d410cf619e8b5e8e2f1614205470d8e2e1c32809c35f0a2a18ea0b1c49f0705057e0b1815e9fe700547f9498594420fb44c25011852e0c8a807c4870975403624484f0a017114c419500982ca178c1914301860207941ba4def8662112c6f78524a00f121c2bc4ffb89123fea0afc15f0025401617d8144961b0b645865003893e104a6d1c1651b45177e2ed85df09053dd60048f748b1312742c48482a00309bc0424fff87d629827fec4cd099e10ca7fdc4cf0905016e22a845100b613241ce44e389863fbc66884e29ff3003c07c4ff780c600640414ff580c6020a7f6c45508a23fb27f9c06300253fc600783dc9fdf115422884c307293fb602b83969fd703540094fe984622a027f3c54d04f13f96261839a9f7f10647df473b81221cea0bcc2b902f13f8e1ae85870c75296e0368a5a9fbf00f47ef4fe18696183265fc5850b812aa665f82148b432aa41c885a09fbf12ac1c34aa9955e0e2c5544dfb862a37ea7eec55b0aae18ea5e6c3e517993f6e2a8854f0c75281e07780f701351d8e04887629407281c50181c2900319444004fd9890a12ea7ebc5830b02120a7eac36d034a1b843488dfc9fa7075416a8de91c150bd632f82f51f9513be32d84ef0b0215ac2e04d8383aa360a7e8c10903ce161c6b982ef02860a64712475f83aa023432784ff0ebd3f3e1778d9699db264c67683989b07360c0564fcd8b0e39f27e5c3451de937f60e78dfc8d271a4c3244dd38c9a374a7e4c6530c0916663238dd30e3e1c843a687350b323f1e30e85229f8b07740c74fc3831e01c402c4fc1880e00ec1c44fbf8b0a1042706c33f1c193ef61c18f951f77129c31d4f859e1a12ea623cf85188d3ee632e841b08d932961f183eb19493ede6a282629f6b0d2c0ca4f3f843a3cfa7b8c4b11ee21d127d9c03707093ec628087449f5f07541b54f2189621c462808f210e21366e0ea864f1b360daa79ac50104a61af43a2c6470e891cee28283b11e6a094a1fbc4ff0c8e12c4291873b0e821c3c1fb4f2589623c927d3c159067e06427d1c109027d3e66638839115d13e46118822f027d0fde36d83f69f1b154c1ec4f6588fe12ea7aac555050d3a4623b8e909e4b3c942914f219e42148a179c34505e63bd27a0c2f11a691d9e32387669e7f087c09f4d9d85d63672400c1d9100137266e483b11e6b1b6c3604005800a07c2460c82911820cbc46b48df8c9a190c46f482b888e10f44154f259e421662192c5d906493c7e0e78fa691b3191c46c4f158b163d5215fc2d9057d36962828da48c27162c3094f078bba3c92762c5d71b2139c62c88f349b0f134c78a481390263d026bfc3bb1e0d35f6251848296cf074c5b34d7790e21f0c4064d6d80d20c5c06d81669a5f00cc783412382461a4c1b24d15994a0f9c5d64ce79a5e2b02647c4a307761462544ca891b092fae1c88a86952315cc2124a8b95160e2c5484b9b87220e346474b4583a23b12544ca891e3d2b2e02d8e7090130c1440447b98f7221e2549cd771c0124ce1f583e3161123d655983f1152523766648d6c88cf0adc23382ae858b0adc16282b48a8b15142a38aca91b7236c54d83e51545236e1f883e7161122b60118046913f109420e810b082520fe31786290c0e24cc2b78d6884c309847c4483d9992051a012c02500462faa416c55f1f4519fe26280550cfe01d2410c1fd103315dc24747e59f5e1f92290ce410f9d07360e6862f0c5214842b986049027193476747f38c9e339c6c3452184ce09bc3f9852105ee01340f181cd0c5e18a47c7860b0c0a0a9c15482330f4e04fa3f9c1cd0c5e18a41e2852103c6013417b860b0c0a0aa43f3c13f028a042c20e43699c820da43ec47c581ce1fea192c3410649148606185208ed31da43e247e59f3220b23e1c32b10c518de31c86370f8338641ed47b9915a204a3b4c2db0f711486290826f039a18bc314860b0c0a15dc2b78f61053a0a9c212823315ee143c7c847679e8212c476747458962148a2cec1fd091d14860e6826b04ce09bc6f983c51f1e18bc31485211f26182c210829d05260a9c678823303fe234c45987ef0e8a2342290c1cd04de37cc2b1862f0c523e4c305842106520a741498cf11112192c29083670dc21d342ce859b096215f445e475187ca2e6a3a1c1fd09e91926327836c8a43) (ReplayFast.packedGroup 6 0x15b4241506f8b0a170a19dc33b04e141b62588598a0d70dbc1385059811641627e1c1b903663f0a782c03b1e0941a66ef818e93ab27541d584d70c153a660ed8d5d031930d661b83e31869379604e801285cf0b9c6f242ed8696056c17647258942127c74c419b8c961c9416b857d0335419e31986290b813eee0e780450d171a2c3a244a389463eea7dfc22104c5054e0a983f48247074409141c388ba070a0ddc1b903753e960ea836c9c4714047114905807a2412328c6511f49067606d819c8eeb07643ba48df8ca2237a7adc0611bf51bfe28286fe8ed30d843b44525838e14926aac5531aa92f162c08f5a8e4b192c5e2461583aa1a043438d270dc61c9430a836c9c3f0b6c4004e1d85f20aba6e2cdf705b2048438f4ccd8cae37123a7c2cd0596189c0d783748613042c7df42bb86120aec15e874e8e1b023437441538e1a054a3a6c3ff07111c2e28882628dd3192c6c1459b86ee1bec38583b30c3a1ba215fcccd1c3d04862be80ff0d221b2c3a68121057e166c0718e1c841308242388276a0cb0fe46c7506386460c7c830c4d91de1417e2d285af0c75280e5018d96a0bb0fb41f38c4c961302046cc8015028115162a28ad30a9a2c2282dc1bd013202740a380af02853b463278ed095df0e341c58aeea0b301146c1505787c62a7a82acad707162b82621c38d0722310a150c2a103ca0a4479f4fd188363f421fac57f07e9414e29c83d0a0a3146c1d783caa09f0f041e74d398cb634e2826ccbf083e1712825c2971f9d411628090449eb3194c7ac4dad8e0636b439246cd8d9a1aa2824c62f0c11302e1c88c0aa08f197c32d8270999b3334381504583fe094a821c58705a10cee19d8ef4a08318b43044b0d8c8e12c4586503f83a219221fac3d307e92be657c838b16253c863238f209adf0cbc6b7503d863e0c840d6862506e940ee32e846ca05b19146c14feb86ee3692711c64f0a451b7e36f8e22837706ec31d4fcf8b0e0b327e3c159063d3ee6632838b18e90f5e229845107ad3d462ca82369e9b0ebc1e74f27875e2b2a775c27d059a0b2c316903a8e8714e43a146238b0e188a73bc62d0c4a170a3bfc6531e4d126624c877e97332e645d283e71935377607981449b9b0a9c15581949b43075c0554d39897217020efc1df0692353a67dc4ff1dbd331e085840c993309f41574c7198e20f8c63c4c7d83ce3ee2380c3770e02368262dc1b5035e06425afcc9d07ce2e9a535cc5b07222b7a533cc9907ca32b2531c3e307ce2a7a52fcec30bb20a64304460f813e183a176c1db01e606420d5c2ed035505560aa80ef0321156e2ad83d882fb05f415b4a4f83b63d42521c48909e9286e1da8e009407129c2c88e6093e3132c266863a93c318942b045718aea123a2b5c6330c52171a207c56b0ae2120a087c10f081d26ce15585c4931f1614207495f9df20ab2100c305040208ea497c1d71e992416255821d19e20852457c3b51e15202600680091c591cd61da8fde89b701b426d82448dfb3f741ef46bb88f228f22f5c47f08f612ea264c48714790cde1f88c7c8603161c7e742a18cbe0c020bcc2d51bb900a611282b0804f009c150898f00520a9c26440298d7627c4150898f02f201c40148a671c7e27841ad81b30372286c0c6816f10110a860148a67004e38fc4f082a514360a544f88305122e06fc1ad81c1036606e41ae829f066d05e60148a67004e38fc4f08917037e0d6c0e0862b036606e41ae863507d227c47e38a1b060a05e4155829f1406170c15c88af0452298a0bcc02914ce009c71f89e107d227c47e38a1b060a245c0df835b038206cc0dc835d131e05e41508a0302860ae43ef811b1b9913261f88a6a82f329ac1f8898e804f1cd40bc802705520162013c9b30052299c0bc8e3f13c207d4357867d0d4e1cb435b80550e6a1aec4f889170552263c06386690056009c2f584c91a721b1456583e7073638f4184824f07661bf45af45eb8c0612242f58a4282f3286c48289b30d7627c450d802914ce1cd448b81bf038206cc0dc835f12be016470289e1060a05e41518a02920b297c4d987350c6206e40fa83e307da1abc527898f0cfa38ac77584391cee278239ac73514d51aee7278a4f0d760f9453540298e6a29ac01489f10d77393c14c8a4f07ce263a014c92f13c21cd4535802913663fac48b81bf06b607040d981b906ba0c14112833790a60ae45014029805201c449789e103de01640fa86ad0db21aec0b4818b1436297c18283368d7707d43558731005201c40f7805900321cd453586bb19ba331c52146bb8552286c2f98a5e805324bc4f0895f0d7626cc71d8a1b00aa131439a8a6b120a245c0df81c1069e06cc0dc8cfb0d6e350478883070612093c0fc8d8d0d5e19f403b829d14060ae40144e3ba05a38ea35dc95f125e278439a8a6b0d760a9c50d816f0556263a35dc6bb1fd70a9c50d492f9f8e286c1af835b1cea290c39a8a6b125e390c4af8feb055626ca7f5c057098607e46c686a70d5e1cb433e839b00ee109c1978e2b040a293a497cfc714360d7c1ad8e751486263c0638e43122e257c02b816f00ee19e433e86690d5e008c0fa892f044e26ca7e3cfc7131e0fb452f4fc78e6a0aa45354dcd844e24ba39ac3eb14bd116e22d8dcc86231564143419d86220a1a057c0171fd502a6054819d015d)))) (q (q (ReplayFast.packedGroup 6 0xcc444551598f6e1f3a224c88510e2222c224880c9a53044c694515784fa352a40ac8150662228a437c32b10dd40160799004a2ab200444d515390021f528a8c62f0c1513be27790c88f9b1f6c19687cc9e9f3d3c44e4897865a21a2407c80f0662225a8a7c0ef01ee004a8a6c64b0c8a228a3dbc7db06621eda88ac62d2229452e07a80ed00254526442913d9b0221c2725cddf2279142672581f489df13bc2c18f588a0f141c284907120cd129648b84a4820721d40818854a28f128c88245d1911621c42e88884820721140818872a28b074c3e751438326065400b8ddea17b057c21a509f8372427a665c1b500de332a79ecddf1e79178e5f78b9886370c6c06d82868003000402c44658bc61192091c0ff024523c63ab90bc906f09f46ce443d887a23c42208836a2833f6c2bc513f8b1a12b2884c18b0522442289ecc65069944ee23b847f0af1307e60f883ca2732c6c1f28b06a26f39c421051359992004c66b8142a2671364121513189b218ea897c24121be3e1a85ac45d216a070a896c3151ee60d6c2518f73062641e2895c49d0b251f1e2a587c69ee7090c120847d1ee544a632a8606a24f3f6c2ac82b4a24b157415751238b0a045a890c2f703f63da27c1cf830699345e0348d16a23f06cc0df813ea23b01a4123511b890a443a88cc48509e9307e00c814495a32b441c68c1e8bbb121c2fc8f84864f0c9c2ee90ee96832a341c68b40a22f09f41a64d118c6618a42e145e18bba17848174cbf86b618ec6888cbea22b13742c451138bba0c9a604c38d18114436316910c988b2b8c1c68c44a1bb43747c35111a1621f2a887c9f109e512a625485c10b0e0852694c07b1a510c5626c8314a21b13742c7415d82ba070c06b8326a1bf003486f4315862a090a885cfdd07b94426193834ca20f0d2c042510588ba0e22881c0b11f16059a880cf4307b143fe2c7863aa1fb0ba483885c0951707341a6476195160e443b050fb88fe0f7287ccb0f072232ba3a8c3ed0ea132863a883f1194143de17b90d6997f1774241445b88b61634241441f884a32fc20f50f580363c72879c1d30ee143c6210846b0806070a877c5e1090543b623e85b0a1d73f74874ce1907b92e4e1f683f118bd2a861f58b76870f128c1c34a9995322a841c68b9295330e441c58a9897232e441c68a9e8b1f163c2c58482a1cf0d7c11e83131992070a872c24709020a1a871c4d70c752d9e5b38bc88b6312042c945a78b4e16c431d4bd195560e445e850e189a2120a86fc011022d437618981c2a1b7100c08b45bb8bf6180431d45ab8b5616ec31d50d987fe18ea85ccfd919c2133485c50d7836206f404d813ea187348c86150d58a22350c78382469ec707347b1440980761022869c9f109e6073485c50d183b60632867c9210722288a646cc7307da2e12605c39115812bee0ac9062958732341c8838b15f52af65618c0b15792b0e1c5838d1585348669084f8a1773f5c2e04f7b825204cc0e14beb95de42ea5a7cf7b169d2ce65f58b38a19b328c1f28cbaa19712b469150c9a18618b47ac506380c2418c12050c78b0e1702770c48b1dc143161f58c80a17342e427950c38ae6194c3034f5d83fa3d72860c1b70362064285fc62d0c4a170285ec117038542ee634839115cd42e67eb8d2ca16f17f47ed50b588020e12859cbbf07222a9a858c12b0276070a857cf8b010542b625c865b1a7e188c855c4a5042942a66ef81c2a14f034c00940b1817602c40e140e1836e06f407050a58ca6428e69186048f0b1e243c282d70f2533a667482b2a143177c2194e699cd207c284fc6310871427626189d08333130c0cc509b80d6019c677442f885e06ea84cc5f309d5425e18e8246a12b177c21c508f80ae39226f3c161002531960b0815d002510262048de695d72bac1c68c6481030064092812f1f16423c040817f0ead3c0678080869b5706c46d5509386ba04240e147e98fd220b204dc0ed01ea026a722c59b1c893b961aa80ff1dc9424611e87e8a11f3e2c00c8dbf0101423632b846c9f53079c0858fa8a1170ce46ea50899a86421e04d8262806b00e401a81c2a10b359c841ce7117dd42060bf81c28ea31d441f183eb173d1d463a88baaa0ff01a40e1427f85ca09fa7b2c3a9074e135c21b454f8af23c142a785510a5d3c167b2857888bb117478244a388ba128a82fc45d20bd27c622e89f08dfb117437e4f3d88ba3cf266fc45d19bd04f622e813c9f0f11747c3431188ba0c42809c45d20251f0622e87c09f0b11747c24f8b88ba3e2a7eec45d1fb93f6e22e8fda9f7b11747de4aa988ba2aa27f1c45d1fc533be22e8cee9e0311747804f0d88ba3c32297c45d0a5d172622e85c88ab311742ac4e0788ba381a707c45d1c1d344e22e8d129c33117470c4deb88ba37aa6e5c45d1b951d5e22e87568e7b117439e44a588ba1292696c45d1a5933ae22e8cea9a2311746884ce188ba338266bc45d19ad18ee22e863aa0fb076c7848142a0f73f5c2e1507988ba3c141c35077800601d2761cec30af138e60b78e389c9339240fc4f5d9eba120a1f0c011048d08161828204875b0f841d6443d888e10f441a5075890211ec27a50738696064275cc0071d7136de1ef85530ba6182222bc35b08ae195c2ec84a28f77190c6db454b8a961eec19687bca0230a9c80850718aea) (q (ReplayFast.packedGroup 6 0x2e6c57e49b38152112425c831f0da210648c382b0863f09b425c844901521b4420d8573063e218e78d9148863f12e4224826f01521b448d582ab1aba0a5c153857304da106c18f90f51d323c2a410c069212d0f8626c831907c20c42368c2331366051225cc4b90891054e42b888110c6054c4414449889202a407980a9089212366a981db1aba356c082911f1b561b4429f8233054e1504298910b0ea1112629c84490a7e02a424681e710423cec7d1482184da40947a3448d8a7e11247a7841d04de0f24285853f08923d3c246865501523d9c89f823310420a9c6864f6787fe0dec11988211ece46327a7c0a9028a3cee79d8232891b112432a853f015209bc11985311ba218343058f3b091a18c40a28d5d1b56348c2568f4f03ce0f0c85a4f4f87920dec20e4f478a7e112413680a918863d1c1198f3b1e9e457a7b3c2a5223d3d1e29f84490a6209b46e891af0b9235da79dc2ab1e8d112629c853f0152112479d81e7078609b4445880d204a21c41988d671f46198c1488bea9e7709b4785c88b101a2214630cd6110e1112629f80a9046611246dd81e70786310c63083831e1644ec09f82a51e7646ba224c26d08913d3e6dd81e707863c2c09f4f47854a183279cc87711360b5c42c4f3383ce3e8a303cd230c0d34366918d0c9ccb11740e190790132004a6e6ccc9007d3666032907e9af3435c1314afb9af24372407c1290f6f3e2c6cc462b8b0a3cca0d0c8710fa2203444581a1111117c61ff9194815314fc0548661101e08cc2f88fcf0b0e0a5c2e045f1815214fc40787b70c5610541e1826904da040c2f887d08c5718ac1e18afa901f1edc29f80a904da0f0c6e6880e8cdf0e0c1c2847d0cdd373689b8368901f0da43318af68f6f14e4732853f015219841378c4323320f0c8ce8415070a0e0c003800d08ee11f404190bb04da08cc13482a7020643246e691af0f6e211c43f880f1eda1e2a732c26f04da09a47324c4398864152732c88910e21f44423878b0c9641625bec2db111122fe5be8adc88c742fc89440a9a26246b432d80a91f9e161c23185c0815302a4136915e9007235445f82d51005338e671876c9c6f1f4462ec8710be30b5442b45d190fa200444e40a9a26246b432d80a9209913be79c8c630be23172222c44510ee0cb47a78fc710d1118e14b8232815344c48d6826f04da13bc1348233055645d405485d11ece338c71b81cf1e8e118c3908687008a02b40458e6510893d9e0ca91589d4b1d247b380ac95f7196c75a8d3f15ee16147de45d18ba244f471b45d18faa36043e740a9a26246b413784ef04da09a4119829722ea01c42e88afb010a3f1c3e68ce3039e38dc7a384630e421a1c02280a89c6f21dc16a885899c73a943c44afb9c6e2bec67145d1a26246b4277826d0ba146be61c839115a9044e2698d1a813b044c04e5131897246b2892c921127e17bc49d4fa1a24a1fb25c9ca9d07e22c425bec38d187d027604e8fa095432e4c417caa116f9207672191311ded1da63b4881d0f7a0b6441751ad84da387a3c8c78910021e428d5c53f046546a61d0806e99970b34165858f037a133c66551a7837a332a8d2c7890f260b6c3b6515f86524522741d15f056d043e1438e4d021d302e6058c1898db3f741ec47f598ee0f9463647ed855e3a0c15b47c7808a0afa366c0a119ad152e2a587c70fea0cac3f642e185c21b340fa46639fbe46721bac1e50cc60dd28d1c4090781468626289d08eb306c43ac519f893e44127dbc5170c1e027c7db442f885e070a786cf0d0905467673883831e16129c16851978a2e465a8cdc2cd08120b2a8cccadd072231528cbc09f04c5465631d84a30b253fe6006816700693d5e0038ff89a13163c1664315a0e2033e26a84d919d502c67ab8f7501a2033c0588d98859306dc131425f86e60dc418a8d091ede097c31d82c921b9464e06b8286a32302fc78e518f84b23e228c6cd230c75462e2c28eb49dbf140476f465f8cbe3bd247fc64906da236447f5183a3060e228c4cd4304c5432e6f990caa30f2fbc3a84897913a225c43b518581ae355a8c1c5e5094543fe2fe85f721fd45b60af843a831306240c181c2a21b18cc88640d781ae45b2650c5f317ad18ae31a862b0b8d1d463a88ca0a06b197481a51818c6a18ac2e046fd891227c42fb84f2885f10bc37e50e389a60eaa791c6530b813c5e0518f2289a7134c87146759e2e19d41f68cb69cdf0ed47378f12a2ff194c30450ff86ba43fa5a6cb4d02de2e82751c3171d460a1a8bed0711a21445e15b9117056545ee5d183f11961454e8a987cea2f30f1c1e08a5b201239d270fc8890fa221c470f88849a1717bc6854c9b87c6326a8bbc4890bfa27c427a458b859a162c2bc505b839a16ea7b6c5051ed93efe0d8905a9ec709bc7b14ed38a2e3efa2aec5911da50c6e2ae831a894b07fc2524def8c8a37ba52fc34114bd45d6442880110e145ce6ef807e902b205443d453b901e21d20cec2b3033a0ada296c52d0a7606ea8b8c5670be945be2c782d0988331041c68ade9917322c1c68b14a2db036c0e1516b81da050a8b4c4fb07f200fa37ece190df920e62228447888e20e28b3c7d511360b6c43b5165a2ba330a22dc45b0c751f363e687cea2c7195430551619e9e21da8afc2b306820a1a8aec07b00fa004a8adc80d10e2) (ReplayFast.packedGroup 6 0xbdc13782b10336025420c83630452088424284b50b5216e418080ed088e0abc86981b90649111e242826f088e0d341ad910e888f09bc242905b088e06e40b183b5213e3e0c21e8a5107ca29da223c485078e34647af83c086c702540cd82b105ee0d8c15290bf088d0d8e1588129016a078c17b80952302070c85f841903360d8c223d17f1bc50d8e07a82331b1e1654133826b023209bc051829106c600842d08afd008e41d427b8d510bce151472943638952194c7254095833609bc04a83219d0e3f6204ac1e30336107413782f709be0ac4094826704d602d4190848b042e0a947b18e71088e02545f58c4315fa448479c836306b63a5c3dc83eb0a3d0d8e13781c30e7e0584035886d0f720f042cb8cfb0a3e0d8c4154447854a0a5420e83f9088e0d6c39390ce888f0ffc1fc848b0cce35ac223872790da1ee433fc4b112bd199e333910e888f3e6422383e515e5111e7cc839107ca3202190c1e30336107417b82b10252099c13580b5046607fc48b81c3029603d422382af0cfe0c841378507231a104a33fc23310b2396a223c0e306520a4467889050e4e310a190c2111162057c290419b84d6066c19084b7096a457c8618f0a888b078c0e181611aed0c860cd82b104d60bdc85f8445052a0a9419090c910c5111620c82331b1e028c8b4419b856204a413580b505ee078c137841d033608a411085eb1ce203d48af8e8f0fda070c0b08f69012a0df41e3419b883a0bdc158812904ce09ac05a80a30336202c10b844517d62bf456185ef0cfd111620e8e7110160a5407183f9088a22640a590cf1ef5111630691610f5232742228446993b0e4464e4899a35e1c9e3938f3890170abc119880b10b309f43de480b8146396c8b4419b81c609ac05a81e304de0ca41528291046633c40ff89170386052c0cd87279b0221ec393880a8337216443b889b03362264258889a85630bdc0f18fa323320ac42838750a33309ac8af50e580d2035c18b90e4915f22bc3cf4dc7836a371a8c6cf3b09ed10e61db8438a2d3168455e8cf70ec145666c78263232e3e5233fcac30ec219fc55e46fd8bde2b0a01fc03f1c950eb606e83ac885b18b431286fc875b01ac21683ac8f4311fc23d84bb0f41455e8cf91159b1e08ca2cfc4b10b3d404e27b8e871a290c9627b90751caa0c923f8c8811112221c1fb887e8eeb1dd480947a58eea1fc40e787a4a1e7055c66090ed21c51fc63ba90130fe11a860e786a0a1e3204444e832f10d1404e0eb90f29ecb3d9421a4fdd811602443c64f0180ba02822f8c4cd0be227c26e1cfdd23291ef66bb91488ed71dac3de406f8d1a1d6403748fb889e114c22a88fa881f103c7eb9012918b129410a45cd8b9e173446246158c2a370a652c63b095a177a4afcca51939026e0d881bd0136050a461c95f056d038613180e1210d1b3619788c281f33dd436680f89d133a2480685af0b4a27c2751cf011d712f4e0348ea28a27144c5e9462b8cba18aa769c09f1da5434e13790d285770d4c15d498ba1e2262a722c4ff1c89048616c8120a207001c8b440bd817a440a87ec633222917762ff85dca1ab161c87e4f89a1aa3e222a7c4870a9d275603189d49bdf07446f7513d8682455a232c16508c9048e16a8122a20f09bc8834cfb9dbe33ec4245131966605d40b98b1c85070a141415129908a200442651279bbe064a84ac2712113083c13150799e5606f470450598416421a82ac21d232e09c25b6d18f0c752cce5b68c3702e22cca826c4ff111d412630782709a9713446a58dc09f57215440088589ae319dc0428d49050d0f861f0863a960b082c13849338cae35c2192c325050d1ea64998b048f430854119458f8212163c76a4781859a0b2c3138faa8efb0884738432b8f521df43d0832b0f010b261648dc6a083079c06b48f3888223ca7e3c18703021d5a333c4690ccd319e633838b18f13cc60058f30885f0ff41fd842e8ea715f407f8752983700cc6bf4b0183c20632566cacd071a306a564c38b15912bd657a838b16013eb62fb85fd1f092c0e58883e5160537366e680129b8b074c6e24f3d81ee3cf211ac3050469287e17b8a1e9f073544766847f21293db61fc8bee971b0fb45c64e0180ce38027b3c08b008a40b26f2c0991bc9323e4f88c8f0c753d3e2878bd29e8f18a48244f3b8c4e4102549c3cb1f260f1a1d2ca9307492f4e1bd913e97972f2c1f28bd29d330e947008ddb1ee9394e72981f49b6f01540518e3898ef31dc6394d159a4618222adc5d70ab534365428bd707222e9c0b78b52996f167c81f4bcd8c8a3f4a41bc8371799326e7ee8d5097af2bb41c88c7894cf326c5334bcd979a2f5a64eccb707ca327264dc3eb193531de1f58c7690cb189c4324bcf9ae236da19bc337170d26ce8cb83cc85070a0c84448658c5a18cc22d483787d60f8c5e746a186ae1a823f4c71b224d1b4600190288a0f1fa472644b984fa20dc3168320891b2244439832d10c9118e26b8d1e8893021407b8185215d0c7e68a83f107ca2e72054c539089212e418f91ab091a0a9423180a90da203cc136841b1e15123625c84490cb60c7c2e0826d0a0e26cc2468d630699123624680a897372a641f88afc8a0f09a48d580a91aba112425c831f217e09b44d98341067e3e0c32d91810a0e1b4420c84db0ea2442c7d68c6c95fb))) (q (ReplayFast.packedGroup 6 0x9c23ddc369018118760ca861d1019149e11787ba89db195424385f709da149c85b8f0c92b708cc333906a9267013420d83d091ff14cc88c48df9fc6448a46cc46d0cc20f2a3ddc2210151190e32188d90f75237639081a51a0923660d28dae915f022c2808fba913f0b6c65b4899839e011432582db0e933f546c1459b811a1d242cd868090fb133c52148759bf62db236fc6df1b2521b66d98e228ffb076446781d10ff907660ec914490b7216c43c486392a2269467b89d890b70134137902710b5162635184851fb2162480148619e921f5242fc4871e0921666628c52907318a48a848339c5e4452416c49f19e908de48b8a11046e27f2415c5f309d1207e10b80a8902316cc2a7480ba106141a08bc401022d201e258886c8fd314e471a40a1805a02823dec3f9227d1d3675c8489079613dc74391771ebe1d341e0441186f61042171c0850a7213dc1e890750cae0d2c23590131e8e3cec7d38191091620740db82b51ae20b8c77447a7810a1e7e27b8ec907a11c9e17b85390e4d1cfe02291528e4f0b9417c88570fa222243c58b0d110d1c966bb8f968e3f41541e5467f961a217a211c4010845199e17c81208637189c4f04121845e04820d0c5011ee1048618d80bf0342199c137829b20ea0a7c0908ddb1ab2222433f88868ccf0684178831b053e0a2c14d812104de3a1c27b804d1eae256c1338d4b1ad60d966bb8bea83430c6c0d080c5053602fc17882d30c1a351c78d836483430c6c14d860d05e201340d0412185e2048230ec61d16422d3230ecb85167605c4639431b845e0c6a300c61d1631045e01d8116863709ac18d82f90ccd0c6e137831b044a180427b8933056a20b43a84601863609bc27b86011f263a1c83a82e505f2416c2c983fb0ea10c6e18d872504d6089417c812185a60b94090431b85f21c94306822504d6087405a8267017e031438f872506360b4c0ca826f06ca20548bd84b1110d0c6e1e2826f216a11a417282b50fd2035c18d8287070e3ef40b091030ea11c9613582d305f20ca41b2c88904de178c438888703a2167c1b24121809a09bc7d586cb11b2454c6e2812103a221da090c6cb11b2371409088770dc223fa38fc225017e099c13582f90cce0f1405187610b4233dc847887f1b92211a365d15510f5199e0268e1e8bc701343e84441901a1104441455790e60fdc43a454587fa43a228fc86110f912b602b80551825128e3028d632195101620284a70aae164a230c2f71aa511166df8142809b013405f801d01e61112223c3250465111600e82f71aba3f1221ec10522d5078e2f182b2803b078c00e802683c7030c05f801d05ee10f40f18d250d1a08a48ab82f7087a08a400e814501ea078c41e80510d9200740518e49168110f600e82f7028a078c692868d0eb211148ab9105055611fc21e4445803a2bda21ed0e914cd06ee251838881f70edc03580fb037510c60488e4487eb2c6c1c68c9087c32fbc159401d809a007204ac8390129007605f801c878f17dc2fe9194863b06ec18e881c856336f415b4095913a112c408401d85ee078c13780b5012a00741588dbb083611a435185eb078e099c7d18d5d223e090c89590e90ea2121c7b083e11d850ac600e8095016a078c13782b1078e106413384db07ea18e41ad8241001a38bc70b43f582523dec7c38069063a463c66f43c784de1a8c1338243048a0d6c0348f7a8563007404a80b505ee078c137813f1aba447c3f3810b233e16cc11483c7003e2374036860f078205f47b7401d856200721b1cec10489007604a80b505ee078c137826b04ce136c1b182170742007420c8301078e10c41558d5d223e355421a82a7087a432444288df08c2343438f881f106620d438783f48863106426d918120ce0f0421881291ef63e1c0b287c10877257c1c887a88863106409f8f2d08fe43a43a843a18916395200ec363042e0254133826b016a0bdc0f1826f078e1f9c20e801d013a0e841ad87bc874710ec3178ca4874304a466b8f7b1bce3e1a1b1c09504ce136c05a82f703c609bc1198e9306c610646c783c707821e9c83f918e86c70bdc05a809504ce08cc13781e31d261f9c20e81291ef63e1c86e831702c224148c7917885630bdc158432780d60ea2192c1ff122e3e8c6ae8aa8812b09bc04a841b05ee0f146dd87f08563106c1e28dbb04de1fc207dc4310755025604a826704d602d417b81e304de03ec24482b1064a0aac7b180ed0532378c2b9856f0bfa17dc6b5841d19e20c9c1908232864f07fc25289171ff6085421784331ff10c96137848903c6447c3f385af0b4a15cc88742b18912180c154834d1d223574149832681f70254133826b016a0bdc13782b101f604a41558299078e0c9420c85af0b4a15b42d985750a1e08cc8a481ff1b1e245c1e08f7b088a417c21890e2864b107489d8cf1201e08cc72d82c3a04a310a07dc2f7012a09ac8af82b103c609bc7d1813f0fce03ec083810b0b4a15b42d98575078e143c8a491611072237c2308d0d0e3e1b2c161821703f64484457879f074612b424142c3855a08cc29d880704e607fc2bf82c28563099c05a81e304de179c2b981cd0aee1f9c20e8299025203b407a82ab19e20f1c15886a30976162424f8725113e0f041d08e2a856308cc72d8ac30b4225dc55e419b8bae3d0a04ac26b016a) (q (ReplayFast.packedGroup 6 0x11d43534bfd94fe17bc53d4a47855602fc5238b6d8462149c71a4a47922e07fc00c8027054608cc09b80b71d75216e5238a7a8b6b16cc42f44ef89de30f461b85ed187513b6137885a866b19043278334879312242768fac863b1214748831d09750bee2fb8ffb091243843f540eb8b6a0f2407980eb067e401417d822b056d16d61e480f301d616d434fc23102890f260ed80f301d60c0c0a28d3f1c1a38440268b6c81d7106c026869f01d605641ad8f7b01e237941e4469f83b63e9a2dcc25504650c762dc85a922350b1e1af835b1c6a0f147b940d781ae464c18e82c71f1505ae0b5869e97c307fc7384bb18ae60be47914865a05e42fa058c80f0161102e432840a899b13346904b6ba20e44225a6c011001208f48434abfa34e44341684a5f81862afc52f8c1504de30341c68391180e3044598c49f1637121c7504b1182de2032569ce5308e6363252fc3eb181d27f6138836f0465139e24f80d51c660fe41ed847b0bb6058c1dd8ce086932c445d88c130d5e19f41a480a3018602fc5698b31071a30845a68cf719b62ff21a4c3491866304c35587310d5e19f4353872d13fa2cc42738c2314be2b4c58d8c21071608c46184b1b98261a9c39689fd16621abc33e86ab0e620d2461984e71846336c1da8bfd0796146c6804a5f87220e346188c210a7e3a7a4fec9fd00322dac1f68c2c93fb0d246198c130d561cc4353872d1e3a2ff47fa8c231a06414456543498a7227f459880bf120613dc1a483d093fb2c6c5f08c8117fa2c445d88a5f186208c45698023202a092c242853913fa0e34610849f1fb230ac2dc85a9191e27c4691901699033af46188a5f985630b41c883ed15a60e2c52f80331841304e58881f317612f3e00b81371f392db600a8f1c969b2cc44c98c2296372c6c1108c309637087c58d480f8266203a59dc18b1205203e026880e920b12ac01e890507112c6e1c88ad29633089458c4b11844e08a45698391186129de29c83a094bf2dac508c0c31cfd1ae60fc89d10d5211bc746467b80aa1ae433d87311a8201dc197902291bf01ac88846a196220e4465846078ca612d425b8606815702ac6d087a4863b004c108828685c71404409409385c615cc04942e385c63f82049c2e31fc2024c1a58f8081270c74764846b012609bc46f83c305c6195c2108a1100e20d2c2bb81910c16052c2ea855d0d4128460498fb493ab002c007867720d1237e134831d81260c747da48398f46229c46988d1115e1fba3a6d1590c1d0c76171834b1072237c0498ded0cae2754764846b032206dc1e0860b1ba20c741a4874d232e15dc77e474d91be0f14049834b1bda195c171860b10722754764846b032206dc1e083490aee348c1bd8a5105e609c21a4c8df078a0b8c32b8ec90c1a37cc6b1860506860d243a6881d0bae044c82483bd0312425479648e788a6114447346a18f1621fc42b87d1108e115435048df91be0f2a350c0ff0d4127be106827091bf024c1a580bf032922c6138825b04650e06235801501721d5c3bb812b215d0486302812107011d3617180930cae18c47e182a70c090b8e1a582e28bf709c410b918885c714e40498195017e0f2c0498ec908d60d2c0c881b9036e065462d83c5078617ec3a690af00360b8c15b47eb8c1e465c28b90d91b1d17ee0498ec908d6133c660907285bf0ae44f7409381261fac2678cc11d9211ac32b853911623fdc16f8193069217ec6a287e904e241d450883b9076e465c7bd8e07038618ec01a88df1315284670083a511ff15140e148b181261fac02683c5017e0d2c74c47eb9d92024c23587eb078a34ac05f8a108fd7024c1a58ec908d6195c81c87eb0c16374408985d51982064a2c4ce2b1ab2174c30243218a660c821c0d0bf0c0904862ea85d3205d024e76480f30696024c0908a510c190486079809306963b2409084210ae645fc85f85d511fd048676480f305f21082049cec506963b24235815514be03dc32b841516760e041518b1b1fc2182479d9013078a024c31885890826341c090438196763b2420a8ec5069611ac0aa8a5f01ee03cc53b81df169a0f1404988b107022db47438e9d01860da46214b6d9d9211ac6e887eb082616266948cc287030d2c764846b02aa024c1e284150cae10042c4860d0c161fac2bb81c31a460e046ef45899fbe16247438f1304652d361a58b3b16823b2407b846b02aa0f2c6f283c108020df48938e3508912d0631986391e8e45dc41c4b3b84de2c6c0ef8b3a9163198c4584b3b9d921054079826f11121f443c58b21913221c258dc2a30e4e3f8253bc34b14ed2c66113881e94ef0aac32b860d0c1217543a14a5f8cae38ac5e74a518ae610824f0ce6b03f11eee0de91a288f311e4393853909ee14e423c89e11df609c424584890cae0f2c23681ad03ce1eec10f87cb232e3b9c52f817c8f771224242848b0466082c2e287ba93c314e423c83d08e4b398488a45bf802e050a23cceed0916121406189e1046607fc48b826704d616fc23c8a511cb6363c89e859120b61c92528c48515ed0f761ee8a66948705d440649e18186122401386668b7f14e42df84f68f3f030c33345bf93c23ed43cf848b0912121423d8a430372055c0ac80c303023cec2df812101ee09fc3f64a4393c21e7c0ee8a118696064a4f0c0bf0f3f14e43cf49d99f6e) (ReplayFast.packedGroup 6 0x19046b786991a390e760fa86af0cfa1a9c35b89d712ee350436b8e3c82c70ccc072867903ea1a9c39681490d661adc1488329095e245c0df81b306ba0d7c1ac8163090a1c3c5b680a310d20e74485894f129625444ab88ad057213b4362811d10da21521cec0a303ea1abc33e8cf71326297a0b1c91713f624ec507838d0572009c51c8dff1fce11bc2388a5704f203541fc83db0006058c21383af076a0e745254679846203941148333128e19e44d0c0a316d919e6114891306b60d7c33c8e3f1cea26fc4d78ced071a0ebc7b989aa8cf308a47638917122626844e0802300aa39ec14c867913463a2c1c689b1004e26ac39cc5531c651a6e1fc816281cb039411482310a4e25cc48983f1071a27040138b31135503961148059037e06cc1af81f90d5e19f407284850e1e2db4051886919ee264c4ef40e5845201640fc86af0cfa08c40d981bf1f220ca4257835b06be039427282411e2e2db2072c1f90d561cc4357867d0d4e1adc1ac8cf71c7a03948d08f111a82408c280864108961ce429183f10e821a6c051873f1add039607289168e7307e435587310d5e19f435386b7122e38f439c80e59276266c01180e5203d1ce68d08f111a82408c28085cf0c82112c29187391a7925ee4bd83f113d5281e1ac9148933f013473f90d100e2089c02c498b84c6465c697495b87f23a9a47ccb8711670f8c5c1472991662e2c5918175175115f61aa857d0e5122f61da8d1e91770fe421048b3916605cc0b78b5491672cfc0b88c7a914b0fc41f68cac90d3133c70d472f94b640246a242018bde1314811872f0d6e05242a38200903f0e441178b88901f074c409458d89b63e1c8998f6f0b1a18ea129c50104a51fe617c85c48fc7120c69189f10c151eee05f829e803b042c7c5801c8f4b1424407474d813e1d320aec35b02b9112628484488103142404047758a12344a293c2310a4d163631987ba88231634208445f8f4a117c3ba40db81b62f4a3eec4d11af50d0e13783428f6f06142849080860f0d7c8c242bb860e0aea3d8c6351315007600e8b088f4f14243db479f891243fa279c26f068633646b584f284ff161c13f479791ba36d23b8cac3157a46842d0473f838e07240e587708dbf17641a090110c110d0e1a183a188f239521a1c267068638fc36f879e8687134412283a11b823b841a186df009a3dd40be43a181860e846e086df0bb20d048bf4713a2622ccc59b816f16ed0e8602684250e261b7c6e085d909a209140068e3f0cae18248558c0f0742256a389cdc109a209140348f448687077427b82671c0a37041a18d468e1f134471f8afa8dbf122472a44cb8996146228ec73f0f210fce43b889d0dbe21a21a8c57f07e61e8c3cb87ab0f361ec41a8851c8aff15fc327864511f115fe468864111a90fce1f988d1114e232c45983570a390fce1a883f30ffe1fe43ee87e30a3b114c2bf85010e26367a1f9ce151fa622ec45287030d0a1a4438783f30a390afe4388847057e22123b9c8d111ee0b5c45e456b9a7e15ac26e4443856605f4726443f974a1dcc5518391175a10fc1148b62887f10fc22180bf1649110e21f80a30ee62a8c67b838d16d22e5440f8a06887f1e9c5cb87731546110c5d78391071a2eb45ca849f1756130c0fa86a70d561cb43988cdd0ea210fc1fc8395075e0e0a40fc443175e06645d547a78ee62a8c3d3838d1d3e2e523b9c22d18422c9405c80150f4e2eac4cf881f172a00cc3bb813b02563e2c0098773077a38645cf4c21844e2d8c2218baf175606645cb8231175a0e2c3a88b9507f20ed47654c0d9a463382603c3b51e25110e2218c070886089c60644438886030c5518c230f4e267c5d28c0f890a3a1c7af90b8888730845518b630f4e303c2428e5516d207d4353872d0f4e0f2c221838d1729303e6108c0e98470e445d64c21903e2e543d38e87174a398c5d58b9f87c62e7a60ac90309ee304e04983d088870ebc1da8acb172d066602b81f90332130c4f084431b191e9e3d38527181f2eb4606c3911545301e1148bac97fb09bc75c47a78f4e207c5ca47a78a361e9c1138b6313a213142618b69140f336c5cb481f84620e2c5d647a78a722eba3b9c04d04622eb41e78fa91d960e2c5ca474f802a3fd2312c7b30ee61e8c5a287aa8a8b154c2a2431b9b1e465c7d99158853f021414a829f054a0aac284801902fe061407987a703fa207c8318229042e089c05482711dea1d3c3128629010601740318f8b21be137450384070636120c7a783ca940f0f041e5481f84d2085c40f8185140e18a428b846d0799281e50390f504c51e9e40f829f044e085c05487a6944f0444165481f844e0a7c152881f144e2dae69a83d0944f0a7c5138227103e09c2513c019144e020a523ca4718a2317a523cc5107ca3132513ca0700c2289c3178a46944f01845038a27148f085c1314a2780c200340c2850902fe281c0e180f3052a0a7c15586330c5209742868fcb059a3cf40fe83fd0ac217ea4f6c6611c411426756891703fe142411789c5846202a2284c07107d2142448b81ff138a390c523863103720d645b582ae938b089c05445099c86146c5238071044a0a2c11689c5053627b436381f3144e216c53d8bfd0a11289e3558731072224ec48d91251d6d27b648b8a27134e288c4f68a2513b607dc2498547098a))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec4848329122e29ec42d83f114fe0a4c4fb80c703e627441f68d8d0d4e19040a4829d04f6283469e82b90eb605b413c82750a0215243524027804e08b4039802700160004487829d00b101ce013829b0001009e039800b123e0e2c0138a01018600cc73f898107da2822039c073073a063403980fd009a0e740008e35009a05ac28d8027026e064c4cd83ed14e5064e1c5835b06be07e44e886b923421aac25e84c30b2a1cc412189df09d627744bd8c070bce44ea0b5c329004e0e2c0c989ab12e606e476583c3140d03f603980e5122e07fc119835d06b205ac07e807300020aa44b98027071626ac0618f3103723a9c5ae41b987f20f9c4d8416b80e6039448b849303fe08cc01381f70d5219b40b584250b2a12cc061851b1c6905ae03980e5122e07fc119849303ee05ac354866d0716002c318835b03720d7431a835f06b20da42ca8f590c5612cc401851b01863cc41a88ea7086e17320d9d13b180d05ae072835d06b203f68c0836880e7002c0008227054a243c153805987e224fa005c00101ca002c1c882a5132e0fc41538a7e8017039400580e500020e444dd8059014601ca02cc05900e738d43f4851b14f6216c4e8405986520d641378cf7071a279c51a82c722910006072891703fe08dc0008041046603940df82371c7e000448b80230c7207041a7835905a601640d989091446279c4dd805503f214e411c86a70d5e093480f867d1dd2028c71c88ad00e6071c07e816a83670e44000405981ca08dc000800b80b214241c88966800306fc000800b123e063606187e8801706fc71f823709be245c1ad834f06ba08b449089131202246c0fb86a70d5a1adc36c800b0a120a2c485891d00aa0c1411a88530476093c29c82bd098e21ac19a8dd6801708dc4898921037e38fc48d8059121e36dc3f440018002028c3f481be800308dc07282d3122e07fc1ad835d05be00040c691810aaa0a1c005800f1c5a08ca0c6c35d06b209243b7400181ca08dc000807105a606cc0dc835d06b201341ce8027026e06343c28e4f06b60d648c085730656260c1f38a1885bf08dc07282d305be0ccc1ce8027026e0ab21cec0e519f90cce1ae835919c50b7e169891703fe030c1194249809a0d741ac836880030b4c00083e9055d08de0df80e5044e089458c8e35009a38fc48b835b06ba0d6411b83911446279c506836923020aac14b899713ee046c15c83050fbd08de48b835b06ba0d64490891f12360da48c08297123a0ae43a341bf81ca06cc0dc835d06b206fc11b8227044a2c6471a804d0722248448f83690492460403882ab031a2c444874249872202fc4854237922e06fc249823707d20004363805903ee142435386ab12de254c4a7896b0e6217bc2a38cdd1ce63aaa11bc0e506b60d7c11b8a25134e07dc35590cf0e62030c71a851b1a02340c4ed8e75142908de03881bf046e26fc0fb86a90cda0e4449d81bf122e0d641168a0f004e124c0dc835d018638d428d84b30716165451c8369006604dc4cf8729101908de03881bf06b606cc1af8237097a131412183910716246c4ee80332286290c4f2423780e206fc0d981b9046e1ccc358839103ee244c0618193031a2c444b9423786b60d6478c84e8837f039453d885b01ca06fc51189bb03ea1aac398882b14dd06fe0728a23036606e41ae8359044a2c645068e35009a02fc4b3836923020aac0c68b11132d064e1c58027135600cc73f40018002142402c40e584520b7c2938237045e269412480e5066617ac4d38917037e0d6c0d981b906ba0d7c1ac8193136e05d43b4804d1f223a144d182b91046206c3bd8817104a0c143ae86bd1f610b7e11b80e505be270470e8e4f1d7d092611b82290d8d08de072833303de08dc00083e9045e0aba11bc22f0492121c11b891703fe08c4054891f03e61a9c35982df0bd612ec24f892509320ae448e8e4f1d0a24ac1f3890e85bf16cc013424984620394117823703de24fc1f2892b1c9e0aba11bc22f122e01040ff80a9046e092424382df004e16cc25d849f071a28e216fc249004e245c0ff8041015216cc0fa86a70d663a742f5849f071a280416f8e4f1d0a28b41f3898685bf245c248849f05be37fa124c0e503de3a3c48b81ff008202a4240835b03e61abc33e823706be0e341ce824908e2015402b89e913ba286c4ef447183e61abc33e89a100e90e760f78e8f004e17ac15b805100ee05a44998f74846f245c0ff8041015207bc072835b06be07e435786ad0d560e34013867d0d9e1cc41ce8e750a060adc74784710902028c0228249046e003403b84e502d23dd2281c4870b6612ec42f849f0bce337451444e58c720704747847f0bd6106420d8389209d08de1af835b1cea014402b8249142a12f424086a31a623a142ca85b3046d11c60f7835b06be01d4028824909021a8c2d98e8e873b07e4357867d071a2db4051804d132633dc6b284e513be27740b481639eae20b2072c333095e0d6c1af832901ca038c11482910cf208bc118816303ea1a9c35786b3029219f45b680a3009a1b5c67b807500a20904431839d08e2246a276c1c909d90e760fa86af0cfa275c1ce8e3d039239ea238c91700460d741ac82b91bfe080c23784710a06274413c800320ee39a402287f30fc11b5e000896f07d6258a276cd011e22350471e90230896) (q (ReplayFast.packedGroup 6 0x3cc04c8a4f05d6076c0ad846902b2105c20d8093009a0e0433b8fa30c6a10dc21a8e2708c63fd418883c30036050c159885f05850bae3178d871b21064631b8f4b07b5056604c841703b605640db83bd0fc5056604c841703ee11a4079809303b601340ac81c3031e16bc22e8191027a173408283c307763d6c31a874d086a0cec31d4159813211a420b809302b2056c17583830bca111a175c09908d2105c049815b077603cc0ed84b308360bac300875085d70eec07981b503b602642348417012605640ad863b006604fc20d847b1a6e0bac31c42498832179446241438cca0bca078c56b20e102663f480490fd2076c02688d910220264236862913da3bec2df80f1028641f408280151fe6004c1e080610ed503c60788125049102660ed81bd005a02642224811845a1fa2405c04b009209223f5c3bd006609223f4c0f31ed51f8e22e83848cbf0bfc32f45bf8216076c12485bf1a491036085840d1f7e0f023f0c4d909d91f7e23585ae8f8309741384799854a0a6c119477b9ac62ec23b7c51504e11dae18d82708a2b1454844476984e20b9483c476790f61f3c43c8b0d10a91d7640681cb03921e2200ec59306010006000801c8eb700043f1458d800216323abc0012325151600085448e8f000488840d78002035a18ec00106391cfe0008c0c879300041e4473d8002426a273c00109cd1cce0008fc68163000405847298002237a387c0011b31102e000840a84bf000412f438180020e0237ec0010fd51b6600088748daf000440841bb800206ea1d1c00107451b1e00090e4878f00041e345f1800217c235ec00121e51ae60008dc28d530004897469380023a2207cc00101f119e60008ca4885f0004217466f8002326a336c00118d9044e00081128ccf0004732463b8002460a31cc001232918d6000910a8c6300048cf431580020c52067c001019d184e00090e2885b0004216418980020622269c00109a516ee00085ba88b7000422d4601800245022eec00111e1173600091468b5f000485a45ab800244d22d3c0010bb916260009104817b000405e455980023dea2a7c00121610e1e00083868a9300042d3452f800216aa293c001216d147e00090ac806b000401a450980023a8a281c0010a9d1176000845c89db000482f44e5800227c2263c00119bd04f6000813c897b00047c3431180020c42259c0010f8112660008f8488e300047c5445980023f6a223c0011f7910660008aa887d3000422c439d800233ba1afc0010a5d0d760008d5486b700042ac4359800237aa1a8c0010ead0cd6000873c86670004696432b800233aa182c00119ad0c06000863a838700040e1416d800243aa06dc00111fd02ee000817f229e061422e403980020c040758061060a0cac2dc82331de2090423e833302da085401c80bb02b23a8a05dcef108fa3de405d80db05590cce778847d00c20904830918f06260cfc05d8fe3017e411a05dc001042a2aa405d89c6865702fc87a4245848a083c83843058602018489d8ec11dee09142dc81fb054e3d740ac8eee8603000418080cf0b5a40bc7ed82591de10c068038ec100c23bdc1228f0704ce0212075c061009a02140ed8083002a307c18080eb0b5e16942ba8f8910390c0602680610106005475c80851b7e076c89d8c1f060a43d418043058b66401c2408f071ded0c062dc844683830fb40e042fb8fb212c43eb42ef837a3df2162c1cf1b710a8608483011ae60a842c38d7305de0c1416282971a710b1618286230602084c00082fb0832161c182830106560b142d9865b0c2615d46b48fd102124354269833506650d3e0ed8f3e8667363c199433583623cfa199c3c11db10cae2c382ef060a35cc14c8d38860b0c040268b0485f735cc149858706020bbc0268d3916090b7e000865d009208c469f862b03763e7a0bcc1d102f10b1e406886f0a3d0af657e86fd17d50ad63b384b10c0109ee0e481cb0fde01343d142758ade15dc241424d8002366489a42498002076c854423b83ce1ad211bc6050bae16220fbc3b50cdd06fe00083f91aa900a601482b4832706fc54b821f037e2a5c11381bf152e064c1188b8883272d6c0df8a97045a064c47c880b0559064e0df8a9707162dfc60d84af170a2e1c0c98f131d961ef44594193800200cc0fb819317160ed41de8b8103322c7c00a80610eee45cc85841bf837e2e1429f8b870382121c2d984bb093e0e345bf41f781862a5c0fb839104522e220fbc0c3152e0e441c6881f17122dfc5c281f7090e0ada11ac26f110d07de137822f093e08a425d85b3056d07061f5843e832700040e08a9703262e240fb853901860f441e590751d0e13dc69a8657071609c45c28b7f05f6398c3a841f7838208b454b41b98a7206e20e0c193037f0e445c441938462064a0dcc0bf1829064e54b838d0a6a2dfc5c2849f1fb216cc21f83eb170d0636000866682db161c7758c990f32084c2ba856d21dd05ae024813e81fb073c3498dfc81cb00048208f30818f01240258c6480e737a477f40598e7e3c7c3b540278092012c009400b83ea1abc35587310cfa1a9c35b8cf709da38f2000c0e50002002c0138937044e26ec02c8997045a28340398a7b10b6274428d8e3505524604124407381ca002c013818d126d016601380e5001624dc0c6802701ca00040058937044e) (ReplayFast.packedGroup 6 0x5bc0ba8994833f0e2c53e418f800226741f68a74821715dc2874001875a000422a887e8003069c000801b031e01ac08584171bb2395c0cf410b8036079c035908d033e1d540d180d50216104415180f5081a199c1be815e8347331c69d837d0c5a03d48b6419f81c601ac2b1861b0346067c30b84531bb2402c4778da30d9a17d20d3c00103ce01ac71588e7082e34ec313846c8003063c071806b08aa114c0d981a7078a1fdc4708d89074a0a6415182a91a6a33c46bb8001083222e20d3c0e30366063c175806b0c4211540cf81a70fee0f0c3ff8d89074a0aa41558f41000235dc5448a1703b626a20d3c0e3033e069c0d4815708a61eac071806b034e185c14c82a3055233c469a879b00020cbe16a807283671154228819f034e06a447187fb078a055c3d6418f81c611440cf81a703520eb40d983b507860f14197818f0f5a055c3fd418f875a01ac0c783a58552376a0c7c3ad03660ed41e1832f078a063c0358f571bf20a8c1548d35201235dc509838d12450cbe03585630c42187c30b84531c5231f44758f2511d906ce1d683a5031e038c03582a3055210a46668ddb20120cbc1db83a918fa06cc6dd43a99eea3d5c416862b1d820ea21dbc3ad00d60aa42148ddb076d0cbe03585630c3611540d1819f0c2e114c41d88fd065e231a214c45508a2223220cc2d513fd0ede0c7806b055240241d283ad199a0edc1518d3501c6158c30d84550346067c30b8429083220a446b88c10be910a603585630c3611540d1819f0c2e1efc402854b0be9106603583ad05520e94666845511ca01ac2b1861b08aa068c6f78830876f11542298e2911c10eb62278884874b01ac26783ad09120e942a98d511c5610ac22d8d691ebd0e9603584cf074a0eb624485fd0a6e13c21d2c06b074a0edc2148419099e12241d685f708b50e962678489074a13e2214c06b078621f2197c32f0be91066229844f11d1063e14c806a82b7056c0f0818e8817102c38b8ec087af153406683d685d7258403584190dae25a4175894507160e444aa835f1219106620c85e712da0bac4a2806b05560aa414c894903e61a9c355872d0e623fbc81189590e5e253220cc2eb128a01ac24484190bee17f44b283e312ba37641fd83810601106603583bf8a721a4a1d6c90700d50e5e244886886f300bc01687b683231bb4124406b80d606447ff424988aa114c1bc4191875a0e5c035824903220f9452983bf126a08c4113822d14e226e4505859715a50eb61cb806b049217bc0c88a2107ca294c1d683bf12690eb606183ac877f0e341c88a3314e20ece29f84e6875b2f3c09b87cb0e6602ba1cbc3eb00d50e561fc83b5070a23ec1d6846b08b90926035824907d629d2124c39500d60f941f5819114a614e419d907514e238cc12443959ffe01aa1c0c5291ebd0d7e0198a10867712142998e591d0e3d7c39f42f38a723952175c3ed12c909261c58a32832f105432e906e83230fac1f8899480d70644541806b037225c2035c1911506065c1248a4d00d628fc1c6894080d7286c1da800d00ce01ac76c8d4d0fbe1a82124c19712823fb437c86b107222a0411481f51385065e0cb824912e1065e0c88a83032e00cc05c82eb20a509261248a4d044e270c22a845100ae19ac1cb42eb81721ddc161c01b010909260cb81911506286c1da806700d63b643ef8a6c832f3fa41c58a3e832306444e182291502065c1c8894084770e646688d02832f064411389c2832306440cb838d147d065e11d897108aa09240cb8a4c849306441c88a81093e29b41da838314f20fe41f18a5c847706440fa86a70e5a3fbc52680bf071a28fc45e83b509ae0e440fb83cb14da2a041ff835e8323250406189411fd225040c8897103f21a9c3968fed149a0e2c51f8a6d1cde0826033872883b711540cbc66b073106460c890211499064622a8451098619ac1ca4159857208220a1c6fb0e2a0ecc30c84288003113c22984550c42233c46588c902861fbc20b81e707864234468800111a9050e22a88c9089e233c310819f034e06a40a188d100022354049882701ce055c1e287a282af01141628db1023d050e22a88c9089e0f0c467400188aa232422788cf08a6232c22888cd034606a40ab87a30286145c00087ef058a3eec34188d30d2e197420a85851c42065c4138d770a49055e22a88c9089e0f1446741438a36113c46784531196067c0d381a90f4600043f78839008a0b1432e84150d0a3884348882701ce047a000c4551192114446684531196113c467801b082e079c085800105ee10f46dd804b0092004c6f2815f049a46a2089c4d9098d026627b90750ae60d2c3f6401b8286055c1e1804d03b6026420b846900360564079841b0226063c0c886bd20910646079811303b6063c0db8f09101608ea089c1db01e6044c084847119fe1ad2089c1570786013404c841b082e0564234801b04e2027c3078a5b1a36044c28a85b082af01341e5826905ee03cc0ab8f0903b6063c0c8880b1ab9055e124818302ae03cc67f82f71ab509260c88099003603cc0ed804d079611a4049854f027a424c0e180a9020e3e9c124419181e602640ed81b7031e06f41c08460825b12cc33683bf079614340c8401b813211a4079841703b601340ad8a4f05d6006c096813d08e20b0c4ea8634858710d41dc8f648037))) (q (ReplayFast.packedGroup 6 0x35dc6c0406981b614e427b8e0300d20d0c29c827109a2090c32c81130679036e29c80db0741057632b8da881b73af42dc82590fba0d0c268853905e611dc1e8846908d6036c7308f2d07fe1c3c0e190970601036e12a853906860bcc1e8846b04ca0f2c23d87dd0c1e276452d8e2702ca036a089c5d90a721f741a184d1061e0c5c089827104b20c046e5860905d61224207879f1206116c14c86df225616e40d3861c82270c3c29c834316d5040e26181f51b1a3cbc35340f18d5e1aac33e87311c7a112c81140c5822640ba044c0c5078a0222062c26b09fa12bc026826f0ffa221440988868113099c1378f8f04d618a4257804d1db20224049857f152610543e8887f110e211c440809102023912044c26f0936146426a826b09fa12bc02680890fa22034443887103a23b443f987c305aa336413e885681133b64062826f1f1e40ec24d826f0a32135431780c5016a3e3c1358a8b02ba3b64110822f01121c6c265804d0b6610542328fc907b615fc3a880e305223f3c08187d110ae3854197405f9b0e06fa02ec53904de0174078853f1632017c134865b17fa14c40cd90610a361dc20cdcfe30a5e231411940f184d209bc17c8eb90a3e02a413785390a7e0be43118eb50b06066c2e2874f01e10176137805d010210dc177818502fe104c0548d8f1fbe1004124441384de04e433b844905d2045a177c05d016210da02ec53f04de10dc02e865b17fa104c6bf82f901523d642e08d8f095609b48328575080232fc177818f1e36064c1f68bd6886f14fc32d8bfd086d111626988bc886f104c17c8eb4882718b42c281ba849b00b41e0404f8012003439e804e825f04bc12641bf8602177c3094081810206fc4e542ef88260ef4177443587720282214cbc7071a2ac220cc55d0b1e108203fc06100fd10467698d450c1d0eee1dd8f94881b1bf41e543df8c6614c43e08d96866b15dc19a43d787da064a1dbc53106010cd61db8c1322c60cd433b8d74866b304c14c8c5b1ba20cd476a43b785320652175c539182606e43018195009a024c15181df05d50eb612c8f6e800300042be43a980023b9215dc00105750e960008cd4872b00043524381800219c21bec5ff0bf20c02176c89910ed042e2b7810a85d715cc70f41218ca60482017c02f1bf109261de81c28447024c21241db87d62e320d1c8a503822e820cdc26f00c23ae467f8edd0151063e0c4834c80d7121c22c848280b71e5402287da8003066c530819b0002016c0dc8a6880b7063c0cd805b093e01ac0d18229062a26d44f184c51b1a0fb42f98991055228720d1c18f00b6127c264806a8337016c0c7806b0323121c24f85b31479063e0c8818f135a066c0d18988831f0644519819100b628c40c78a3b00d616cc1f18a2f0aa6076c8038a2b0bce27320d1c3ed1465016e0c8805b034628da02dc05b034629c41f18a5480b7092402d804104460bac17689b485d7092402d804104460bac1768a0485d7016c03582eb12b60e4453242eb80b6035406f81f30d5a0e443678a65133227e483282eb02363d444e942eda0ca08ca175c06b0aa60fe44ad839507b2003c06e8cbd22760e22124c06b054609240d1c39100b70644035805b1262249c49a83e307da24b439c891080b7088c0d189b50cd600040c88a310456016c522422380d60aac1118391049326641f68a70844701ac11382ab12220fb449a405d80ba02e410d8015044508ae0318e6e8447332403f801b0fd63b6210dc0330eed0866243849f097506fe1bc8df883370aac0354191833606441c58a6480b7016c80e89e2836714d40cfc48707023a1c216832b1fb1066e1188191071a24c20c8c06b0336067c36b85e7071a068c0df89291fde06cc37a8191123106ce03585b3090e088c25089290976146c271419f800206cc0dc819e8367086c0cd838b14923fbc37c86f50d621bb412489d3043207d44de419b833606cc0df84df03b6086e1c5838d1271076e000806b0b661b5c0ed826f009a169c3518a91199a346a0edc06b0dae154c2d980010cee02141ef809305da10920dfc38b071a24e40c7893c8367408400041a78a9e1ec20cdc19b00020e2c1c68a55125a063c1118015017229644e482490dde1bdc7f78ff51481068e00080b900bf33fc02ec05d00be1d1a0cdc3e314c20f8c1f381a307ae1c2438386b10dda066a0d1c99500d60a644fa419b871609240cd8231000226644e980b90061066e124838d1232066c1c589388337086c0f98914831f06cc035400180020fb453083e714a6066c519818f071629c20c7c00107da29841f38a53033628cc0c786f10d6207e44dc838d045624d20c7c38d049224d411189ce800300044ca899107c626340cd8989071626640c787190dd60e341248911044625e20cdc3950335063e0358001132a0bac4c8819b08a2113c25785b30dae179c1e4844d031e068c4c282a7068225d46a2800b12f9066e0cd81a6836716cc29983c90b69066e1d6846b000201ac0df899507c626340cd8999072224441c581a91311066e1d6806b03363e3420b81b2837f0eb4035845107da0f9c52981bf14e21b5c0cd80931f1a105c3e28834837f0eb4235806b072224d41c58a3303530fe476583bd037d066e2a98469090e1b5c2d98cbd0bae066c24c83fb0a59069e0008a6107da26420d1c00105d6) (q (ReplayFast.packedGroup 6 0xbae6f182eb03350ec654883ce817b1c9c05e8489033502f6393843909ee10dc14684f31ebe10b427a8e87099a195c7c982a303660134180809305ca29441d8840307f63ff405e822d15321d845888bea8873066c3934437853a066c1788e550e3d10b6216854886970be42b98435069645fa21ac5d50ba621920a0c1e7082e0502035c06b0b5a1322032c06500da0f02217c42f15922b3a217c38d07223072215c2eb0109109e87e910d22550cd604581c91b260cc437283350d1237c2209c3471a6a2a42207cce9056d101e1359148880b40cc1b443ff87f23fc471843fd89b220821eacea707c10e2e659838b018639fc21f83ed19710e2e0198c91071608c465d43cf8546187205eceaf01790e161c1838508fe3fc21e3c2db11ed0e5645487d1114e2d14455433d845e1df216cc2d90ea505ae0fd85b882630dc41384127872a1cda041cefb0106105c0268d3504da07ac33283cb044e35746d58127054e1d42093c3a1025a18bc21c4083854a34d203dc16b0fa101860268131024e1e9a004c21d003202fc03d818500c23bec23689ed0c5209c4004808280c30bc417c80bf01e601c4169806104d202ae22f87910d9644a404580ab0d0e1c84371892f1cf221da030c0bf031605fc0c28271136600647fa80610492095c8c7845d209d01ee17c807b01e6108203dc2a3030a03cc19e807b0f9611c41fe822f08750cf60bf801909f614248a7425f8aaa1d5a10dc84310a20cb4422416b910e1e2c42388af111102ce0598434820f041c0b540d984aa097a008c0d9067900260048010817302e410d427b838e09ea0d6c1b7035903e67ab80f8876b149c1e343b1890217c207dc4d301f50e86217816c873706f42a241ad835a1b1a1c3c1df1f42131a1bcc27d05950dd63998f5686870d0c5d383e317390d0e1f68b5e867b101c87d8fc0834b39846c780a881fb011481681a501f90afe406844b11e5090615f82de82b7056c88b41e5884a07943f3417d82fa090203fc889110221c45a287d0802300440309086802b005403f8ef306f20922197c08b1d9e374c257832f0e390cd604581d50c9e3ebc43686dd095e0cbe693904504650c6632e90c6861f1e543ed88a1060b19fc45141258cba12dc195907a805f049401742f3860234fc18a85c285df161c6d342df910e09bc3c541a989b206a216ac64b0c8e21e2126c8950fb21e4c0b2888e8493357c030817f030a429c009906304ae0c1211cc633080a0f02115c04d1a6a0dd41e84163809216aa081c033049903c624f8f2c81d717dc12440c1832a2a1440640a58a022112051c0a315ba087c0518add014a2ed4061816318ae08c406081f30a36150435587311a0631247cf83b5006608ac6298387166a3314078842b1dae3002060c0a5176a028c56e80c30462058c62b81f30d4e1cb40608b351f3e0f2c1d783b5047103060528bb50182028c56e80c3046207cc35587310d4e1cb45f18c550926058c62b80151fea31242618cdd020611d42f38c591f3e150c2bc821b01d60b7c6008f27079d08e61cc8c4882c70294034853907960f448cb814d9df609c2052c0a3044e2b72051c0c1072231540518229071a30fc24f8a3d176a07d4353872d18a60fac42c83ed18b2154c09d83150b5a168c6ac8c01088a109c72f8c4881470e4462a853f05aa2ed459a822117c6008c05280691802015411c824b018221a4624806918022ed40f98cf70d4e028c3968e4715963bec7a640a5966a0e4462a822117c6058c05280a305aa2ed462b81f90d561cc4353872d004614fc1c68c3f1d3e3124261805713c206641cc8d0319ba0e6c334814d09fe333c1ea81430e6d058e16a8bb5166a07e4357867d072231544568993023231241c68d6501ce30fc0b4816302750b561c8822918a906060c0818703850b4623e86ba859f1f5c3b687c91d9e1f52123cf37109d037606e8f52842709c4110870a83bf178426341bf811602b43b283b083530c64123413b859e06a45b7813b093e2ddc0e081a716e904ee5bc82d103522dbc09d81bf16e904ee1098b7b16ee04ec58e8b5903322dc20dfc735037d06a61c6838b03be2a5209dc82f16ea04ec0d3849f16de08c41c68a9482772ddc1f18b73105e02fc5ba82d505de2dbc10d813b03510bbe1c58b7885ab2de4168c39115290b3e1148b790722089c54a4213843e084c061853907a20f2c27b919704e234d45bb8603038109262fe83008427089c03441df84622de20dfcc1b00660ed46038b77070a1ef41f18b72834f14fc58d415581ce2032088c7131019035e44787d305b621ca04cc1d5039e1f3a03ec0990a7e0b4c03e857301ad02661a5807d0ae60b4c04c80d781ae171204cc07d0ae6194c1698111096a12dc11486070b8641d487085871a920262088c5730ca6035c25b85a90c0e139427a40d78ae6194c049841e80fb0d2c16981df034e044403e80d704e219540aa83010ba614e40888fe1066a15dc16682130eb50556295883e81af044478182691682035a088cdd105d63cea06bcf2b20f206bc0de8cc30eea316a03ec1a705a601f4175834b03ba055479d8f0322ba065407b912680fb069c169834b03ba05547f08dd10ade3dfc08882d1059e0a640ca90c100fa035a088c11122c9069e16981df06d1066e116818c82cb04040e780450b35044e169880081b7) (ReplayFast.packedGroup 6 0xf0c0ce80810cc209bc134853f04da01040ad87d10a62087c7f18e71072a189404581cf058a1a143488d951101067604083c30a72198429f826d0a3601043e8815b0c0a05f642b887111162f3416f415ba17e0772040c53f04da056c04090bf06d10206137866102b614c404083c304d21f2c05081e91e6211ac136830106d216042c2819d0bb9020613781e90a6239fc040801702b63cc4235826d0cc205f41b483751c3905f61ad8291050e06cc233415b84de14fc29c848f04d21f2c0f48f3108d60f0c136815b002e39fc017808100620d641778a2702fa2afc1c98d2b048e035c8d28059039905f618b84bc82b709bc13487cb02fa09bc10887770f9607a410f83c30cc614fc29c848f04da1984251821902b60e9a10cce710a721984247910d2061084613787cb03d2001c10882ef226d07a629f8269043e010413683c30146146c43f887105be211c38186810df63fac440918b1ce240920b1c04b03ce058a0eec51b10fe21c416f870d111107360df8eb30e75018600480611ef10456738811501e60d3a026c04d0585071666584d11a11068657c8195872232220c6c2691e9505561348e5a820302f411940fb817a01a207bc62707f618d2061ce7117de3f3a05fc0fb064d02460aa87d0811302fc026808904d61f94137826701ee137c4438091038a459c76f82468123030c05e80910ae61dfc0808f3a81ef030c07b80910ae60be46b1877e81ef02fc026808904d61f94137888720560712061c26b017e20340618c61111502fe0c681dd017e04040ca80f704d60684006912682030ca408041b3867e351a0d0c04d0112178c62e827f1c3d0636135808922e9030e04488848123030c04841018112101a061c5730b7a073421a84c68123194c2b98089018601340c6841e811302241358870811301343e881d1078a099c0448091034218ac11a864f108e21fc44081010dfe0e442184091809a1f44135826f036602441e388d0812309ac02681b306d21f440d08267078a09bc5be88a71192234c048821917c23cd20d9c26b009a1f441378889110e21c408ec59f207d0226135804d04de12bc04487d11112221c44f8870816b193c16a887a811319740d0826b078a01343e880890436019473b8197088e31740d940898112064419d804d0fa212d425b865d095e068413381e904d6030c13780b50742291c3d4811d03be221c438884710da429478d421ba06a161c0328e248343030c0c6821b04ce16dc2b182d304de221c44481a1108d086e061818d017e0a8c14e861c84330b6c2ab88d083b3062c0048d3483af01140eb40b781e601f200ac0b70029074e0c580b0838b1b2c15a88770c92167c36541bd89622222075c0eb201906ce1e78f9e834f02fc17540a5856e0acc19c8e4c80d737645f782ae80cb029429f819100ca08c410c8b8f07da320a032c191045e028c052848705a201940358221053234241b440cf867e3eda01fc1b5036e00fa04bc3690145019606780a50a7e08640c88487034e06f404b81b3075a01920dec2a9019e029429f8219090e06440d380cf04520294243822f118606cc0de826504d601ac29f81310d52025a0d9c0cf04ca029424383390af212042a885551cd90196132826b0a7e08bc69a83cd019e029410c806506c5033e0c884af045e01ac052853f04d609940de8563068e34d40518d4f038a221c43082e3019d025e0d98229045e064404b41bd837a0d1c0e94097812e028a0e9c22f04d6029429f82211ce209940358563095e34d40e941bd890e0294110822f07b9053632685010a46362c40940978a7e0294035822f090e07640a682671da609941b482211e2a350c7048769037a025c21382cb05260a641d38ccd118505360ec853f032205340ec853f014a0f143f841d98a7e221c052806b0ac612bc10d81d304d6091c8b3850103b2204a0e9c887059e033c0e9889b1126191c388421b8a7e221c052806b0ac612bc1338ed304ca117c8b391a51026166482641d38a02203a067c783109a166442740a58a7e221c05283d1032202940678efb0629033e067822f032212d42d685a322fa0bca052c0a5110a16b40c88f92814b0c8c0e984b50666099c13584af014a204c27e85010656178410d40a59026360405243338b46121c0448332864701ac3e8431584e23b4c1e5421395562c3c6738a8c80d708bc0c8869f00d614fc0c8804d02ba0f42035c231032208bc3ac868d009a14fc110885f062a084c0354315845e100a109c62f096a0a6415483231c8e0eb4385907080d7064411782310a7e217c25a8759009a01ac18a8213032208bc0a28403855208aa1e4c6611b51069e728840a833f417409d41678ab203b40b34191845e16cc1e4826f034e09ac0cf84870462013416881910dae2a4420c8093199a0da42208c40834f16cc0d343c98b660f240d3c1a7093612741be913a8793069c2d9913b079214fc1e543c9845e069c2d983c909420644215840307a110ae0d384a11389100e69a8dcf1f6e391a1eecef90b1500ae051853f16622b5c2d98563034e12442508ab5005608a455288871112068427040d587ba299c06a81a2879f08c445f41d783ae2f2446e8b6685830b046a143b18c2218642914385808a392205ec53901790bae21584f683370fe41c240bd8e4e0bac481819b053a013405e83b109ed)))) (q (q (ReplayFast.packedGroup 6 0x106c07680171b76006c1ed80b31aa22fbc6ce847f08f628f409a8dd520120d940d287731aee06f400a41359aa211fc23d8a3d1d4e0a9488a80d595fa0fac0d0404f8022106c07680171b76013c1ed80b31aa22fbc6ce847f08f6176c51e8c4308d20eec35c404f80220c5c00d880d002e291c0c882a9186a29ac0ba8b388023005c6dd81e7028e1a3463e83c902ba013c57b8589002244ec533404f8bd6140c06a401783ce04dc09a80170102013c1ce843d1bca01f2068c1c90d15013e09b8da901a206dc09a862905da09ec1e0804f004d09ee00b803302be031c33286570c7a052c071801b057e20344388d7704f637841b542ed810201f2174c4171b5105c654c8761101a05c40d041238ae60ba43fc832b0836048c3e842e98ae60ba42de833b02410ba617c853f04620c9c1a582e9068215cc3298e770b8641bc6888fe30b020ccc03e82290a7e3a0c00782ec866708c4152833305da01f2199c007001a3d5c0f3883c85db20cc20881b285d314fc03941cd8ae60482091c33306960734193832910e2048c34386e31b0a221a091c33300fa0c9c1948871008a048c3818857108e161c174851705d90cce29f85390ae61dea195c1830ae60be4090432785f215cc32984350c110bce13782f28647334c20942ed86fa0bb218ec227224104960328124817f134c05f40eb8a7203aa05ac51b016903de29c831c816718cc07b402b845e00aa033c06701650c5e07987a4835f06bc1cd43158a723a1a187c767032d055e0e7815680bf018c02f42ed8b7604820e2c0bd03890b8e0228642833b0e2c1fa416d82da0b8c31a41878a820eda099c13306e2061c0ce41db83b60cda092c53904423bec0d98321017a39dc688812509a21c2c0d8903a85b73b4c16f424186ea09fa0d3cf5704fd060e29c8072827b14e40d340cf8aa243ba061ce71210a030c2104071920601c40498072817304f4176836f12060024039807d0a2e090404f8f5b0312033c204830108d202e2067c903027a0bb403e821d019d04f61178207045a240c0c1800904d20c3c09e83c305b61f7c14e8b9a827b0c3c02e8071045e08b41b78903053a3b6409e8315034104f60c183bd031204f42114315817a0b4c5618afd0bda1742187c903001202e614e81a28113022405c410d8112043207cc08901f10bce044876e8263022409842ed811241aa03dc08900f50936044824c85d7022418742e381123d2a16fc0891c8d013e044804e85b7022478042d58112103202dc08900b50b3e04483de805f022401742cb81121d72161c0890f8104b6044812c856b02243b440e58112039202cc08900b10a7e0448b0484ff02246fc4271811227f2104c089041109be04488b084d702244f7426781122762124c0890bf509060449054846b02247ee421981121de2108c0892349081e0448eb883db02243c241e98112338a0eec0890f2107360448f1e8373022464241b3811209c20cec08903d90666044876c832f02243c4418d81121e1a0bec0890f0505de044878c82d302243cd415b81121eba0a1c0890f6504be044878e818302243c540af81121ed2042c0af032d01f604483ca80af01f40978aed07d60f8c57980c100ae2ba203ec08500fa04bc00a81bd110d021628d814303722bc4553808523422aea042c0891d720434042414381120a7c042c19307da2bb203ec07d028616dc0424143825e3e5a03ec08500fa2a9c56a8297158e085c55b8fcf128501f6097807d03de017404483d10c564452097c065010b021457940ab88e61594274408587d62bb203ecaef15cd01c6137826900ba09b4042809300fa09bc03882d305ee02aa03ec26f220e14fc0428b1904da09a403880a1046601f40ff878b108e185443840b988be1b2c3c891530a3a0bb43cb8df6816f0424050879c815f0194315407d85a601f405b8d5a80e702241e8406d80ca08ca034c3311121018607f80728063453c7bc401580d201840388031187202f4112801480c32cf4030806980d2064a030c03100c230e2034c3ed18f100c663c83d70062050a02bcf970e722faa018c03118ea2f3c638403181e600c40c2817f01720d447408fb880630b4c1138bbf167a05a400a806903f2301475486ae802b2cf40718bbf18fe022402b812f180a01b40a180af1f7200c400a40af806602bc638414397d63e5c63c8c710e724312097c0e30015005600a8b3d177e31fc5f281f90d4e1acc071805709b6092c1038cdb18d1015e0fc86ab0e621abc33e86a70e5a31ac0cc80570986264c72e83991a0613a47f281c902a213fc0bb8699199d005600a80891abe04340c2817f08ba2faa086c019049103e60178017025d0286040851b008209a41368240810307a40408417026e198423583c304de02843a885310c6a06340b640a1878607a40408417003609b405082691d4e203413d880d04de146c020804b0092009c10490bd10fe0b7c4408ea51106110404683770d020f4c0a8814281430f0c0f4846b010204dc20b80a118fa09b413782691e96039410f810d204902861378aa1033e3a9c0c6835c810307a423583c30cc209bc3e582690142056c29880810742067a040c26f078607a4040826d04d2087c3e8846b0a36005c017829901f20b2c049817c82b707a41e1826d0a361f440ad841510fe0b7c0b2888082b710142104081844e) (q (ReplayFast.packedGroup 6 0x15cc2fc865700fa145c22c83010b260ba41b441f7841a07da0fcc6572146085c24741f7868e03ea0eac34702b501ee3e880c100f622241328b208397083c07d40dd90e203740c4859f11110726302855b0ea1037673c864901b907166bb8c76837f396c0aa41b39a1607e20d7c2610fc209120aec15d03050696003800d009220f20cdc24b01f506360e88748807b00f41794131807a04c203dc03d00f5062601e8886830f00f4175417d807a0b520bcc03d061d05de01e82c282eb00f415a4167807a0bea0b2c03d0afd056e01e829e82ab00f41384153807a24ca0a3c03d04dd04fe01e826a827b00f41334135807a0922094c03d0bd5048e01e87a0822b00f43dc4113807a169a07dc03d036503ae01e88b481bb00f447b4073807a01ca03ec03d00f9036e0f08df4816f439c1a640a9801e18d2050c49f01b90256057818d065a065a02ec313038500f604a803d045a00d201ec09504d209b401e853f014201740be8177016e02a40ff87630d821c8c36d8da51fd60e3c097802b0ca2056c6dd862b042102de17b82d3012a01740bb826902fa028401e819903a20be40a18e790dc21b9434886db1b4a0e3c0bc82e502d10176050809504d209b405b8849011a017416982f70f922264022884f205a048c428405d812a14fc0548fdf1886025413480b710920234050853f01b601743e48165058a212c343862b0e421944426405d81b6017404a80a91fbe09a405b88490a7e0a84184884110961c044268011003605c206dc09504d202dc42480a104da00f442782470c960b5c4208047109a0e4477140b7816e036a023c1e7008d036e04a887e816f02840ea826d007a036c1c780451b4a1c1436186e70ec607fc05482d31f4a39e405b8645229a0c0c3ed40db8a0a025411a80a104da36b40ff80a905a640b4374888b016f048c44440a184da21c204ac3c3110a09b443880fb1116044c05b826d04d20f0c07580a110e22c6429880a9012a363c0aa85910b92036a05bc26d04d20f0c07580a110e22c6417b80b70152396c04a40eb81d621c207dc3c304d209b443880eb05ee02841368871078609a458c80a9012a055405b880d1ac22212050c22d014103a64818207017206242008832807b00f408080fb04da21c413480e881f714fc1e18135101a09b443881cb04d200f4112812901f6146c060884710fe0454557909d037d04d6134826d007a0b4c17b88710fa204d404980c111163d9c423413585ee03aa094c22d007903ee01e822d0a7e14e41368871007a2c5c1698ac3195e200407d815b022b0114080c2f70fa103ee29f8539078632d41f1819b194500f605080a9163209a4423803d03fe14fc29c851b1fbe21fc56185a1213a1cea01ec3c304da21c4134803d01d71f44074c847110a1f1c060403d84da21c41348b19007a0256285853f078614e428d8ac30b4202540798dab0782468426d8abc812b20340fc86ab110a1cc46b084ea807b14fc58c80a902aa1cd401e84ab071204542c89001030e14e404a88191a4502561e183af0a72146c04a8cb5192e08ec5a940dd9fbe15ec13140bf82de14f433e86d101d102ce17b819301660ab403283e718e631bc06f895b18cd02ce0328015044e02061c88056809f29dc07d403580fa020476c402b81d600ac571813d009e2b7c01a802b15c612240c183ed07c604ec0518adb055201ac20a8e50809f2a1c0158ae30306024c3018adf1486015a01ac2ab017d00ae05f802b01ba0aac572402b80562b7c552804f07d601b4572402b81d600ac0598adf07da0f8c09d80a315b602c42a981af030a11c401a40eb95ca03761f58ade816708cc05987bb017f02fc09d40b384662ad45708493016602fc09d82ab052a2b945628547054a015c2f78cf909861cbc56c40b3816602fe1f68ade816704ec0598ae505562a94027806c81672ae41f8813b017e2a940278a87157202cc11983f1157204ec05fc295054a2b141008056816712bc1148aa507e2002a027ca8703f21a9c396822118861cd47ef89f315b1011e0848021027d00d606e8035229d008617b8010802f184c87683aa80230044075833b002203ac0c8841b05a202cc027812901da03d400b80e303ce0084110853f1ace0de46cb807d052218cc6f28dd503860b7c88e8e0880430b446dd81e7003604643d48229106e14fc2f5912b02020d8469a8373068e422c170832900fa37940e1814b017e203409a815f086600842e580470392222c31f9170826b0afc0a94101844208a416f90f70386040415787ed035a058418d8dcc8203345c18d8d791be600fa075c0b3002e05d4080847d08ee02cc0088317025203d400b8dbb003637540b38d8f22de06dc6c780a901d618340a381f700fa0dfc85e40eb894e11dc23f847d1afa3a5407584570e861fb2080c011062e005c00d81a502ce04d400b8dbb1b1e04042ce81b7855601b2080c48b02010696059801702e904d60598017026a05d6154843a826b02cc0088317083603b407a80171b7604d40ba8d8f07063bb432b8d150532042c0e283b482eb14e4234807d1bca05d41df843a82eb34542b7810b1ff60f0209ac011062e005c00d813502cf2fac3b08a43034104d66ea80b3002204a407680f5002e36ec0f3801b0cce0e240db800d026a059c6e78147857e456c5eb413583ee4282059c04f0022) (ReplayFast.packedGroup 6 0xcf421080338582161c0629078805f008401380c104ca033c10e828d05160bdc17282f903ea1a9c35980bd05a6092c0448017030e0af406b8033005e10844bf83f916c9035e7cb86a10bde43e2067c0cf053207bc01080c10b72009c119820b0a0e10ea067c02703de0084060823304ba0994067814502a60452067c02703de0adc2aa8021018216e4119820b0a0e08341078147019e2bdc625883306d216144c7810f1b8e41c2067c02703de0adc283819f06d215d427680cf04be11ac03940d18662061a060c02701f63d0403940a5824a03ea01ac189004207bc10c832f21e1009e1488293004d00ce7b6831e805f3db446d40278512009c01781ef0722078c5cc917b067a02942218110805f00845c94027804e00bc21f80210ea20fac2af83ff172100be01380210ea20fc41f6855f07fe322a013c675072200840f788db01be0f541fc8b9a8043009c0108073043e08b4013807b005b09fc019802d005e003c0d381e11c1e04f401a4027845a009a04cc0d70312084412684ff011a0264345402780e604240138c7d003601041328847101a22240c485010182027e04580d0804f01cc08481e70036005c0f780fb0096087c03e809f232e103c05b82ad0aaa0394013410983de08c4039807b02072024758800f0c5603ec1ea811f0206003c3e88c5d033d040e32e800f0b0e040c36c8174804f0ab410f8049009603ec01381090242355c3178b4c821303ec08482cf0e1e421a09dc23f0591040e007821b0b0e040c0ba4139831207b479c8d8120da21ea09bc265108d02768a581391db2088404e40dd804e04dc11940bb83121f3c0cc8d9b0fa500ee114822104620cf4821803b106500de7a080dc80430084039400d831207748a985d101fa0b8c43b4007883610541af8d8f0cba0be400381b70275001e32e82f9006e0d7c6c7800f000e00347ab82ef0176376c76681b70fa231745234037855204ec7ab803b006e060209dce2f217e06ea09ccbd102721684119813b1b1d045608a8072827736ec0394137845204b403940818452019415780d31db204a4110833d013a0a1c8a58a670a42424407d4069804208a403481e70036005c0928081044a041c10b82c701f6145c5a6831c80d304b41148081024a006c00b8189101a205417b8dbb0a76155c1fb8068825b008408ac12d0282045400b913b026e0bdc3928bea826f050400d801722760bdc3928a99034205cc4064115845e08a408a412d85ee0ada092c2fd0455048609082b68247056c1b441219eaa0ab208fce9b0581045603282b68227005c17b801b03ce05ac05b411185b601f2085c32b03be0d3202ec05d0699040e15682b7035213b2073c2270092012c2a7813702be35b415640dd8cbe399c0f2406f80de452a059c0fb06720362049c1e120d102460c180171dd901fe481806783b201ca00ec2650245002600487bb03160aba007c0171dda19940f582ff1a6a021477d8265003a016400781fd054e170485f90670ea242ec2c0910102da0e7c336400f802e19940f582ff1a6a021477d8c7d04ca007402c82f500fe0acc0338ea7001e3ac4757883302e1019e19c82b30b4a15c417a859506c22d740cf80b301263ac410f880906a23f3c00980910bba06e44068151029e0ef403383a310cd024e1b0823305c2363c04940b396ba0bd42ca8361029606d40d58091037e0b84049c80d01ce2a62048c3290b2a01040f982e1101a1ab470a80e7038e1b3c08f82dd0d1e0ea434b8525015e022c428407f8526461a02cc1910452013e1f08750803b0bfc1328c7d010a34d4071801d04420a447e787d1108e030470a808b02ad007617f8d35054a31f417f8d3504821994132823305ea0aa47ab84a8802f005c00e860d0cae373c6668f41064e024c02c81e705d236a4010812d03220d0c02783d70165016600b8f41064e01fc03e8017003a18342bb86570c16348c2b78dd1199a3d041bd869d0322072c289404f900e045200ec091062a024c00b8f410cae01641748d770bb203ec02786090972007202cc0171e820c9c04980bd12060164815811080b3005c0498f41064e0084815805901b9024600b8093064e02440108f57064209fc040c0810029024600b8f410cae076c2fb839701f6013c0be8c8c802f0d1c00b80fb012211ac301865700fa0cec28b809f009e0e84131821f0875024600b815d0126180c09280910346069c3cc4091802e02f4092903708f221a432b846d03623bec301815b02ee16ec03e823914cd005e00b821d002e0bdc11782f9053a0a6c11281a30cae1084247875107f2128a00bc1130122005c6b38d970526358a00bc1210122079c32b8da9025601f401082e918fa042c08183b90412005c1f480268207040c0e485f903760d1c30780fa821701f40858df28243024403e81130242042c0108d5d0cae36a40f382e91b560d7467285f90b9a0644023807d18fa11641be83c10b260a9c52d851502a9048604880210cae0ba40e44091824202440898657068e07341b48e7103920a4c210878082430244089834705520a446b182cd02420da2048c6570126024409d82a9046e291a089c113068e08840e581f8822707dc0ea85730226080432b85f9094a085413a8511043e0954621873509b9080632b85f9094a07540fb821504ca080200ec57304ea15bc288801c8403))) (q (ReplayFast.packedGroup 6 0x2c0fa86a70d660004013802115ee2b3445f8013049608841c68f9b002a2f9a009c8470042002c57b803b0002009c0f7822100ca03ec157807f06e20dcc19c8013004e00040f782af0652008457b84af00f2022460440138b1a090c76c800f05a1002e013800103de004c0c882af0076002c132803704ae096402a80f10302018400b846b00b901860c081330216070c1688d1680ab004c0c88221071a01545f683eb17d101560fa80130322002c0c4824b004e000425786a702921acc0108023040613841aa846f092e12546c68641074a17a42e7834902b2311a01bc00b031200ec1328027000207bc0098191055e0ca411084af232e00dc8cd849f01e2028418d869b0af6060431984fd0c5e0b2c40687f30ac2204c1608877082e05e201bc24b004e00040f782af03a607d435386b30d6e0e340308f1117fe2f745fc80358046005615c82028017004c013800103de0644157803b01f60d1c42384af03ea1abc33e80e30312140400a802f001609440a68d270e6e1d1466788a3001e227200ac03b002612bc0c88847004e00040f782af01f606242808345101a0d1c19480e31116333c225817b0e81004e01d81f50d4e1adc000802103de08cc02a8015003202c403f831702fe03bc0c2815b027e03ec0a38013038604341258051022e3c3c55e401580aa07bc0008021046607d4353872d0d5600ec01a85b9006e41947ef83af0722005439a808b0cf60e64608408b804e2d2c5978205165500de013802117d610bc3b08e3b157900d6013800103de0abc0108233108e03ec05289051a6a00dc1918f75084a2fac01a81af2079015601d805503de008400085b904660aa40fa86ab0e62022c832839112bd022e57e8abd0de6065202ac03b01f607bc000802104660ce406c81d300a902260fa86af0cfa00bc1ab86ab0e621a9c35986b71a8238f4680897719ee173c0a78501199e19040538737074a349c369825306160aec24b8dfe80f307d435587310d4e0524000802701462d445968b29164e02ac26291a112ee093c01182b904ee19cc6678641024d01c60008027004207bc119890515ed01865a483eb1685015642381f50d561cc4357867d0002009c01081ef046607fc4828c43157a1d8402a802f1c7a34044bb8cf7070a3cd419a82e0808b062408c80451c8205e408e814280af16e4423403b8002008401d814500ae1f4408d80a280af00ec1c881ef0002008401382b300da08845d1405382b6317201dc00103de008401382b3032201b40f886a70d6e0e4401d83ed07ce014c12585b9032a419439a8c930d8a305a029c191004e24140ca403b800207bc0108027056606440368a9920ca0d0a014c329002e056c09c40018002008401482f705f202f411790f9158622ec89c8b070546298a014c00105ee0be405e8391045e008487c8ac31176328c1f18cb4800308bc01482a3004e014c00480190042000417b82f900763e745814053845e00a414d80210002015c0f986ab0e620a8c17b82f9017a00ec5a780d715ee19ec66e8ac119b62bfa01dc02108421ea41fc80d4800308bc10e81f50d561cc4356872b0d4e1acc01482a305360bdc17c82d300420e4400a80010722257c45d819507d62bf2014c03b00a600a42b1807105ca0bdc17c82f105a61f440b28871031a07440b482d9028500a601380b90051014e117805307da0e4465482f705f202240ca405383ea00ec05c822f05ca0bdc17c8193072201c45d386ab0e6217cc84c87d1060a02ba01dc2f905ee00840fa86af004e0184014822f011602341f680570cfa2a3c0b79029017e01e40298b0b045e0b9417b82f905e20b4c0108f29002e2c4c0e780ad0d0a1a1c34886e31c1600ec45b80ea811b008454e8a990842415c1fc8a9a8117018411781f50d5e19f417b82f9011602341c8801502de02fc0228078811b0fb4117839116a5022e010839115322e8c044c42107f20d0a030c061045e0a7433a40618722018414e802103820fc458a4061853a00841c881c1153d00065f98cb11a6206cc2f7846f08e612fc2608dff0ad2191c000403ba29a0db2017c08b011e01d2013c02f045e009c017806503de0adc060803b00c203cc044808d018200bc11080d300ca009c01081ef025a04a476c87ed0a2e2d3406e408d844209940328d11011a0712044c0c104ca009c017806503de0adc03080f30596203407a802121ae00ec1108559035a0b6c6bc84fd011200840f7812d1db102260c484af04e60c9c25b841b0506204c1f94061807603041328061012e01840178221018201940138d1101120236142813b205d0226017806100ca344401383270076030413281ef056e034c07187ed1c9a0c445e2863d0fea1f3404a81d7112d018601d80c104ca01841b48027005e0194044801701ee13bc0c34061807603040c48265004e00bc03281ef056e038c25780210b2a0c9c1c382c10a2e0a140f986ad0d9e01843e68095091a0114046802b0ebe055c07f82dc80c3062402b80bb00b60114320819702d207a4030403b805e0304132802700ca07bc15b80d3004209f401d90d71cfa3f3407a80f30c6641640e2855905a2447201dc02f067a09f414080c104ca009c062803b00420b440518211019e104457580991db2011400b87cc819f00840f788331a660c6a01dc27d0076086c2088ed8818b) (q (ReplayFast.packedGroup 6 0xec31780528013006c0f3801700c60022003ca0300ba03e40318029024100160018c7d00e50006002800305ee066c1148231044200dc03980170836105c0f3801b000e016407a85590002018c02a803e800f3ccc6b382910259001600182f703360014003822703fa00dc0398017003601a4037828f054a0d3409a8d5d2225001e00182f700e6005c00184170336009410f8007001300f403e4007800604ac024804b033600642a7880b1c96039a002c1530007000c03d80090146008400480050016066c0158017000e016a005c32b0019002600281fd045200840cd8073002e014432e80851006001c3fc8af70b8e0a9c02a8fd71f2e009c78d40078452021432e807103f607f410b8007055615b427685a5054e0a5c0048055008619e41ec4009802e00e41fe8b01101a112c6864007810a197485f80070cde10ea003cb9b0ea202a40dd40058042066c0398017010a001400a805b000e028c032801701ee0022003c05700aa004a002c073010a00840cd802d00ca001410d8e36800b005c07b80311006013c003805f00c200142f6838d001500c60188032805b01cc04280210336015c02a8034804308c4113806b004200b4815406b805a06f40c4402d843e01ac016807280d708c4113810300e50146114821720960c62012c2331b1e00d2000c0f501da0194118812d1db2379409487ed004a10742ac8161000100960328231025a02040358050803f079c6dd863080270084015838f0049002600980090bda007a001c0bd045e000a019c033108d01c608f884680df044c423400180020272033c0011781018e05b884680c30004214405f80021d2a02ec98b108d015618d884680a72d34423405180022f2a026c24b0649011604d884680870384423403da32e211a01dc307108d00de87b8846806b00042d040319e2a211a017c0010d9100a611e8846804f08fc423402580022eca010c0011771007e0008bb68033095c423401580022a92009c0011775002e0008bc2801300045de4003845a0bc4000800305f2002400582a300260b9417b822505a642cc50f801701b600540c4400b8002000c17c800900260bdc11182e5044a42cc0058bd8802b061c04a87cd01fa05e2009c2f905a60ca417b82e5031202d40bc83670dc2167c34887d910ba382c0a1400985ee0b941128009053a00048598073002e05e4068880c801300041128bd90002089417b82e50012183400590b28013089414d800100120e4447a400b830e00042f78ca0801300045b08bdb07de2f52002c001156617b4556400385e208b4000810105ca0be411280451555000604881ef0002008400f806d0016000c0158027000a002448282650416240c6ee8e368013008400f806515ee00160f780010042007c036800b004e0024482800504b603a4156400983de0004010801f00ca07cc35386b70016000c0138009055a006418b91911eee019c103803101f6018c12580148013007c03281ef00020084036800b000600ac48180091a1e081c0098345067e051c0ad803d01f6063c039807d08d20134307812321b615c402f401f8016000401381ef055e2cec159400b804a07bc0008027001601941598073002200840018b03003e01ea012c1ef0002009c0058065056601cc00887d104420084001802b0f52030c62e8023801e01ea00fcd11010a1974337400b8122002a00acabd0d8a2bd2005c00b03de00040108233004e2414132820b04aa00540008021000600ac8128c5d02a61f4200ac00b03de000401082330006009c482824b0425004e00081ef004208cc2dc80b28017002c0f78001004208cc001802b00e600443e8807b001e014a005c1ef000200841198027055a007c0b88073068a04fc04940098ac60d1c2b9802880070244005803b0002009c0f7800300260194157800903a6406c043807f05b6353400a40138006002c01d8021002643e40f78001004208cc013800589562414796825b0f6e02c2001c003000a01940058cb307d632aa00ac021190d0016005802121f1000e0018005044206440fa86a70292002c01d8027076600540118025194e0fac64f402587ca3f9c15c8bf680470d241f28c24802b000463183e5189d0016001803b00461ce400581ef03ea1abc00a867d000200841198027120a095439a84ad00ea010c1c88005185e03346514023800600040f780210466002c8328391219900561c88b568007002c0098191044200540f781f50d5e19f435381490d66009c00082af0652002c012803b01c600845688c45033a33cc2a38159057200d413c8353005e000c83b80cb019201dc053838107d61a5200ac38d168d004e00580211585002e005803b00260054257822100ca0004011824b03ea1a9c35980a3006e00d45fa83eb17e100de013834907d6309a011c027000207bc157884701f604c403f837306720d1401b8027000207bc157832903ea1abc33e86a702921acc0c4880d0a0201e4017808904a22fec35f8d2701462f7c36a8737004605641d8830c806f163489640158026002c0fa86a70d6e00ec0008027004207bc11980710e6a095400a82a91f2e0e446148c951db6306200ac01303de00040108233001601c4125826504aa0834105873503ea1a9c35b803b004e0abc2e28045002a40640288f0f181500565a7806f1e22048c0b38c028027) (ReplayFast.packedGroup 3 0x20bc400080731df6000409b807303d6003c00b8003010600140208011008e041c709801d020a0ac489d804d00d9001600080730006105c69a8345101a062409b800f000a2224003812f0ace3c82003c1890a02027a002c001031214040078017015e027c45140038002008c0394001800601cc002800105ee08a4118868d003e00ba002c00100060bdc0398005000e089c10b81450f3201a2003c00100060bdc03981e7034a001c6dd883300cd001e00182f7000201cc0f3843d034a006c00b819b008a087c0258163000e00241ce8e4b018e0b1c7dc400983ce10f402282e700120adc15681210aaa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23448 : (runProg 6 (evenMask 217) (s23448,get4 s23448 0) p23448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h38 h44 h84 h86 h88 h90 h100 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4277 u22 22) u38 38) u86 86) u102 102)
  have u81 := (R (R (R (R Z4278 u22 22) u38 38) u86 86) u102 102)
  have u33 := (R (R (R (R Z4279 u22 22) u38 38) u86 86) u102 102)
  have u97 := (R (R (R (R Z4280 u22 22) u38 38) u86 86) u102 102)
  have u36 := (R (R (R (R (R Z5373 u22 22) u38 38) u86 86) u100 100) u102 102)
  have u42 := (R (R (R (R (R Z5383 u22 22) u38 38) u86 86) u102 102) u106 106)
  have u50 := (R u42 (R u36 (R u34 Z1726 34) 36) 42)
  have u2 := (R u42 (R u36 (R u34 Z1727 34) 36) 42)
  have good : Claims4 f s23448 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5027 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z6458,Z935,Z935⟩,⟨Z2224,(R Z7429 u44 44),Z2224,Z2224⟩,Z3218⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5384 u22 22) u38 38) u86 86) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1265 90),Z6707,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2534 113),Z7731,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3392⟩,⟨⟨(R u15 Z519 15),Z5875,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1439,Z6860,Z1439,Z1439⟩,(R u63 Z2815 63),Z3684⟩,⟨⟨Z703,Z6122,Z703,Z703⟩,⟨Z1811,Z7120,Z1811,Z1811⟩,(R u127 Z3045 127),Z4767⟩⟩,⟨⟨⟨Z88,Z5123,Z88,Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z6519 u110 110),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),Z7604,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u63 Z3244 63)⟩,⟨⟨Z349,(R (R Z5416 u22 22) u86 86),Z349,Z349⟩,⟨(R u90 Z1329 90),Z6745,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2624 113),(R Z7839 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩,⟨⟨(R Z588 u44 44),Z5986,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,(R Z6896 u44 44),Z1495,Z1495⟩,(R (R Z2883 u24 24) u40 40),Z3761⟩,⟨⟨(R u15 Z731 15),Z6174,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R (R Z7163 u44 44) u110 110),Z1912,Z1912⟩,(R Z3097 u44 44),Z4848⟩⟩,⟨⟨⟨Z141,(R (R Z5314 u22 22) u86 86),Z141,Z141⟩,⟨(R (R Z1070 u81 81) u86 86),Z6607,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2355 42),(R Z7656 u110 110),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u104 Z397 104),Z5655,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1366,(R Z6788 u44 44),Z1366,Z1366⟩,(R u49 Z2705 49),Z3542⟩,⟨⟨Z613,Z6027,Z613,Z613⟩,⟨(R u90 Z1533 90),(R Z7004 u44 44),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u104 (R u88 Z2905 88) 104),Z3831⟩,⟨⟨(R u79 Z754 79),Z6230,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R Z7260 u44 44),Z2029,Z2029⟩,Z3119,Z4917⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5352 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z6675 u44 44) u110 110),Z1168,Z1168⟩,⟨(R (R Z2475 u40 40) u44 44),Z7685,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨Z455,(R (R Z5790 u38 38) u102 102),Z455,Z455⟩,⟨(R (R Z1420 u20 20) u26 26),Z6826,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,Z2755,Z3616⟩,⟨⟨(R u79 Z658 79),(R Z6083 u44 44),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z7050,Z1606,Z1606⟩,Z2961,Z3879⟩,⟨⟨(R u79 Z788 79),(R Z6330 u44 44),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2135 u97 97),Z7331,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3165 127),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5076 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z6478 u110 110),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2235,(R Z7456 u44 44),Z2235,Z2235⟩,(R Z3226 u110 110)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R (R Z5388 u22 22) u38 38) u86 86) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1315 90),Z6720,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u113 Z2572 113),(R Z7791 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3397⟩,⟨⟨(R u79 Z544 79),Z5943,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,Z6873,Z1465,Z1465⟩,(R u127 Z2837 127),Z3706⟩,⟨⟨Z711,Z6135,Z711,Z711⟩,⟨(R (R Z1815 u97 97) u100 100),Z7125,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u127 Z3056 127),(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5140,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z6570,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2318,(R Z7624 u44 44),Z2318,Z2318⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5475 u38 38) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1333 90),Z6755,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2635 113),(R (R Z7843 u44 44) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3489⟩,⟨⟨Z595,Z5999,Z595,Z595⟩,⟨Z1500,(R Z6941 u44 44),Z1500,Z1500⟩,(R u104 Z2888 104),Z3765⟩,⟨⟨(R u15 Z739 15),Z6191,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7168 u110 110),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z3105,Z4858⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5319 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1075 u81 81),Z6619,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2364,(R Z7662 u44 44),Z2364,Z2364⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z420 1),(R (R Z5717 u38 38) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1387,Z6809,Z1387,Z1387⟩,(R u49 Z2719 49),Z3572⟩,⟨⟨Z617,Z6035,Z617,Z617⟩,⟨Z1542,Z7008,Z1542,Z1542⟩,(R u49 Z2927 49),Z3854⟩,⟨⟨(R u15 Z760 15),Z6271,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z7264,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z3123,(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5359 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6683 u44 44),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2497 104),Z7702,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3317⟩,⟨⟨(R (R Z480 u2 2) u26 26),(R (R Z5803 u38 38) u102 102),(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,⟨(R u90 Z1424 90),Z6833,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R (R Z2778 u22 22) u38 38) u50 50),Z3620⟩,⟨⟨Z671,Z6091,Z671,Z671⟩,⟨Z1629,Z7081,Z1629,Z1629⟩,(R (R Z2987 u26 26) u50 50),Z3885⟩,⟨⟨(R u79 Z793 79),Z6342,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2146 42),(R Z7366 u110 110),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3182,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5084 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),Z6490,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2240,Z7465,Z2240,Z2240⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5396 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1320 90),Z6728,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2594,Z7796,Z2594,Z2594⟩,Z3434⟩,⟨⟨(R u79 Z555 79),Z5959,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R Z6877 u44 44),Z1479,Z1479⟩,(R u127 Z2847 127),Z3721⟩,⟨⟨(R Z720 u110 110),(R Z6151 u44 44),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z7141 u110 110),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,(R u127 Z3063 127),(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5157 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z6583 u44 44),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2341,Z7631,Z2341,Z2341⟩,(R u127 Z3256 127)⟩,⟨⟨(R u88 Z382 88),Z5597,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1337 90),Z6762,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u36 Z2664 36),(R Z7847 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3496⟩,⟨⟨Z603,(R Z6011 u44 44),Z603,Z603⟩,⟨Z1516,Z6970,Z1516,Z1516⟩,(R u104 (R u88 Z2895 88) 104),Z3813⟩,⟨⟨(R u79 Z744 79),Z6210,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),Z7226,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3110,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5326 u22 22) u86 86),Z194,Z194⟩,⟨(R Z1153 u24 24),(R Z6658 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7677,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5722 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z6816,Z1392,Z1392⟩,(R u113 Z2733 113),Z3587⟩,⟨⟨(R u15 Z622 15),Z6054,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7030 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2943 113),Z3862⟩,⟨⟨(R u15 Z764 15),Z6282,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7284 u44 44),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,(R u63 Z3140 63),(R (R (R (R Z4943 u22 22) u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u102 102),Z247,Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6691 u110 110),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u49 Z2515 49),Z7720,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨Z496,(R (R Z5807 u38 38) u102 102),Z496,Z496⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6837,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,(R Z2800 u102 102),Z3651⟩,⟨⟨Z689,Z6099,Z689,Z689⟩,⟨(R u88 Z1646 88),Z7110,(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z3002,Z4740⟩,⟨⟨(R (R (R (R (R Z885 u2 2) u17 17) u20 20) u22 22) u26 26),(R Z6430 u44 44),(R (R (R (R (R Z885 u2 2) u17 17) u20 20) u22 22) u26 26),(R (R (R (R (R Z885 u2 2) u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u42 (R u34 Z2156 34) 42),(R (R Z7388 u44 44) u110 110),(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,Z3196,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5091,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z6510,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2278,(R Z7480 u44 44),Z2278,Z2278⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5412 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),Z6739,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2610 49),(R (R Z7833 u44 44) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3455⟩,⟨⟨Z565,Z5967,Z565,Z565⟩,⟨Z1491,Z6882,Z1491,Z1491⟩,Z2855,Z3742⟩,⟨⟨(R u15 Z726 15),Z6159,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7158 u44 44),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z3092 u44 44),Z4827⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5164 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6594,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2345 u110 110),Z7640,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u104 Z392 104),(R (R Z5617 u38 38) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1343,Z6781,Z1343,Z1343⟩,⟨(R u84 Z2691 84),(R Z7851 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3521⟩,⟨⟨Z607,Z6019,Z607,Z607⟩,⟨(R u90 Z1527 90),Z6979,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u104 (R u88 Z2901 88) 104),Z3827⟩,⟨⟨(R u79 Z749 79),(R Z6219 u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),Z7235,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3114,Z4908⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5348 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z6667,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7681 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z447 65),Z5747,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z6821,Z1404,Z1404⟩,(R u113 Z2744 113),Z3602⟩,⟨⟨(R u79 Z647 79),Z6071,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7041,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2953 113),Z3868⟩,⟨⟨(R u15 Z768 15),Z6302,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7290,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3154 127),(R (R Z4950 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),(R (R Z5370 u22 22) u86 86),(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6699 u110 110),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u113 Z2526 113),(R Z7727 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨(R Z507 u106 106),(R (R Z5815 u38 38) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z6852 u110 110),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,(R (R Z2804 u86 86) u102 102),Z3670⟩,⟨⟨Z695,Z6107,Z695,Z695⟩,⟨(R Z1791 u33 33),Z7115,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R Z3012 u106 106),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50),Z6439,(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50),(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50)⟩,⟨Z2217,Z7414,Z2217,Z2217⟩,Z3210,(R (R Z5023 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5028 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z6474 u44 44),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2225,Z7431,Z2225,Z2225⟩,Z3221⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z5385 u22 22) u38 38) u86 86) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),Z6711,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7787 u44 44) u110 110),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3393⟩,⟨⟨(R u15 Z531 15),Z5883,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),(R Z6869 u44 44),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u63 Z2824 63),Z3686⟩,⟨⟨Z705,Z6126,Z705,Z705⟩,⟨(R (R Z1812 u97 97) u100 100),Z7122,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z3049 127),(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5124,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),Z6522,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2293 u100 100),Z7611,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u63 Z3247 63)⟩,⟨⟨Z353,(R (R Z5417 u22 22) u86 86),Z353,Z353⟩,⟨(R u90 Z1330 90),Z6747,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2632 113),Z7840,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩,⟨⟨(R Z590 u44 44),Z5987,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1496,Z6899,Z1496,Z1496⟩,(R (R Z2884 u24 24) u40 40),Z3762⟩,⟨⟨(R u15 Z734 15),Z6182,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,(R Z7164 u44 44),Z1913,Z1913⟩,Z3099,(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z5315 u22 22) u86 86),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6610 u44 44),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2358,Z7657,Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5674 u38 38) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1367,Z6790,Z1367,Z1367⟩,(R u49 Z2706 49),Z3543⟩,⟨⟨Z614,Z6030,Z614,Z614⟩,⟨Z1536,(R Z7005 u110 110),Z1536,Z1536⟩,Z2912,Z3832⟩,⟨⟨(R u79 Z757 79),Z6231,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2064 104),(R Z7261 u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3120,Z4918⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5354 u22 22) u38 38) u86 86) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z6678 u44 44),Z1181,Z1181⟩,⟨(R (R Z2476 u40 40) u44 44),Z7687,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3299 127)⟩,⟨⟨Z459,(R (R Z5791 u38 38) u102 102),Z459,Z459⟩,⟨(R u90 Z1421 90),Z6827,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z2774 u38 38) u50 50),Z3617⟩,⟨⟨(R u79 Z659 79),(R Z6086 u110 110),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1618,Z7052,Z1618,Z1618⟩,Z2965,Z3880⟩,⟨⟨(R u79 Z789 79),(R Z6331 u44 44),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 (R u34 Z2141 34) 42),(R Z7338 u44 44),(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,(R u127 Z3166 127),(R (R Z4982 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5077 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R Z6479 u110 110),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2236,Z7458,Z2236,Z2236⟩,(R Z3227 u110 110)⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5389 u22 22) u38 38) u86 86) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1317 90),Z6722,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2574 113),(R Z7793 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3399⟩,⟨⟨(R u79 Z545 79),Z5954,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,(R (R Z6874 u44 44) u110 110),Z1470,Z1470⟩,(R u127 Z2840 127),Z3716⟩,⟨⟨Z714,Z6146,Z714,Z714⟩,⟨(R u36 (R u34 Z1821 34) 36),Z7126,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,(R u127 Z3057 127),(R (R (R (R Z4790 u22 22) u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5143,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1012 84),Z6571,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2338,(R Z7626 u44 44),Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5479 u38 38) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1334 90),(R Z6759 u44 44),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2636 113),(R (R Z7844 u44 44) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3491⟩,⟨⟨Z600,Z6006,Z600,Z600⟩,⟨Z1503,Z6943,Z1503,Z1503⟩,(R u88 Z2889 88),Z3774⟩,⟨⟨(R u15 Z741 15),Z6198,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7169 u110 110),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z3107,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5321 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1129,Z6622,Z1129,Z1129⟩,⟨(R u42 Z2367 42),(R Z7673 u44 44),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z423 1),(R (R Z5719 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1388,Z6812,Z1388,Z1388⟩,(R u113 Z2727 113),Z3575⟩,⟨⟨Z618,Z6042,Z618,Z618⟩,⟨(R u90 Z1545 90),Z7024,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2930 49),Z3858⟩,⟨⟨(R u15 Z761 15),(R Z6274 u44 44),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7278 u44 44),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3124,(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5360 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6686 u44 44),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2498 104),Z7709,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3318⟩,⟨⟨Z486,(R (R Z5804 u38 38) u102 102),Z486,Z486⟩,⟨(R u84 Z1428 84),(R Z6834 u44 44),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R Z2779 u22 22) u38 38) u50 50),Z3642⟩,⟨⟨Z679,Z6094,Z679,Z679⟩,⟨(R Z1630 u24 24),Z7106,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2992,Z4733⟩,⟨⟨(R u79 Z794 79),Z6346,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 (R u34 Z2153 34) 42),Z7368,(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,Z3192,Z5000⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5085 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z952 84),Z6499,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2241,Z7466,Z2241,Z2241⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5404 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1321 90),Z6731,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2598 49),Z7805,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3437⟩,⟨⟨(R u79 Z556 79),Z5962,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R Z6878 u110 110),Z1481,Z1481⟩,(R u127 Z2849 127),Z3722⟩,⟨⟨(R Z721 u110 110),(R Z6154 u110 110),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1871,Z7142,Z1871,Z1871⟩,Z3068,(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5159 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),(R Z6587 u110 110),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2342 u110 110),Z7632,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 Z386 104),(R (R Z5599 u38 38) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1338 90),Z6763,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2669 u20 20) u50 50),(R Z7848 u44 44),(R (R Z2669 u20 20) u50 50),(R (R Z2669 u20 20) u50 50)⟩,Z3498⟩,⟨⟨Z604,(R Z6014 u110 110),Z604,Z604⟩,⟨(R (R Z1521 u22 22) u26 26),Z6971,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R u104 Z2897 104),Z3817⟩,⟨⟨(R u79 Z745 79),(R Z6214 u44 44),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2002 u40 40),Z7229,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3111,(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5340 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z6659 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7678 u44 44) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5723 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6817,Z1394,Z1394⟩,(R u113 Z2738 113),Z3589⟩,⟨⟨(R u15 Z634 15),Z6058,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7031 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2946 113),Z3863⟩,⟨⟨(R u15 Z765 15),Z6283,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2084 42),(R Z7286 u44 44),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3151 127),(R (R Z4944 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),(R (R Z5365 u22 22) u86 86),(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,⟨Z1235,(R Z6694 u110 110),Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R (R Z7723 u44 44) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3328⟩,⟨⟨(R u90 Z497 90),(R (R Z5810 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1432 90),Z6838,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R Z2801 u86 86),Z3661⟩,⟨⟨Z690,Z6102,Z690,Z690⟩,⟨(R u88 Z1647 88),Z7112,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u90 Z3004 90),(R (R Z4742 u38 38) u102 102)⟩,⟨⟨(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50),(R Z6434 u110 110),(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50),(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50)⟩,⟨(R Z2211 u44 44),(R Z7389 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3197,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1000 84),(R Z6514 u44 44),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2287,(R Z7600 u44 44),Z2287,Z2287⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5413 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1326 90),Z6742,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u113 Z2621 113),(R Z7836 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩,⟨⟨Z579,Z5970,Z579,Z579⟩,⟨Z1492,Z6883,Z1492,Z1492⟩,Z2859,Z3756⟩,⟨⟨(R u15 Z727 15),Z6162,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7159 u110 110),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R Z3094 u44 44),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5166,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6595,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2347,Z7641,Z2347,Z2347⟩,(R u127 Z3263 127)⟩,⟨⟨(R u88 Z393 88),(R (R Z5619 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1355,Z6782,Z1355,Z1355⟩,⟨(R Z2694 u100 100),Z7852,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3524⟩,⟨⟨Z609,Z6022,Z609,Z609⟩,⟨Z1529,(R Z6987 u44 44),Z1529,Z1529⟩,(R u104 Z2902 104),Z3828⟩,⟨⟨(R u79 Z750 79),Z6222,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),Z7236,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3116,Z4909⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5349 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z6670,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7682 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z449 65),Z5748,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z6823,Z1413,Z1413⟩,(R u113 Z2745 113),Z3613⟩,⟨⟨(R u79 Z648 79),Z6078,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7042,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2955 113),Z3873⟩,⟨⟨(R u79 Z785 79),Z6306,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7291,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3162 127),(R (R Z4951 u22 22) u86 86)⟩⟩,⟨⟨⟨Z275,(R (R Z5371 u22 22) u86 86),Z275,Z275⟩,⟨(R (R Z1260 u17 17) u26 26),Z6702,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u113 Z2527 113),(R Z7728 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨Z512,Z5824,Z512,Z512⟩,⟨(R u90 Z1436 90),Z6854,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R (R Z2805 u86 86) u102 102),Z3680⟩,⟨⟨Z696,Z6110,Z696,Z696⟩,⟨Z1808,Z7116,Z1808,Z1808⟩,(R u63 Z3024 63),Z4755⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6442,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2218,(R Z7418 u44 44),Z2218,Z2218⟩,Z3212,(R (R Z5024 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z5035,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z6475 u44 44),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2229,Z7441,Z2229,Z2229⟩,(R Z3224 u110 110)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R (R Z5386 u22 22) u38 38) u86 86) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z6713,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2568 113),(R Z7788 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3394⟩,⟨⟨(R u79 Z539 79),(R Z5935 u44 44),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,(R Z6870 u110 110),Z1452,Z1452⟩,(R u63 Z2826 63),Z3688⟩,⟨⟨Z708,Z6127,Z708,Z708⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7123 u44 44),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z3050 127),(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5125,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z6526,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R Z2294 u100 100) u106 106),Z7621,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨Z354,(R (R Z5434 u38 38) u102 102),Z354,Z354⟩,⟨(R u90 Z1331 90),Z6752,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2633 113),Z7841,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩,⟨⟨Z593,Z5994,Z593,Z593⟩,⟨Z1497,Z6900,Z1497,Z1497⟩,(R (R Z2885 u24 24) u40 40),Z3763⟩,⟨⟨(R u15 Z735 15),Z6186,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7166 u44 44),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z3100,Z4855⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5316 u22 22) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6611 u44 44),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2360 42),Z7658,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5675 u38 38) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1369,Z6806,Z1369,Z1369⟩,(R u49 Z2707 49),Z3553⟩,⟨⟨Z615,Z6031,Z615,Z615⟩,⟨(R u90 Z1538 90),Z7006,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u49 Z2920 49),Z3847⟩,⟨⟨Z758,Z6258,Z758,Z758⟩,⟨(R u104 Z2065 104),Z7262,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3121,Z4919⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5355 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6679 u44 44),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2477 u44 44),(R Z7700 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u42 Z466 42),(R (R Z5795 u38 38) u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6828,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,(R (R Z2775 u22 22) u50 50),Z3618⟩,⟨⟨(R u79 Z660 79),(R Z6087 u110 110),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z7062,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u42 Z2971 42),Z3881⟩,⟨⟨(R u79 Z790 79),(R Z6334 u110 110),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u42 (R u34 Z2144 34) 42),Z7350,(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,Z3175,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5079 u22 22) u38 38) u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z949 84),Z6482,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2237,(R Z7463 u44 44),Z2237,Z2237⟩,(R Z3228 u110 110)⟩,⟨⟨(R u15 Z309 15),(R (R Z5392 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1318 90),(R Z6726 u44 44),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2576 113),Z7794,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3418⟩,⟨⟨(R u79 Z550 79),Z5955,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z6875 u44 44),Z1471,Z1471⟩,(R u127 Z2841 127),Z3718⟩,⟨⟨Z718,Z6147,Z718,Z718⟩,⟨(R u36 (R u34 Z1822 34) 36),Z7127,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u127 Z3061 127),(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5144,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z6578,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2339,(R Z7629 u110 110),Z2339,Z2339⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5504,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1335 90),(R Z6760 u110 110),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2645,(R (R Z7845 u44 44) u110 110),Z2645,Z2645⟩,Z3493⟩,⟨⟨Z601,Z6007,Z601,Z601⟩,⟨Z1504,(R Z6966 u44 44),Z1504,Z1504⟩,(R u104 Z2891 104),Z3794⟩,⟨⟨(R u79 Z742 79),Z6199,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1923 u97 97),Z7171,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3108,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5323 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1141,Z6627,Z1141,Z1141⟩,⟨(R Z2372 u38 38),(R Z7674 u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5720 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z6813 u44 44),Z1389,Z1389⟩,(R u113 Z2731 113),Z3582⟩,⟨⟨(R u15 Z619 15),Z6043,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1550 u86 86),(R (R Z7027 u44 44) u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2932 49),Z3860⟩,⟨⟨(R u15 Z762 15),(R Z6278 u110 110),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7279 u110 110),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u63 Z3127 63),(R (R Z4940 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5361 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6687 u44 44),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2503 u110 110),(R Z7718 u44 44),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3320⟩,⟨⟨(R u90 Z488 90),(R (R Z5805 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1429 84),(R Z6835 u110 110),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2781,Z3644⟩,⟨⟨Z683,Z6095,Z683,Z683⟩,⟨(R Z1631 u24 24),Z7107,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u90 Z2995 90),(R (R Z4735 u22 22) u86 86)⟩,⟨⟨Z810,Z6406,Z810,Z810⟩,⟨(R u42 (R u34 Z2154 34) 42),Z7369,(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,Z3194,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5086 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),Z6502,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2274,Z7467,Z2274,Z2274⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5406 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1322 90),Z6736,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2607 49),(R Z7809 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3451⟩,⟨⟨(R u79 Z557 79),Z5963,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z6880 u110 110),Z1482,Z1482⟩,(R u127 Z2850 127),Z3733⟩,⟨⟨(R Z722 u110 110),(R Z6155 u110 110),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7144,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z3071,(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5160 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6590,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2343 u110 110),Z7637,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5605,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1339 90),Z6767,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u84 Z2682 84),(R Z7849 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3506⟩,⟨⟨Z605,(R Z6015 u110 110),Z605,Z605⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6977 u44 44),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u88 Z2898 88),Z3823⟩,⟨⟨(R u79 Z747 79),(R Z6215 u44 44),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R Z7233 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3112,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5341 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z6663,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7679 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5724 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z6818,Z1400,Z1400⟩,(R u113 Z2739 113),Z3591⟩,⟨⟨(R u79 Z645 79),Z6067,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7032 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2947 113),Z3864⟩,⟨⟨(R u15 Z766 15),Z6290,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2090 42),(R Z7287 u110 110),(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u127 Z3152 127),(R (R Z4948 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R (R Z5367 u22 22) u86 86),(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6695 u110 110),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R Z7724 u44 44),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50)⟩,Z3352⟩,⟨⟨(R u90 Z499 90),(R (R Z5811 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1433 90),Z6848,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2802 u86 86) u102 102),Z3663⟩,⟨⟨Z691,Z6103,Z691,Z691⟩,⟨Z1655,(R Z7113 u44 44),Z1655,Z1655⟩,(R u90 Z3006 90),Z4747⟩,⟨⟨(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50),(R Z6435 u110 110),(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50),(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50)⟩,⟨(R Z2212 u44 44),(R Z7391 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3200,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z6515 u44 44),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z7602,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5414 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1327 90),(R Z6743 u44 44),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u113 Z2622 113),(R Z7837 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩,⟨⟨Z582,Z5978,Z582,Z582⟩,⟨Z1493,Z6889,Z1493,Z1493⟩,(R Z2880 u40 40),Z3758⟩,⟨⟨(R u15 Z728 15),Z6163,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1897 u33 33),Z7160,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R Z3095 u44 44),Z4836⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5187,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,Z6598,Z1063,Z1063⟩,⟨(R u42 Z2349 42),Z7642,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3264⟩,⟨⟨(R u104 Z394 104),(R (R Z5622 u38 38) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1356,Z6784,Z1356,Z1356⟩,Z2700,Z3536⟩,⟨⟨Z610,Z6023,Z610,Z610⟩,⟨Z1530,Z6989,Z1530,Z1530⟩,(R u88 Z2903 88),Z3829⟩,⟨⟨(R u79 Z751 79),Z6223,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2010 104),Z7237,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3117,Z4910⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5350 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z6671,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7683 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z450 65),Z5750,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z6824 u44 44),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,Z2750,Z3614⟩,⟨⟨(R u79 Z656 79),Z6079,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7047,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2956 113),Z3874⟩,⟨⟨(R u79 Z786 79),Z6314,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7298,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3163 127),(R (R Z4957 u38 38) u102 102)⟩⟩,⟨⟨⟨Z284,(R (R Z5372 u22 22) u86 86),Z284,Z284⟩,⟨(R u90 Z1262 90),Z6703,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2530 113),(R Z7729 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u15 Z513 15),Z5827,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z1437 84),Z6855,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2806,Z3682⟩,⟨⟨Z697,Z6111,Z697,Z697⟩,⟨Z1809,Z7117,Z1809,Z1809⟩,(R u63 Z3025 63),Z4756⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6446,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2219,Z7422,Z2219,Z2219⟩,Z3214,(R (R Z5025 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5075 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6476 u44 44),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2230,Z7453,Z2230,Z2230⟩,Z3225⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R (R Z5387 u22 22) u38 38) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1287 u81 81),Z6719,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2569 113),(R Z7789 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3395⟩,⟨⟨(R u79 Z543 79),(R Z5939 u110 110),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,Z6872,Z1464,Z1464⟩,(R u127 Z2834 127),Z3699⟩,⟨⟨Z709,Z6134,Z709,Z709⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7124 u110 110),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u127 Z3051 127),(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5139 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z6530,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2295,(R (R Z7623 u44 44) u110 110),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨Z364,(R (R Z5455 u38 38) u102 102),Z364,Z364⟩,⟨(R u90 Z1332 90),Z6753,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2634 113),Z7842,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3488⟩,⟨⟨Z594,Z5995,Z594,Z594⟩,⟨Z1499,(R Z6927 u44 44),Z1499,Z1499⟩,Z2886,Z3764⟩,⟨⟨(R u15 Z737 15),Z6190,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7167 u110 110),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3101,Z4857⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R (R (R (R Z5318 u22 22) u38 38) u86 86) u102 102),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6618,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2361 42),Z7659,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),Z5681,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z6807,Z1381,Z1381⟩,(R u49 Z2718 49),Z3559⟩,⟨⟨Z616,Z6034,Z616,Z616⟩,⟨(R u90 Z1539 90),Z7007,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u49 Z2921 49),Z3849⟩,⟨⟨(R u15 Z759 15),Z6270,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z7263,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z3122,Z4920⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5358 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6682 u44 44),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7701 u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3316⟩,⟨⟨(R u42 Z472 42),(R (R Z5802 u38 38) u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u90 Z1423 90),Z6830,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R (R (R Z2776 u22 22) u38 38) u50 50),Z3619⟩,⟨⟨Z669,Z6090,Z669,Z669⟩,⟨(R Z1628 u24 24),Z7067,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u42 Z2977 42),Z3883⟩,⟨⟨(R u79 Z791 79),Z6338,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z7365 u44 44),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,Z3177,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5082 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),Z6486,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2238,(R Z7464 u110 110),Z2238,Z2238⟩,(R Z3229 u110 110)⟩,⟨⟨(R u15 Z314 15),(R (R Z5395 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1319 90),(R Z6727 u110 110),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2593 u98 98),Z7795,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3433⟩,⟨⟨(R u79 Z551 79),Z5958,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z6876 u44 44),Z1478,Z1478⟩,(R u127 Z2846 127),Z3719⟩,⟨⟨(R Z719 u110 110),(R Z6150 u44 44),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u36 Z1828 36),(R Z7140 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3062 127),(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z6579,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2340,Z7630,Z2340,Z2340⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5596,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1336 90),Z6761,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2647,(R Z7846 u44 44),Z2647,Z2647⟩,Z3495⟩,⟨⟨Z602,(R Z6010 u44 44),Z602,Z602⟩,⟨Z1510,Z6968,Z1510,Z1510⟩,(R u88 Z2892 88),Z3810⟩,⟨⟨(R u79 Z743 79),Z6202,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z7172,Z1977,Z1977⟩,Z3109,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5325 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1142,(R Z6654 u44 44),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7676,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5721 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z6815,Z1390,Z1390⟩,(R u113 Z2732 113),Z3585⟩,⟨⟨(R u15 Z621 15),Z6050,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z7028 u44 44),Z1553,Z1553⟩,(R u113 Z2940 113),Z3861⟩,⟨⟨(R u15 Z763 15),(R Z6279 u110 110),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7282,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u63 Z3128 63),(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,(R (R Z5362 u22 22) u86 86),Z244,Z244⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6690 u110 110),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u49 Z2514 49),(R Z7719 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u90 Z491 90),(R (R Z5806 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1430,Z6836,Z1430,Z1430⟩,Z2790,Z3645⟩,⟨⟨Z688,Z6098,Z688,Z688⟩,⟨(R u88 Z1643 88),Z7109,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u90 Z2998 90),Z4738⟩,⟨⟨Z864,Z6414,Z864,Z864⟩,⟨(R u42 Z2155 42),Z7387,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3195,(R (R Z5003 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5089,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z6503,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2275,Z7476,Z2275,Z2275⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5407 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1323 90),Z6737,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2609 49),(R Z7812 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3452⟩,⟨⟨Z562,Z5966,Z562,Z562⟩,⟨Z1490,Z6881,Z1490,Z1490⟩,(R u127 Z2852 127),Z3735⟩,⟨⟨(R Z723 u110 110),Z6158,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1893 u33 33) u38 38),Z7151,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z3086,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5161 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6591,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2344 u110 110),(R Z7639 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u88 Z391 88),Z5606,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1340 90),Z6768,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u84 Z2688 84),(R Z7850 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3517⟩,⟨⟨Z606,Z6018,Z606,Z606⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6978 u110 110),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u104 Z2899 104),Z3826⟩,⟨⟨(R u79 Z748 79),(R Z6218 u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R Z7234 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3113,(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5343 u22 22) u38 38) u86 86) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z6666,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7680 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z446 65),Z5731,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z6820,Z1401,Z1401⟩,(R u113 Z2743 113),Z3595⟩,⟨⟨(R u79 Z646 79),Z6070,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7034,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2952 113),Z3866⟩,⟨⟨(R u15 Z767 15),Z6298,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2109 u33 33),(R Z7289 u110 110),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3153 127),(R (R Z4949 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R (R Z5369 u22 22) u86 86),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z6698 u110 110),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u113 Z2525 113),(R Z7726 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨(R u90 Z502 90),(R (R Z5814 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z6851 u44 44),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,(R (R Z2803 u86 86) u102 102),Z3665⟩,⟨⟨Z694,Z6106,Z694,Z694⟩,⟨(R u36 Z1770 36),(R Z7114 u110 110),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u90 Z3009 90),Z4749⟩,⟨⟨(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50),Z6438,(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50),(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50)⟩,⟨(R Z2214 u44 44),Z7397,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3208,(R (R Z5021 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u98 98),(R (R Z5118 u38 38) u102 102),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z6518 u110 110),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z2290 u100 100) u106 106),Z7603,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5415 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1328 90),(R Z6744 u110 110),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2623 113),(R Z7838 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩,⟨⟨(R Z587 u44 44),Z5982,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,Z6890,Z1494,Z1494⟩,(R (R Z2882 u24 24) u40 40),Z3760⟩,⟨⟨(R u15 Z730 15),Z6166,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,Z7162,Z1911,Z1911⟩,(R Z3096 u44 44),Z4838⟩⟩,⟨⟨⟨Z139,Z5188,Z139,Z139⟩,⟨Z1064,Z6599,Z1064,Z1064⟩,⟨(R u42 Z2354 42),(R Z7655 u44 44),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5624 u38 38) u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1364,Z6785,Z1364,Z1364⟩,(R u49 Z2701 49),Z3538⟩,⟨⟨Z612,Z6026,Z612,Z612⟩,⟨(R u90 Z1532 90),Z6990,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u104 (R u88 Z2904 88) 104),Z3830⟩,⟨⟨(R u79 Z752 79),Z6226,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2013 104),Z7245,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3118,Z4913⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5351 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z6674 u44 44) u110 110),Z1167,Z1167⟩,⟨Z2454,(R Z7684 u110 110),Z2454,Z2454⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z452 65),Z5751,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z6825 u110 110),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,Z2753,Z3615⟩,⟨⟨(R u79 Z657 79),(R Z6082 u44 44),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7049 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2958 113),Z3875⟩,⟨⟨(R u79 Z787 79),Z6318,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7302 u44 44),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3164 127),Z4979⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R (R (R Z5382 u22 22) u38 38) u86 86) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),Z6706,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2531 113),Z7730,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u15 Z518 15),Z5869,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1438 84),(R Z6858 u44 44),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u63 Z2814 63),Z3683⟩,⟨⟨Z702,Z6118,Z702,Z702⟩,⟨Z1810,Z7119,Z1810,Z1810⟩,(R u63 Z3037 63),Z4757⟩,⟨⟨Z917,Z6451,Z917,Z917⟩,⟨Z2223,Z7425,Z2223,Z2223⟩,Z3216,(R (R Z5026 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23448 ok23448)
