import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20194 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131954818023491) (lf 90117) (lf 90117)) (node (lf 11142112669538808283150) (lf 12818087948) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 876647) (lf 7248478244) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 1006739467) (lf 1117004867438575632) (lf 1006739467) (lf 1006739467)) (node (lf 106115288719541) (lf 12818677828) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117024664621465800) (lf 111063023321162) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3440961)) (node (node (lf 29139004497941) (lf 112161863352360) (lf 29139004497941) (lf 29139004497941)) (node (lf 118211393167559) (lf 1044909887320522760) (lf 118211393167559) (lf 118211393167559)) (lf 68727329415221) (lf 3277173)) (node (node (lf 1319055) (lf 981896881838440512) (lf 1319055) (lf 1319055)) (node (lf 14832787605) (lf 801722100888190996) (lf 14832787605) (lf 14832787605)) (lf 16980599003) (lf 1116982328255512604))) (node (node (node (lf 1335443) (lf 138552156905596) (lf 1335443) (lf 1335443)) (node (lf 32439284424723) (lf 105013292908564) (lf 32439284424723) (lf 32439284424723)) (node (lf 1597603) (lf 101166210383910) (lf 1597603) (lf 1597603)) (lf 3178773)) (node (node (lf 1206980094371930116) (lf 963869282075574296) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1581243) (lf 74769206706184) (lf 1581243) (lf 1581243)) (node (lf 1639378441600868452) (lf 127550597431364) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162443)) (node (node (lf 12282159251) (lf 1117005965339246632) (lf 12282159251) (lf 12282159251)) (node (lf 127556839325832) (lf 101165002031116) (lf 127556839325832) (lf 127556839325832)) (lf 9298276040563618513076) (lf 3539325)) (node (node (lf 1319057) (lf 981902379933450326) (lf 1319057) (lf 1319057)) (node (lf 135254360342726) (lf 1044916484390289428) (lf 135254360342726) (lf 135254360342726)) (lf 16980599005) (lf 138546787147816))) (node (node (node (lf 1105927) (lf 819734300642705424) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 12818350116) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449944167) (lf 12348751914) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 11745222791) (lf 119860458373144) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 74769609555976) (lf 1581247) (lf 1581247)) (lf 16040943791) (lf 3490135)) (node (node (lf 6107144219) (lf 8855301945472603127860) (lf 6107144219) (lf 6107144219)) (node (lf 8043708269824413548682) (lf 101167015542796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2039929) (lf 112161125957648)) (node (node (lf 1368103) (lf 1117012568046501978) (lf 1368103) (lf 1368103)) (node (lf 138003542139083) (lf 97859890659364) (lf 138003542139083) (lf 138003542139083)) (lf 2105591) (lf 981883680853491747))) (node (node (node (lf 1122313) (lf 7084360451406527102992) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 105015709941810) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1908841) (lf 9002902918560800620594) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 5570453523) (lf 918836589034422300) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 74772696612872) (lf 614467) (lf 614467)) (lf 7852679219) (lf 3342691)) (node (node (lf 10537361557) (lf 9150666023434607001652) (lf 10537361557) (lf 10537361557)) (node (lf 1071970524325265550) (lf 1099005860212703244) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 136905641238713) (lf 117658683621400)) (node (node (lf 57727112241189) (lf 12818571332) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810589) (lf 120958627840036) (lf 1810589) (lf 1810589)) (lf 8657969217) (lf 1135009371618508858)))) (node (node (node (node (lf 1106053) (lf 113263388508227) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 12819300364) (lf 16040452263) (lf 16040452263)) (node (lf 1925349) (lf 1099005860212703268) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 2885804043) (lf 109961631989784) (lf 2885804043) (lf 2885804043)) (node (lf 105565532897460) (lf 945864779774967878) (lf 105565532897460) (lf 105565532897460)) (node (lf 8255283307) (lf 134152767570008) (lf 8255283307) (lf 8255283307)) (lf 3547567)) (node (node (lf 10537312403) (lf 112163071459368) (lf 10537312403) (lf 10537312403)) (node (lf 118210990497927) (lf 909801897425715208) (lf 118210990497927) (lf 118210990497927)) (lf 13724936103172250681444) (lf 3375481)) (node (node (lf 1237135) (lf 7896134310629814681664) (lf 1237135) (lf 1237135)) (node (lf 14765670548) (lf 828760197903564820) (lf 14765670548) (lf 14765670548)) (lf 16846250171) (lf 100066497314856))) (node (node (node (lf 872488965) (lf 1135020366734786638) (lf 872488965) (lf 872488965)) (node (lf 102816619602099) (lf 105013293121556) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852597349) (lf 1098979475289178150) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 3154255887) (lf 963870381587218456) (lf 3154255887) (lf 3154255887)) (node (lf 1581237) (lf 74772696367112) (lf 1581237) (lf 1581237)) (node (lf 7584211023) (lf 120953527566424) (lf 7584211023) (lf 7584211023)) (lf 3457359)) (node (node (lf 14429905047) (lf 1117024657037197352) (lf 14429905047) (lf 14429905047)) (node (lf 50033081278475) (lf 97859890610188) (lf 50033081278475) (lf 50033081278475)) (lf 8121147479) (lf 3506559)) (node (node (lf 319523) (lf 1117024662405972080) (lf 319523) (lf 319523)) (node (lf 1108003719927611542) (lf 9003056024455457079316) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549853) (lf 864786796906020910))) (node (node (node (lf 2617368583) (lf 927820693310210064) (lf 2617368583) (lf 2617368583)) (node (lf 12416622771) (lf 7248535588) (lf 12416622771) (lf 12416622771)) (node (lf 6912794663) (lf 108856349327402) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 1140973581) (lf 981902372551442456) (lf 1140973581) (lf 1140973581)) (node (lf 1581121) (lf 74772696563720) (lf 1581121) (lf 1581121)) (lf 8855513644349823500462) (lf 3440987)) (node (node (lf 14698111123) (lf 1135017069340753972) (lf 14698111123) (lf 14698111123)) (node (lf 14765629642) (lf 1098976173398310924) (lf 14765629642) (lf 14765629642)) (lf 70926621122649) (lf 1134996725959720976)) (node (node (lf 56628003266567) (lf 8043744299713359953998) (lf 56628003266567) (lf 56628003266567)) (node (lf 1126020867820175514) (lf 7248101412) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2056431) (lf 109964250497078))) (node (node (node (lf 22541666230281) (lf 8855247882485865283600) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957911) (lf 12348809284) (lf 101717107957911) (lf 101717107957911)) (node (lf 13282160193960349040680) (lf 9003056040948131495986) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326259)) (node (node (lf 12013707411) (lf 1080973872201596956) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 801715505026449416) (lf 1728707) (lf 1728707)) (lf 16577896691) (lf 3211625)) (node (node (lf 14832345237) (lf 112163609296950) (lf 14832345237) (lf 14832345237)) (node (lf 22549495824) (lf 101165002162196) (lf 22549495824) (lf 22549495824)) (lf 1153058410315284664) (lf 138549404860440)) (node (node (lf 1333122667058085924) (lf 74773166325768) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16980353229) (lf 108856349327396) (lf 16980353229) (lf 16980353229)) (lf 17249018097) (lf 963875884313002048)))) (node (node (node (node (lf 1597573) (lf 119860458373155) (lf 1597573) (lf 1597573)) (node (lf 1974447) (lf 120952655151116) (lf 1974447) (lf 1974447)) (node (lf 1925351) (lf 91264028852262) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 13624270987) (lf 13690535960) (lf 13624270987) (lf 13624270987)) (node (lf 136352328261812) (lf 7248535640) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040943819) (lf 134152767570028) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 12147925125) (lf 136352864600104) (lf 12147925125) (lf 12147925125)) (node (lf 7896134315035445444742) (lf 74774039166984) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16712114419) (lf 3506553)) (node (node (lf 2214830105) (lf 117661436018774) (lf 2214830105) (lf 2214830105)) (node (lf 1761367) (lf 9002812830075578630164) (lf 1761367) (lf 1761367)) (lf 68727732084845) (lf 13423108136))) (node (node (node (lf 1409392645) (lf 1117010366271782998) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273753084066) (lf 1098959680724262932) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7315693637) (lf 1044926380263669798) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 5301723143) (lf 1080969471201902616) (lf 5301723143) (lf 5301723143)) (node (lf 2072757) (lf 666607514460258312) (lf 2072757) (lf 2072757)) (lf 7449927727) (lf 3244369)) (node (node (lf 48929945329673) (lf 112163609231406) (lf 48929945329673) (lf 48929945329673)) (node (lf 120410416455883) (lf 127550328438796) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791) (lf 13423370275)) (node (node (lf 1466531) (lf 981897982155374670) (lf 1466531) (lf 1466531)) (node (lf 189124053770264) (lf 101166210138148) (lf 189124053770264) (lf 189124053770264)) (lf 1007735) (lf 963865988708352046))) (node (node (node (lf 10134560903) (lf 1116971880478343184) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 105014501081126) (lf 134702322573461) (lf 134702322573461)) (node (lf 15638257863) (lf 101167015690290) (lf 15638257863) (lf 15638257863)) (lf 3457321)) (node (node (lf 9731956873) (lf 1135043453861691416) (lf 9731956873) (lf 9731956873)) (node (lf 1441222253865320480) (lf 747672307753074696) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7584211049) (lf 3277149)) (node (node (lf 8043618171440365453450) (lf 1080976072835465268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1695823) (lf 12348915724) (lf 1695823) (lf 1695823)) (lf 13872528070710259515496) (lf 102265520603160)) (node (node (lf 100617059360903) (lf 8855419053356566134862) (lf 100617059360903) (lf 100617059360903)) (node (lf 191323345494106) (lf 1044932977064558628) (lf 191323345494106) (lf 191323345494106)) (lf 1958079) (lf 1080963977066709046))) (node (node (node (lf 110510650499207) (lf 918839886764048400) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617327796375) (lf 108858027065412) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904835915977) (lf 115461069619268) (lf 136904835915977) (lf 136904835915977)) (lf 3359035)) (node (node (lf 12013756563) (lf 963882480913006620) (lf 12013756563) (lf 12013756563)) (node (lf 1459221259480481796) (lf 891813890416492552) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880275) (lf 3309933)) (node (node (lf 221207) (lf 927853685907243066) (lf 221207) (lf 221207)) (node (lf 12470512451469747699730) (lf 1098959680723779604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056315) (lf 819744752848519196)) (node (node (lf 10994520702000933650442) (lf 990866691188293640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 778319) (lf 134148203773988) (lf 778319) (lf 778319)) (lf 2105537) (lf 13691846819)))) (node (node (node (node (lf 1597575) (lf 131955086876784) (lf 1597575) (lf 1597575)) (node (lf 131954281660560) (lf 134153237331980) (lf 131954281660560) (lf 131954281660560)) (node (lf 1990891) (lf 801731997700866086) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 15944059559941) (lf 138546786926616) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550824091) (lf 1099005860212703327) (lf 12550824091) (lf 12550824091)) (node (lf 68727060930661) (lf 1098989367538040900) (lf 68727060930661) (lf 68727060930661)) (lf 3211591)) (node (node (lf 1677910023) (lf 119860458373160) (lf 1677910023) (lf 1677910023)) (node (lf 128106595147913) (lf 1098953083654602760) (lf 128106595147913) (lf 128106595147913)) (lf 16980582645) (lf 3375485)) (node (node (lf 4362346521) (lf 138552156946556) (lf 4362346521) (lf 4362346521)) (node (lf 103367511432038939215151174) (lf 101165002588180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020102025499227619420) (lf 113260637044776))) (node (node (node (lf 4630683653) (lf 1135043456478969976) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 105015306240036) (lf 1482805) (lf 1482805)) (node (lf 6778560549) (lf 1044932977064558634) (lf 6778560549) (lf 6778560549)) (lf 3473695)) (node (node (lf 11745239183) (lf 136352864600088) (lf 11745239183) (lf 11745239183)) (node (lf 532543) (lf 666607517547266056) (lf 532543) (lf 532543)) (lf 16175194343) (lf 3162451)) (node (node (lf 10330573015638421454856) (lf 900825490670485556) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 129206375243915) (lf 101166210138124) (lf 129206375243915) (lf 129206375243915)) (lf 16577880247) (lf 819744752043212816)) (node (node (lf 10773348927599102173218) (lf 1080981572004216918) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 104576584825608357357961242) (lf 91265370996772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 974943) (lf 1135002774548742190))) (node (node (node (lf 13355835527) (lf 918820095554453520) (lf 13355835527) (lf 13355835527)) (node (lf 1098979476296319124) (lf 12818350122) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16577781959) (lf 101167016017970) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 1812111379) (lf 918829991964557340) (lf 1812111379) (lf 1812111379)) (node (lf 12953526433) (lf 747672312182259720) (lf 12953526433) (lf 12953526433)) (lf 17248952553) (lf 3162467)) (node (node (lf 51129237020685) (lf 8043744285419708792884) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405532717255) (lf 134148203773964) (lf 131405532717255) (lf 131405532717255)) (lf 136905775554745) (lf 13691543576)) (node (node (lf 1035923583015338118) (lf 9150566962934502342742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832853197) (lf 108863999754276) (lf 14832853197) (lf 14832853197)) (lf 8658067569) (lf 109964250529850))) (node (node (node (lf 109960357789828) (lf 1135017066924834832) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 6376063044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136905372803273) (lf 134152767569988) (lf 136905372803273) (lf 136905372803273)) (lf 3522875)) (node (node (lf 1220629) (lf 1135019266753396764) (lf 1220629) (lf 1220629)) (node (lf 12027736550504854511682) (lf 1044936277747367944) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16309182643) (lf 3457393)) (node (node (lf 778255) (lf 1080973874617516096) (lf 778255) (lf 778255)) (node (lf 14430134419) (lf 747678906567671828) (lf 14430134419) (lf 14430134419)) (lf 8389615675) (lf 112161126055964)) (node (node (lf 1433647) (lf 1098983321566609416) (lf 1433647) (lf 1433647)) (node (lf 17181671584) (lf 111056580591652) (lf 17181671584) (lf 17181671584)) (lf 3227907) (lf 117661167542358))))) (node (node (node (node (node (lf 90119) (lf 131954818703472) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 6375637004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 942187) (lf 134148203937828) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 1812045835) (lf 1135019265948090384) (lf 1812045835) (lf 1812045835)) (node (lf 136901614297269) (lf 7248535620) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117024664621449416) (lf 115461069832274) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473729)) (node (node (lf 10182728842672787832836) (lf 864790088797028392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127007486189767) (lf 74774039003144) (lf 127007486189767) (lf 127007486189767)) (lf 68727597867109) (lf 3309941)) (node (node (lf 1564833) (lf 1080976073640771648) (lf 1564833) (lf 1564833)) (node (lf 16443400341) (lf 101165002211348) (lf 16443400341) (lf 16443400341)) (lf 16846315739) (lf 1134996726765027356))) (node (node (node (lf 1597587) (lf 963883580894396494) (lf 1597587) (lf 1597587)) (node (lf 63225878470707) (lf 81370236141588) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929278100447367282850) (lf 101166210547750) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 1171471) (lf 981883680853491736) (lf 1171471) (lf 1171471)) (node (lf 1532085) (lf 747672307484426248) (lf 1532085) (lf 1532085)) (node (lf 1957999) (lf 1099005860212703300) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 14429642899) (lf 981902372551442472) (lf 14429642899) (lf 14429642899)) (node (lf 127556839325832) (lf 81368424022028) (lf 127556839325832) (lf 127556839325832)) (lf 2023543) (lf 3359103)) (node (node (lf 1581217) (lf 1080981571735781462) (lf 1581217) (lf 1581217)) (node (lf 118211594469526) (lf 1098959680724041748) (lf 118211594469526) (lf 118211594469526)) (lf 141304224719069) (lf 810743601377476654))) (node (node (node (lf 1006706695) (lf 837748699420622864) (lf 1006706695) (lf 1006706695)) (node (lf 1387137825643986964) (lf 6375899172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7047274567) (lf 127555697705002) (lf 7047274567) (lf 7047274567)) (lf 3227941)) (node (node (lf 13892706439) (lf 131955086458904) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 801715503818375176) (lf 1564859) (lf 1564859)) (lf 16040911055) (lf 3211609)) (node (node (lf 6107389979) (lf 9150449850652492824628) (lf 6107389979) (lf 6107389979)) (node (lf 8634004080183119200394) (lf 97861098684428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528440393833) (lf 112163273441296)) (node (node (lf 30239724216359) (lf 1117024662674407536) (lf 30239724216359) (lf 30239724216359)) (node (lf 138003407855819) (lf 12348375076) (lf 138003407855819) (lf 138003407855819)) (lf 2105583) (lf 837769597188259894))) (node (node (node (lf 13745036271623) (lf 918833289694183440) (lf 13745036271623) (lf 13745036271623)) (node (lf 11437512784544503578646) (lf 105015306387506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66528037642343) (lf 9002920932959310135346) (lf 66528037642343) (lf 66528037642343)) (lf 3162419)) (node (node (lf 82814444134824463330082835) (lf 918839887569354780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 680003) (lf 1044909887320309768) (lf 680003) (lf 680003)) (lf 7986896947) (lf 3424615)) (node (node (lf 14832345243) (lf 9298239976024551850036) (lf 14832345243) (lf 14832345243)) (node (lf 7583948817) (lf 134148204101644) (lf 7583948817) (lf 7583948817)) (lf 141303956185273) (lf 117660831105048)) (node (node (lf 57727112241161) (lf 105012487356424) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980353229) (lf 127555697704996) (lf 16980353229) (lf 16980353229)) (lf 17249050873) (lf 112163072270400)))) (node (node (node (node (lf 1138821) (lf 113263389466702) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 12818350092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990885) (lf 134148204101668) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 5033287691) (lf 112160655245336) (lf 5033287691) (lf 5033287691)) (node (lf 1116998273120780468) (lf 990900776048754758) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315742795) (lf 1098999267706437724) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 12147925139) (lf 1116998268757737512) (lf 12147925139) (lf 12147925139)) (node (lf 127008023109831) (lf 945830694444744712) (lf 127008023109831) (lf 127008023109831)) (lf 13724918087124272316468) (lf 3424633)) (node (node (lf 1564815) (lf 8043708263219759530048) (lf 1564815) (lf 1564815)) (node (lf 16376283284) (lf 801722102096216084) (lf 16376283284) (lf 16376283284)) (lf 16846119099) (lf 102265520603176))) (node (node (node (lf 1409359877) (lf 981902377450422358) (lf 1409359877) (lf 1409359877)) (node (lf 133602945179827) (lf 945837291984273428) (lf 133602945179827) (lf 133602945179827)) (node (lf 7047258181) (lf 1044926379994939430) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 5301739535) (lf 112162668757016) (lf 5301739535) (lf 5301739535)) (node (lf 1581213) (lf 1044909887320064008) (lf 1581213) (lf 1581213)) (node (lf 7584210991) (lf 127550597431384) (lf 7584210991) (lf 7584210991)) (lf 3490127)) (node (node (lf 963870385950048390) (lf 1135043453861691432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175328519692063694914) (lf 12348325900) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8121147447) (lf 3539327)) (node (node (lf 352291) (lf 1135039060915486832) (lf 352291) (lf 352291)) (node (lf 66526426882073) (lf 1098959680724369428) (lf 66526426882073) (lf 66526426882073)) (lf 1153060609606975708) (lf 112161864310830))) (node (node (node (lf 4765048839) (lf 963849490866044944) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025331) (lf 134153237332004) (lf 134702591025331) (lf 134702591025331)) (node (lf 108203214782563847118569510) (lf 127550328700970) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162407)) (node (node (lf 18143082815497) (lf 1080981565829988376) (lf 18143082815497) (lf 18143082815497)) (node (lf 175926223028256) (lf 1044909887320260616) (lf 175926223028256) (lf 175926223028256)) (lf 1974385) (lf 3490139)) (node (node (lf 12550627467) (lf 927853685504589876) (lf 12550627467) (lf 12550627467)) (node (lf 1679562) (lf 12348588044) (lf 1679562) (lf 1679562)) (lf 66528306077785) (lf 89620666875928)) (node (node (lf 56628540137479) (lf 8855401038958056620110) (lf 56628540137479) (lf 56628540137479)) (node (lf 1126020317460381850) (lf 134148203560996) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056383) (lf 112162401181750))) (node (node (node (lf 9739988966106397196292) (lf 9150395787665754980368) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802102669491) (lf 127556168122472) (lf 135802102669491) (lf 135802102669491)) (node (lf 13282196222757368004648) (lf 1098976173398786098) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424565)) (node (node (lf 14161191059) (lf 1117002669220626460) (lf 14161191059) (lf 14161191059)) (node (lf 178127595151426) (lf 801715506368626696) (lf 178127595151426) (lf 178127595151426)) (lf 16846332147) (lf 3309929)) (node (node (lf 990879889489084564) (lf 1135017069474971702) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728595) (lf 81368424153108) (lf 1728595) (lf 1728595)) (lf 1121531563521933496) (lf 89620666974236)) (node (node (lf 1333122667058085896) (lf 105015709597704) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14832738461) (lf 5906137124) (lf 14832738461) (lf 14832738461)) (lf 2105593) (lf 1080969474624847936)))) (node (node (node (node (lf 1138823) (lf 119860458971226) (lf 1138823) (lf 1138823)) (node (lf 1581201) (lf 127556167467020) (lf 1581201) (lf 1581201)) (node (lf 1990887) (lf 1044926379994726438) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 13624369291) (lf 113254932480024) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 134148203995224) (lf 1531963) (lf 1531963)) (node (lf 16846250187) (lf 1098987168514752580) (lf 16846250187) (lf 16846250187)) (lf 3293509)) (node (node (lf 810733704834072708) (lf 138551887888424) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486430125394151096454) (lf 1098953083654438920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905641320629) (lf 3539321)) (node (node (lf 2214830097) (lf 119860459274330) (lf 2214830097) (lf 2214830097)) (node (lf 48934106587207) (lf 101165002424340) (lf 48934106587207) (lf 48934106587207)) (lf 70926889558125) (lf 13423370280))) (node (node (node (lf 2483134469) (lf 1135024764781297750) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 105014500835364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7315693605) (lf 9003056034351061729318) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 5301985295) (lf 1116998268757737496) (lf 5301985295) (lf 5301985295)) (node (lf 2072733) (lf 6567707497755597504520) (lf 2072733) (lf 2072733)) (lf 7449731119) (lf 3260753)) (node (node (lf 10330320810210796666888) (lf 1080973873409556526) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 129206509478091) (lf 7248052236) (lf 129206509478091) (lf 129206509478091)) (lf 16712130775) (lf 734172510832263184)) (node (node (lf 29139809902597) (lf 1117005970976735310) (lf 29139809902597) (lf 29139809902597)) (node (lf 1794139) (lf 91264028819492) (lf 1794139) (lf 1794139)) (lf 1007727) (lf 981880387217866798))) (node (node (node (lf 11208302727) (lf 1134986279256260624) (lf 11208302727) (lf 11208302727)) (node (lf 12416622741) (lf 105015306240042) (lf 12416622741) (lf 12416622741)) (node (lf 15638257831) (lf 101167015854130) (lf 15638257831) (lf 15638257831)) (lf 3522857)) (node (node (lf 10805715081) (lf 109961632088092) (lf 10805715081) (lf 10805715081)) (node (lf 1581241) (lf 828753600028393480) (lf 1581241) (lf 1581241)) (lf 7584194665) (lf 3293533)) (node (node (lf 1286173) (lf 1117004869854494772) (lf 1286173) (lf 1286173)) (node (lf 5302214727) (lf 134152767569932) (lf 5302214727) (lf 5302214727)) (lf 13872528070710259515480) (lf 105564055535640)) (node (node (lf 127005875364007) (lf 9150566958536455831630) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810651) (lf 97863783039012) (lf 1810651) (lf 1810651)) (lf 1153058960071049406) (lf 1116992774085738550))) (node (node (node (lf 110510650499205) (lf 112163608985616) (lf 110510650499205) (lf 110510650499205)) (node (lf 135801968418983) (lf 111057050353732) (lf 135801968418983) (lf 135801968418983)) (node (lf 136905372803301) (lf 12348751940) (lf 136905372803301) (lf 136905372803301)) (lf 3391803)) (node (node (lf 14161240211) (lf 981896879422521372) (lf 14161240211) (lf 14161240211)) (node (lf 1459221259480481796) (lf 909828288926007304) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880243) (lf 3342701)) (node (node (lf 221199) (lf 963882482926272570) (lf 221199) (lf 221199)) (node (lf 12470512453668770955282) (lf 747678904822841364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615731) (lf 864780749122306076)) (node (node (lf 10994736881380318601250) (lf 1044940126038065160) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 17248788641) (lf 108857557303332) (lf 17248788641) (lf 17248788641)) (lf 3162371) (lf 13691846723)))) (node (node (node (node (lf 1204363) (lf 131955087138928) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 134148203995148) (lf 1466419) (lf 1466419)) (node (lf 1925283) (lf 8560090982201348735014) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 1206973497100812292) (lf 112161863352344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16845856947) (lf 134153237332076) (lf 16845856947) (lf 16845856947)) (node (lf 1639371844329750628) (lf 127550328864836) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227975)) (node (node (lf 3691192343) (lf 131955086458920) (lf 3691192343) (lf 3691192343)) (node (lf 15570903238) (lf 81366276538380) (lf 15570903238) (lf 15570903238)) (lf 16712114405) (lf 3391869)) (node (node (lf 4362346513) (lf 981897981886939214) (lf 4362346513) (lf 4362346513)) (node (lf 103367511432038939215151126) (lf 1044936278552674324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020102025499227553884) (lf 117658683621416))) (node (node (node (lf 4630814725) (lf 702640708586242064) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 12348547108) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443580645) (lf 1098976173398310954) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 13892722831) (lf 138551887888408) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 666607518889443336) (lf 516155) (lf 516155)) (lf 16175194319) (lf 3277139)) (node (node (lf 10330573015638421438472) (lf 918839889179967540) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 129207314800843) (lf 1044926379994693644) (lf 129207314800843) (lf 129207314800843)) (lf 16577781975) (lf 837759150552727568)) (node (node (lf 10773348921001831055364) (lf 1117010369023246422) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 104576584825608357357895706) (lf 1044926379994693668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 909407) (lf 819754099167117364))) (node (node (node (lf 11208417415) (lf 112159850037264) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 6375899178) (lf 1499191) (lf 1499191)) (node (lf 16577781927) (lf 1098979476094484530) (lf 16577781927) (lf 16577781927)) (lf 3326251)) (node (node (lf 3422724115) (lf 8855247889082935050268) (lf 3422724115) (lf 3422724115)) (node (lf 1597507) (lf 9002758780282980319240) (lf 1597507) (lf 1597507)) (lf 140753663541480) (lf 3195235)) (node (node (lf 10477894764999764770828) (lf 8855401024664405458996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 130855776895174) (lf 127550328864780) (lf 130855776895174) (lf 130855776895174)) (lf 136905775456441) (lf 13690757144)) (node (node (lf 1035927981061849222) (lf 9298140915524447191126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16980353243) (lf 111063023042596) (lf 16980353243) (lf 16980353243)) (lf 8658067521) (lf 927843788759089210))) (node (node (node (lf 109960827576454) (lf 927853683088670736) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651925142) (lf 120952655151172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117024664621465828) (lf 108863999901766) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935)) (node (node (lf 15944596496403) (lf 7896134290838605381660) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027664488512300269574) (lf 101164197445640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9224480056519836713138) (lf 3482023)) (node (node (lf 86441664369572614215221262) (lf 1135017070146060352) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16309248211) (lf 8560036929110215540756) (lf 16309248211) (lf 16309248211)) (lf 8255135803) (lf 112160655564828)) (node (node (lf 25841409253391) (lf 1098953083654496264) (lf 25841409253391) (lf 25841409253391)) (node (lf 17181671584) (lf 111057922768932) (lf 17181671584) (lf 17181671584)) (lf 3252619) (lf 119860190535770))))) (node (node (node (node (node (lf 155659) (lf 136352865214584) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 12818137100) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 106994141370981130044981282) (lf 1044956066809085988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 2885787659) (lf 85764591550488) (lf 2885787659) (lf 2885787659)) (node (lf 136902151184567) (lf 134153237332036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925227) (lf 127555697705048) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 10182836929063844724740) (lf 112162266054696) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 113812943986823) (lf 1098953083654275080) (lf 113812943986823) (lf 113812943986823)) (lf 68727597867061) (lf 3342709)) (node (node (lf 1269911) (lf 1117004870659801152) (lf 1269911) (lf 1269911)) (node (lf 16443482261) (lf 1044916484390076436) (lf 16443482261) (lf 16443482261)) (lf 16846315707) (lf 95668450738216))) (node (node (node (lf 7158066364012550996100) (lf 1080977171206242382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 801722103908155412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1876069) (lf 1044936279760633894) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 1140973579) (lf 1080962874132037656) (lf 1140973579) (lf 1140973579)) (node (lf 1532061) (lf 101164196659208) (lf 1532061) (lf 1532061)) (node (lf 7584211051) (lf 134148204101700) (lf 7584211051) (lf 7584211051)) (lf 3244363)) (node (node (lf 12282159239) (lf 1117010363385823272) (lf 12282159239) (lf 12282159239)) (node (lf 15570903176) (lf 1098959680723648524) (lf 15570903176) (lf 15570903176)) (lf 8121147507) (lf 3383707)) (node (node (lf 1335331) (lf 1080983770759037018) (lf 1335331) (lf 1335331)) (node (lf 135254360342678) (lf 9002902902068126203924) (lf 135254360342678) (lf 135254360342678)) (lf 17249050869) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 864770297587499024) (lf 2617319431) (lf 2617319431)) (node (lf 1387172460461703188) (lf 127556167467044) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7047274535) (lf 12348915754) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 13892968591) (lf 136353133035544) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 101164196855816) (lf 1564855) (lf 1564855)) (lf 16040911023) (lf 3277145)) (node (node (lf 10537361555) (lf 112163609280564) (lf 10537361555) (lf 10537361555)) (node (lf 8634058123378647646346) (lf 990889780730806284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528440393817) (lf 927831143100301328)) (node (node (lf 30239321546759) (lf 1135039061183922288) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410684874907) (lf 5905924132) (lf 120410684874907) (lf 120410684874907)) (lf 2105535) (lf 864791194952532022))) (node (node (node (lf 22541129293831) (lf 7896017190651223769104) (lf 22541129293831) (lf 22541129293831)) (node (lf 11437512784544503480342) (lf 1098983324385181746) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66528037642281) (lf 9002956961756329164850) (lf 66528037642281) (lf 66528037642281)) (lf 3277107)) (node (node (lf 10134659219) (lf 112163609083932) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 1098953083654062088) (lf 1630403) (lf 1630403)) (lf 8255332403) (lf 3506535)) (node (node (lf 10805813397) (lf 9298276004821570879540) (lf 10805813397) (lf 10805813397)) (node (lf 22549495886) (lf 747678904554389524) (lf 22549495886) (lf 22549495886)) (lf 1153058410315284712) (lf 131952334995480)) (node (node (lf 57727112224777) (lf 666607518017028104) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738461) (lf 12348915748) (lf 14832738461) (lf 14832738461)) (lf 17249050865) (lf 112163273834560)))) (node (node (node (node (lf 1204357) (lf 117661435715670) (lf 1204357) (lf 1204357)) (node (lf 1581231) (lf 6375899148) (lf 1581231) (lf 1581231)) (node (lf 1876163) (lf 801731996492840998) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 5033517067) (lf 1080949679992307736) (lf 5033517067) (lf 5033517067)) (node (lf 1116998273120780468) (lf 108858899685446) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315742763) (lf 127555697737832) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 10537312389) (lf 13691846696) (lf 10537312389) (lf 10537312389)) (node (lf 118211393151111) (lf 990866690986934280) (lf 118211393151111) (lf 118211393151111)) (lf 13724936101522781798452) (lf 3449251)) (node (node (lf 855771900466610318) (lf 8043744292016778559552) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 134155184259220) (lf 8560090972305744085012) (lf 134155184259220) (lf 134155184259220)) (lf 9298289549712696230074) (lf 105564055535656))) (node (node (node (lf 2483101701) (lf 981902379597906006) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 105013293449236) (lf 133603213631667) (lf 133603213631667)) (node (lf 7047258149) (lf 1098969576328691750) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 5301723147) (lf 1116994970222805016) (lf 5301723147) (lf 5301723147)) (node (lf 2072769) (lf 1098953083653816328) (lf 2072769) (lf 2072769)) (node (lf 7449960527) (lf 1099005860212736104) (lf 7449960527) (lf 7449960527)) (lf 3178833)) (node (node (lf 48929945346069) (lf 918836590242381870) (lf 48929945346069) (lf 48929945346069)) (node (lf 12175328513094792527882) (lf 5905874956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986798647) (lf 95668450910254)) (node (node (lf 417827) (lf 1135043458961997944) (lf 417827) (lf 417827)) (node (lf 189124053770326) (lf 91262283989028) (lf 189124053770326) (lf 189124053770326)) (lf 1056891) (lf 112163273687086))) (node (node (node (lf 79187223900077411688054791) (lf 981863889643962384) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12148170901) (lf 134148203995172) (lf 12148170901) (lf 12148170901)) (node (lf 16040927463) (lf 134148203773994) (lf 16040927463) (lf 16040927463)) (lf 3309863)) (node (node (lf 1140957193) (lf 1117012562409111576) (lf 1140957193) (lf 1140957193)) (node (lf 175930450911294) (lf 74774038741000) (lf 175930450911294) (lf 175930450911294)) (lf 62129856946281) (lf 3539291)) (node (node (lf 14698111115) (lf 963882482523619380) (lf 14698111115) (lf 14698111115)) (node (lf 14765629642) (lf 12348751884) (lf 14765629642) (lf 14765629642)) (lf 70926621024345) (lf 95668450738200)) (node (node (lf 88859811084653856798556166) (lf 9150548944137946316878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810525) (lf 101167015542820) (lf 1810525) (lf 1810525)) (lf 2023663) (lf 112163273752630))) (node (node (node (lf 9740061023700435124228) (lf 9297969740255699828752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107859607) (lf 12819300460) (lf 101717107859607) (lf 101717107859607)) (node (lf 136905372803303) (lf 108863999754308) (lf 136905372803303) (lf 136905372803303)) (lf 3359031)) (node (node (lf 12013723795) (lf 1135017067730141212) (lf 12013723795) (lf 12013723795)) (node (lf 178125514752004) (lf 9002812823478508863496) (lf 178125514752004) (lf 178125514752004)) (lf 16443662547) (lf 3178861)) (node (node (lf 270359) (lf 981896881167351862) (lf 270359) (lf 270359)) (node (lf 50033618214931) (lf 1044916484390027284) (lf 50033618214931) (lf 50033618214931)) (lf 1153058410315186360) (lf 85766403588124)) (node (node (lf 1333122667058069512) (lf 74773166587912) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 778331) (lf 127550328700964) (lf 778331) (lf 778331)) (lf 17249018049) (lf 1116998271643877440)))) (node (node (node (node (lf 1204359) (lf 119860458373187) (lf 1204359) (lf 1204359)) (node (lf 1974465) (lf 12818677772) (lf 1974465) (lf 1974465)) (node (lf 1892547) (lf 1098969576328478758) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 111061010333835) (lf 119852807553048) (lf 111061010333835) (lf 111061010333835)) (node (lf 11585104751532957909018) (lf 1044956066809110620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 137454927306954) (lf 111056580591684) (lf 137454927306954) (lf 137454927306954)) (lf 3342661)) (node (node (lf 1237015) (lf 113263388508200) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1044909887589253128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662517) (lf 3187075)) (node (node (lf 4362346525) (lf 131955087179888) (lf 4362346525) (lf 4362346525)) (node (lf 65426915254355) (lf 891813891221798932) (lf 65426915254355) (lf 65426915254355)) (lf 68727329366109) (lf 13691543592))) (node (node (node (lf 4630618117) (lf 1117024659922944112) (lf 4630618117) (lf 4630618117)) (node (lf 8929061900174174208146) (lf 12818137124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852564549) (lf 1098969576329019430) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 9731956875) (lf 13691846680) (lf 9731956875) (lf 9731956875)) (node (lf 1135012671697354908) (lf 828743704423596040) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 110620845065368920025317422) (lf 3293521)) (node (node (lf 10330573015638421454868) (lf 1135017068938100782) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 129207314784459) (lf 134148203511820) (lf 129207314784459) (lf 129207314784459)) (lf 16712130743) (lf 89619861667856)) (node (node (lf 55528894308389) (lf 1135020369486250062) (lf 55528894308389) (lf 55528894308389)) (node (lf 51133398278219) (lf 891803990382395428) (lf 51133398278219) (lf 51133398278219)) (lf 1007711) (lf 1080959579020197934))) (node (node (node (lf 13355786375) (lf 6641530507245635469328) (lf 13355786375) (lf 13355786375)) (node (lf 16443187381) (lf 12348547114) (lf 16443187381) (lf 16443187381)) (node (lf 16040911047) (lf 990893085037396018) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 87970662170760) (lf 112160655343644) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581217) (lf 747672309497905160) (lf 1581217) (lf 1581217)) (lf 13577380161132323242088) (lf 3318163)) (node (node (lf 15944730714125) (lf 1135019268364009524) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302214671) (lf 5906137100) (lf 5302214671) (lf 5302214671)) (lf 13872528070710259417176) (lf 13423370264)) (node (node (lf 819750800901554310) (lf 9298140911126400680014) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832853197) (lf 1098976173398310948) (lf 14832853197) (lf 14832853197)) (lf 2105473) (lf 1135007172595253302))) (node (node (node (lf 79174032212100) (lf 1080973871396290576) (lf 79174032212100) (lf 79174032212100)) (node (lf 135801968320663) (lf 115461539381316) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506789388489) (lf 127555697705028) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)) (node (node (lf 14161436819) (lf 1080976071224852508) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 945857085945036808) (lf 1630279) (lf 1630279)) (lf 16846315731) (lf 3211631)) (node (node (lf 778267) (lf 981896881435787322) (lf 778267) (lf 778267)) (node (lf 14698602707) (lf 6567788569145960087572) (lf 14698602707) (lf 14698602707)) (lf 8389615723) (lf 109964250284060)) (node (node (lf 10994736874783047434250) (lf 105012488142856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2097372) (lf 108858899480612) (lf 2097372) (lf 2097372)) (lf 3187075) (lf 13691846851)))) (node (node (node (node (lf 1335435) (lf 136353133650040) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 105013292859412) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990851) (lf 801732000385220646) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 1206980094371930122) (lf 864790088797028376) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16845856923) (lf 134148204101727) (lf 16845856923) (lf 16845856923)) (node (lf 1639378441600868458) (lf 7248478276) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260743)) (node (node (lf 5838675991) (lf 136353133035560) (lf 5838675991) (lf 5838675991)) (node (lf 13490503816) (lf 747678904554258444) (lf 13490503816) (lf 13490503816)) (lf 136905641205941) (lf 3416479)) (node (node (lf 10805813393) (lf 1080977173689270350) (lf 10805813393) (lf 10805813393)) (node (lf 103367511432038939215052822) (lf 101165002752020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067245789) (lf 119857706909736))) (node (node (node (lf 10000343173) (lf 783705503086870544) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 12819300388) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376463589) (lf 12348588074) (lf 16376463589) (lf 16376463589)) (lf 3522847)) (node (node (lf 11745222795) (lf 113263388508184) (lf 11745222795) (lf 11745222795)) (node (lf 516151) (lf 9002677715489687502856) (lf 516151) (lf 516151)) (lf 16175194287) (lf 3293523)) (node (node (lf 1946378259) (lf 7600923348458071916596) (lf 1946378259) (lf 1946378259)) (node (lf 120410416439435) (lf 1098969576328445964) (lf 120410416439435) (lf 120410416439435)) (lf 16577781943) (lf 864780748316999696)) (node (node (lf 88255274414891845003001860) (lf 1135024767532761174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510733439179) (lf 91266713174052) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950) (lf 109964250480692))) (node (node (node (lf 13355901063) (lf 1116971880478474256) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 12818677802) (lf 65424633258023) (lf 65424633258023)) (node (lf 15503777959) (lf 97863783186482) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 5570207763) (lf 9150395794262824747036) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 101164196904968) (lf 565315) (lf 565315)) (lf 1990771) (lf 3260771)) (node (node (lf 10478164982626875818004) (lf 8855419039062914973748) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 130855776895118) (lf 7248478220) (lf 130855776895118) (lf 130855776895118)) (lf 141303956283625) (lf 13691805720)) (node (node (lf 8486322024707295297670) (lf 12818571276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810637) (lf 115461069619236) (lf 1810637) (lf 1810637)) (lf 8658034801) (lf 963872585778118714))) (node (node (node (lf 109960827576452) (lf 963882480107700240) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651826838) (lf 127556167467076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080992019110461640) (lf 108864000065606) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425)) (node (node (lf 29139004465171) (lf 8043708243428550230044) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736546106338197510) (lf 1098979473275912200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007157) (lf 3539313)) (node (node (lf 1319067) (lf 927853686309896256) (lf 1319067) (lf 1319067)) (node (lf 8929206034056095482002) (lf 747678909252026388) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599027) (lf 112163273539612)) (node (node (lf 61026049810471) (lf 105013292728332) (lf 61026049810471) (lf 61026049810471)) (node (lf 2097312) (lf 1098989367538040868) (lf 2097312) (lf 2097312)) (lf 3260675) (lf 119860190797914))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113263389204558) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 105015306240012) (lf 11745419407) (lf 11745419407)) (node (lf 1892581) (lf 127550597431332) (lf 1892581) (lf 1892581)) (lf 3408135)) (node (node (lf 5033271307) (lf 864776894657298456) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184565) (lf 134148203995204) (lf 136902151184565) (lf 136902151184565)) (node (lf 7449976939) (lf 12348915800) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 10182836931262867980292) (lf 112162668757032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 127008023060679) (lf 891787498916200456) (lf 127008023060679) (lf 127008023060679)) (lf 68727329300533) (lf 3252619)) (node (node (lf 1269903) (lf 1135019269169315904) (lf 1269903) (lf 1269903)) (node (lf 16376365266) (lf 1098959680723828756) (lf 16376365266) (lf 16376365266)) (lf 16846250203) (lf 98966985670696))) (node (node (node (lf 1089541) (lf 1117005968225271886) (lf 1089541) (lf 1089541)) (node (lf 92487031319405306755432466) (lf 105015709696020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7315726437) (lf 101166210711590) (lf 7315726437) (lf 7315726437)) (lf 3326229)) (node (node (lf 1140973575) (lf 112162400288792) (lf 1140973575) (lf 1140973575)) (node (lf 2072763) (lf 74771354189832) (lf 2072763) (lf 2072763)) (node (lf 7584211047) (lf 1044946171204403274) (lf 7584211047) (lf 7584211047)) (lf 3342667)) (node (node (lf 14429642887) (lf 1117012562409111592) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 91262015537164) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 3408255)) (node (node (lf 303139) (lf 1117012567778066522) (lf 303139) (lf 303139)) (node (lf 135254360244374) (lf 81371108933652) (lf 135254360244374) (lf 135254360244374)) (lf 17249050845) (lf 837765199141748782))) (node (node (node (lf 4764803079) (lf 112159849906192) (lf 4764803079) (lf 4764803079)) (node (lf 1387172460461588500) (lf 12818677796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7986798631) (lf 134152767569962) (lf 7986798631) (lf 7986798631)) (lf 3309861)) (node (node (lf 1187857) (lf 138552156323864) (lf 1187857) (lf 1187857)) (node (lf 1564847) (lf 74771354386440) (lf 1564847) (lf 1564847)) (lf 16040714415) (lf 3391835)) (node (node (lf 10537361547) (lf 1080973873812209716) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478159274122) (lf 97863783038988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528440295513) (lf 1116982327450206224)) (node (node (lf 30239724199943) (lf 1135043459230433400) (lf 30239724199943) (lf 30239724199943)) (node (lf 1126020867820241050) (lf 127550328487972) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2056439) (lf 109963377926198))) (node (node (node (lf 22541129293829) (lf 8043591143241168617488) (lf 22541129293829) (lf 22541129293829)) (node (lf 101717107957927) (lf 12819300420) (lf 101717107957927) (lf 101717107957927)) (node (lf 13282196226605860044900) (lf 1098976173398622258) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309875)) (node (node (lf 10403094675) (lf 963880281889751068) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 828760197098258440) (lf 1663171) (lf 1663171)) (lf 7718199347) (lf 3178857)) (node (node (lf 14832378013) (lf 918839889314185270) (lf 14832378013) (lf 14832378013)) (node (lf 22549217296) (lf 81366679322644) (lf 22549217296) (lf 22549217296)) (lf 9445854497302812360888) (lf 136350381572120)) (node (node (lf 1333088032240467976) (lf 105012487553032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16980353181) (lf 134152767569956) (lf 16980353181) (lf 16980353181)) (lf 2105597) (lf 927847087293972544)))) (node (node (node (node (lf 1335429) (lf 117661435977814) (lf 1335429) (lf 1335429)) (node (lf 1433745) (lf 115461539381260) (lf 1433745) (lf 1433745)) (node (lf 1876131) (lf 101166210170918) (lf 1876131) (lf 1876131)) (lf 3440907)) (node (node (lf 80396297311661228071944203) (lf 1116978477548142616) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 136352328261814) (lf 1098987168514957382) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181262891) (lf 1099005864776204392) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 12147990677) (lf 119860189937704) (lf 12147990677) (lf 12147990677)) (node (lf 8486466157489772093634) (lf 1044909887320686600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104933028083) (lf 3473785)) (node (node (lf 1318945) (lf 113263389507662) (lf 1318945) (lf 1318945)) (node (lf 16376365204) (lf 801722104780570644) (lf 16376365204) (lf 16376365204)) (lf 2072701) (lf 105557613084712))) (node (node (node (lf 4630585349) (lf 1080981569252753494) (lf 4630585349) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 81371108990996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7852630117) (lf 1044926379995103270) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 3154239495) (lf 112163071459352) (lf 3154239495) (lf 3154239495)) (node (lf 1482909) (lf 666607514057605128) (lf 1482909) (lf 1482909)) (lf 7449960495) (lf 3211601)) (node (node (lf 48930482233365) (lf 918839888777314350) (lf 48930482233365) (lf 48930482233365)) (node (lf 12175328519691862294538) (lf 120952453365772) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130803) (lf 100066497421366)) (node (node (lf 1368227) (lf 963883583645859918) (lf 1368227) (lf 1368227)) (node (lf 189121973370904) (lf 801731996492808228) (lf 189121973370904) (lf 189121973370904)) (lf 1056863) (lf 927837191689322542))) (node (node (node (lf 9597689991) (lf 1080943082922508304) (lf 9597689991) (lf 9597689991)) (node (lf 16443154611) (lf 105015709843494) (lf 16443154611) (lf 16443154611)) (node (lf 16577798375) (lf 127550328864810) (lf 16577798375) (lf 16577798375)) (lf 3424553)) (node (node (lf 10035172900632860393480) (lf 1117024657037197336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1441222253865320480) (lf 1098953083654012936) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7584211053) (lf 3244381)) (node (node (lf 14698373275) (lf 981896881033134132) (lf 14698373275) (lf 14698373275)) (node (lf 1802445) (lf 127555697704972) (lf 1802445) (lf 1802445)) (lf 113643749955258445950943320) (lf 100066497314840)) (node (node (lf 88859811120682653817520134) (lf 9298122896727891165262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68725718605853) (lf 97861098684452) (lf 68725718605853) (lf 68725718605853)) (lf 2023615) (lf 927841589735833654))) (node (node (node (lf 9740061028098481635332) (lf 918836588229115920) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 135802102669479) (lf 134153237889140) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506789404873) (lf 111063023042628) (lf 132506789404873) (lf 132506789404873)) (lf 3424567)) (node (node (lf 14161207443) (lf 927853683893977116) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259480481796) (lf 101164197117960) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662515) (lf 3244397)) (node (node (lf 778273) (lf 1080973874214862906) (lf 778273) (lf 778273)) (node (lf 12470512453668972421186) (lf 81371108507668) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1153058410180968632) (lf 783715955829489692)) (node (node (lf 32438747488267) (lf 945830694914506760) (lf 32438747488267) (lf 32438747488267)) (node (lf 778327) (lf 7248314404) (lf 778327) (lf 778327)) (lf 2105585) (lf 1135012670153392192)))) (node (node (node (node (lf 1335431) (lf 119860459233370) (lf 1335431) (lf 1335431)) (node (lf 1974417) (lf 7248535564) (lf 1974417) (lf 1974417)) (node (lf 1892515) (lf 828760199111524390) (lf 1892515) (lf 1892515)) (lf 3260685)) (node (node (lf 15944059559947) (lf 136347495235608) (lf 15944059559947) (lf 15944059559947)) (node (lf 11585104751532957843482) (lf 127550597431391) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68727060930667) (lf 1044946171204288580) (lf 68727060930667) (lf 68727060930667)) (lf 3162439)) (node (node (lf 1677910035) (lf 117661435084840) (lf 1677910035) (lf 1677910035)) (node (lf 8486466157489704943750) (lf 9003056017858387312648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104933028069) (lf 3219847)) (node (node (lf 2214797329) (lf 136353133691000) (lf 2214797329) (lf 2214797329)) (node (lf 48934106587159) (lf 909828289731313684) (lf 48934106587159) (lf 48934106587159)) (lf 14020102025499227619436) (lf 13690757160))) (node (node (node (lf 2483200005) (lf 1135039058432458864) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 6375686180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852564517) (lf 101167015542826) (lf 7852564517) (lf 7852564517)) (lf 3440927)) (node (node (lf 9731956871) (lf 131954818023448) (lf 9731956871) (lf 9731956871)) (node (lf 1564735) (lf 666607516205088776) (lf 1564735) (lf 1564735)) (lf 16175194347) (lf 3342673)) (node (node (lf 10330573011789929414664) (lf 1135019267961356334) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 120410282221707) (lf 801731996492808204) (lf 120410282221707) (lf 120410282221707)) (lf 16577880279) (lf 783715955024183312)) (node (node (lf 10773132748219717271556) (lf 981902380201885782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 104576584825608357357961290) (lf 945847186716147748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 974959) (lf 1116988376039227438))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 16443154581) (lf 12819300394) (lf 16443154581) (lf 16443154581)) (node (lf 16040911015) (lf 1044936280565940274) (lf 16040911015) (lf 16040911015)) (lf 3260715)) (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 2105537) (lf 747672310840082440) (lf 2105537) (lf 2105537)) (lf 16175194345) (lf 3514795)) (node (node (lf 18143888187405) (lf 9150512901047276126260) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644899552838074382) (lf 127550328700940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905775554793) (lf 13690495000)) (node (node (lf 1035927981531652258) (lf 8855419057754612645974) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980353243) (lf 12348588068) (lf 16980353243) (lf 16980353243)) (lf 8658067577) (lf 864793393975787578))) (node (node (node (lf 900799099506311300) (lf 1117002668415320080) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7010591510958326464662) (lf 115455096930372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904835899593) (lf 12348915780) (lf 136904835899593) (lf 136904835899593)) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 1117004868243882012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687883271) (lf 101164197281800) (lf 56630687883271) (lf 56630687883271)) (lf 16846315699) (lf 3285391)) (node (node (lf 778263) (lf 112163609378880) (lf 778263) (lf 778263)) (node (lf 16309215443) (lf 828753600833699860) (lf 16309215443) (lf 16309215443)) (lf 8389615707) (lf 112160655302684)) (node (node (lf 10994736881380117200906) (lf 74774039224328) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1802400) (lf 1098987168514752548) (lf 1802400) (lf 1802400)) (lf 3219847) (lf 113263121031246)))) (node (node (node (node (lf 1597579) (lf 138552156643452) (lf 1597579) (lf 1597579)) (node (lf 32439150206995) (lf 81370236092436) (lf 32439150206995) (lf 32439150206995)) (node (lf 1990819) (lf 9002812839971183280166) (lf 1990819) (lf 1990819)) (lf 3490067)) (node (node (lf 1206980094170578948) (lf 112162266054680) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1126004372998078618) (lf 666607512983797768) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1639378441399517284) (lf 1044956066809086020) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293511)) (node (node (lf 5838659591) (lf 138552156323880) (lf 5838659591) (lf 5838659591)) (node (lf 127556839325832) (lf 801722100888010764) (lf 127556839325832) (lf 127556839325832)) (lf 16712114357) (lf 3506557)) (node (node (lf 1319069) (lf 1135020369217814606) (lf 1319069) (lf 1319069)) (node (lf 135804116164807) (lf 1098979474081218580) (lf 135804116164807) (lf 135804116164807)) (lf 16980599029) (lf 138549404860456))) (node (node (node (lf 9933226117) (lf 810727101253746704) (lf 9933226117) (lf 9933226117)) (node (lf 64324987412501) (lf 12348809252) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892455) (lf 111063023042602) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 13892706443) (lf 117661435084824) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 747672307484622856) (lf 516143) (lf 516143)) (lf 16040943823) (lf 3424599)) (node (node (lf 3959660571) (lf 7896071253637961613364) (lf 3959660571) (lf 3959660571)) (node (lf 8634058124478226456770) (lf 12348375052) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577650871) (lf 109964250185744)) (node (node (lf 10773348927598900822020) (lf 1080983771027472474) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 138003542139091) (lf 1098969576328445988) (lf 138003542139091) (lf 138003542139091)) (lf 2105595) (lf 112162266964020))) (node (node (node (lf 13356032135) (lf 918829991159250960) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 134153237332010) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076870068535266164902) (lf 1098976173398458418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440943)) (node (node (lf 3422740499) (lf 918834390011133980) (lf 3422740499) (lf 3422740499)) (node (lf 581699) (lf 74771354435592) (lf 581699) (lf 581699)) (lf 7852679251) (lf 3309923)) (node (node (lf 10478164982626875817996) (lf 9150566944242804670516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 130855776862350) (lf 1098999263142838284) (lf 130855776862350) (lf 130855776862350)) (lf 141303956283577) (lf 113260637044760)) (node (node (lf 22542605918217) (lf 12818571300) (lf 22542605918217) (lf 22542605918217)) (node (lf 2072797) (lf 12348751908) (lf 2072797) (lf 2072797)) (lf 8658034753) (lf 1116994973108994106))) (node (node (node (lf 1138699) (lf 981896878617214992) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 127550328922180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117020816129425608) (lf 111063023157322) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408193)) (node (node (lf 15944596496389) (lf 8043744272225569259548) (lf 15944596496389) (lf 15944596496389)) (node (lf 12027736550504384708614) (lf 74772696825864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68727597867123) (lf 3178869)) (node (node (lf 1319063) (lf 963882483328925760) (lf 1319063) (lf 1319063)) (node (lf 16443482323) (lf 9002758786880050085908) (lf 16443482323) (lf 16443482323)) (lf 16980599019) (lf 963859940924637212)) (node (node (lf 61026049777679) (lf 81370235961356) (lf 61026049777679) (lf 61026049777679)) (node (lf 876645) (lf 127550328864804) (lf 876645) (lf 876645)) (lf 3285391) (lf 131954818023459))))))
set_option maxRecDepth 524288 in
private def p20194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ec33446018daa1802369c6d50da51ad636a86b48c331b5430c46bd8daa1af2371c6fb0df11aa637d86a88cc31bec33046518df61942225c70d089519ae386866a8d7f1c3435f46e18e3a1c6a363c71d0d8d19ce38e86728db31c9436c46058e4a1812338c7250ce119b6392866c8dbf1bdc38046d18dee1b42362c6f70d891b3e38386ce8d631c1c35846a58e0e1a9230ac7070c2912d638b84b48d871c5c36146af8e2e1aba31cc7150c7117ce38a85f28d731c5435c45bd8e5616f236ec7270b791b6e39485bc8db31c8c2de44b58dea12d2225c6e3089518f6372844a880b1b74202463b8db6101231cc6d9080918de37084048c6b1b7c202417b8c7605ea30fc63902f5183e31e817a8c0f18dc0bd46058c6a05ea071c61f01c5023e307808e809b181c02640078c0a001a300c601000d17f62fe80068bf317e400345f38be6001a14ac2bb05290a5e15d829687730fb41dc439987de0e621cdc3ef07350e761f7839c86af0fc41ab432f85c20cba195c2e106550dce17183729a8b06bc6a24cd385ba334a670c43319c135760cf8cee99e70aec67942ff85be0bfa105c2c704150d1e173834686830b9c1a0433f85ce0cfa13cc2c504f109f6162827c84ff0b1413f429f85860a7a0edc1af03b5075e0d781d683bb06bc0ee422f836208ba119c1b104650df6174837c83ab06bc0ea431585ca0c5213bc2c504ed09ee162827a846f06c411b4231836208c211ac1b104690c5e172831686270b94189430f85ca0c3a188c2e506210d0e1738342868b0b9c1a24d4b85ca3572210c4211a9533661628cd8894306bc2504d73807a351c089462b8e1a18aa0ecc45d03b135c60838d2305e535be06e82f09adb10ec23d8d6b88261482331c2250cc61c546b4c6ff0a15193e386864e8d831b5c360466f8e1a19ba6b3c50b05e6359634987029ac7036c1784d618c4a1c0a6afc05300be0c826aec05f08ba0c5a05ec0c1017a00926adc415003233f21fcc3df07f135666aa84da9aaf065409f815c8c671a243194d55897212dc211470b8e1a1c2a6a9c45308f5354601e80749a9f17042e385aa85e30b7401c81051a460bc26a6c53b060e0e9a45cc8b900d221da6a5c4150032076a32dc48d010a10140fa86e10cf6196a6a4c011003201d26a3c01500e9351602981da9a87116c22b85d2844b06b41124d418dd6182e36a860a9a7f06bc22981d69a7b02a41024d3b8bae14142cc4d39885611aa69bc4c50982108a69ac1ab010a07da699c5ef07f934c65a68131164134be24681ab010a34740fb8d2d8d461842695c5c70b7e15b2694c5d90b310bbe01a82ee99bf10c424682dd0356021401a8cde8d271b5434946258daa1892693c4d909ae174a692c2dd02b2334c6758d238d2a189e33d8626996b117465a4d218b9617242e381d304fe062410542cf8bb60b3a68fc2dd05df10c41774d1d810a339268dc433091a06ac0428ce103ea3466351863e8c43138406d8105044a34343104d178afa178c2e94d158be2342a689c55b0ac6174a688c1310209343e04681f49a1b1c543314d0b83460ff2684c0bb01a9341e61081df17ad3416682843708663292682cbef085e2fc2131c2bd04c5340e2fa868c9a0300bc1774cff85ca0164062831683b306bc02f820903b1197633e857f8e4a19720c5c183031603522bec57f0afa108a264c491099133f60d781d8996b06bc65a4cfb89260d0c19f801d0b06108a67cc43b0ac211ea67bc1410775330e0628cc299eb160c1bd83c699e715ec0a1829499e30b0c2c484b70ba533be1f083f899db0b0c2c585d299d708fc06d8106837b10b40de42ff8892012c17f4b9983be18260dd806d0c8217d638b86088adf17d4642843b190e31cc5cc8b4c8ad715bc2e0856a99d3180c3214ce78b2a127a672c0290ddf033404d45fb8d1e134c2fd86ef0935338e34b868a85d70b7417541b9834e06e2670c1a7006606fa66ec48b09350bce16e82f299b7123424d4cd785de127c32ac68f0c071c1c37745f58c062f7c639803b05ba069c6438425081e101c0dd81e103ca308c57b805303b231040fc848d05e21a2c2fa8b4d0caa02140fa4cd599aa1952301c6470c061a4c5ef8c730076335a2ffc5ff0e0214325cccbdf006632240d38425081e102c16e843d19ba336c66781bf18a62e6411c80e9046a0a4c6208085091a337e0fb86550bea1a2c1794cdd85ba109432386030d260bca66dc1ad084a10ec5ef8c89047a06fa66cc53f025209ea66bc2dd084a0bca350c6a119ab1c543454cd3886a00e41794cd181ba041a667c437048206fa666c53f02520e92311c6f70c45332e04d8363093533262ab855d0ba5331e0ac80a080fb047429481390aaa18b436b871080f701f4004807a8943114c136805b03b5127625083ff09393316072811281cf100423440e581ce03940c64cc3898e0d72659c1b104a232ca34fc6d50d3d330638a86a08d2f17d434b46a38e2a195234cc6990d4532fe16982908d7717fc35d46e988860bf22fbc5f70dd119962ff86648d3317dc34c4cbd8d421c54376464b8e2a192a65dc509075e155265cc123024e009265bc1250242009265ac05f03b50b4615c82d0996703a427782329963099c14641bb834e06ea176c2dd05d932be6578cb1005200b458d4cb1995e2abc0198a9e995f00ac01880371541) (ReplayFast.packedGroup 6 0x1c4c34382d08c8b177c168404983520224024800684971914378849e8117280410d808b087210dc7098a850496299a322c69319a51896209840b08fd0eee17986550935022e5058e2d1b36022a15bc0451c65022e4fe85d10076386c0d489dd141e282415b8a190482022c36b42b785860b14277824b0461022e26f80dd05c617440d482b70c7e191c32286b90c4a1b7c1b8837319a20414285850d075614a408e8577079e05040c885d70aaa01f438880450cf605ec2f9808b077538b616182c5049a3752700c21708f9366e505803b0ba207846cd4d41891a1c020dcc1b919d333a424d4a33858e0b0410c406d80da350423445d19466380471685d09c7b18646724e3b888611a234cc699065917462e885c5058e0b040c584db043138e616382c10316086271bc23b14c138d60428a589c6700bc1798d0300d938c666a82f294fb29f4216842b148129f653e843914890776118822f082600540ee4e1385860b145428e1314c538be042809a9b5b36b42344e2d94a228ca70ec2390511358606d823f0d3a358438646bb81ba137c1b8469d885208fc70e446b8d761a720dec42d08d606f2715c3f1016605ea70ec4e11c3938a6300864694a30b141638d3e949f11e42b24a339466293c11c8a511c4b10e47124e278d260bca665c63f0c8e190c66086190c06332c1964e25807617f40df4e2380aa0c52710c08d091e0cba70fc087013d38762a5850a9c370b0c1628e1981ea13e411b4e179c1a026a70ac1051ac2142a709c4ef04613846042809e9c1f123469a4e0d8c2a190a6f2c03b1bc9382e22883149c13139c07083709c0f13842854e05886e138428587050c9206fa701c2c505820a22527c2c505820a245274e01858a0b1c02981d487370eac1cd42bb857615e436c466d8cda19f26ffc03b1b370bac6cd81ba89e713dc2794dfd8af2166a6fdc3fd1bf306041ae4df7808a00bc0378d0305d937d60a7858b078d37ce2f585689be302d405b80249bdf0f846f6c5eb1a210f8e2f383e29ad335a41684deb827e15e414a4db1834636c26f4c53d04fd379e2f583fc87370474294839a9bcb10e41794de3823614ac13240f382520ea2077c0f301de06326cec199059d0fae1f58d9d028a00926f0c4c7018a0d7a241c6730cfd120624084070905377e1ba83a49bbb18ac0994ddb820206440ae4dcd9b9a05720a2c145021205aa6ecc11d02f5375e10e8cf29bab03a411743c982520e9a19bc337029a0f226e9c0150225372e6e581389ba318c40ae4dcf8b7e170c1e4818706b9373631886769b9718ac3034dc986ea33326e3c03505e6371604d8d938c361a5207ec0fd1b25370e2fb868c9b8318ac34082d09b7f06846994dbd86d60e2a6ddc5ef07e9369619883f707ea05f42df83c8872f19ec0a0857702f60e5c1dc4d83834617c46c14d258bce3492677c19f0bde33ba1f2c19f07ca36926dcc2d102be36de31886848bfb366c17943e78bce0f9a08bc119022e089433285fc828f05140a380249b6b046c09c4db3831a09c41054db18be20fea6d7c61b0de513ce27985d2840712cc101446b88d636b62fb864087f3179c1fc4dab827e057a1f1c3e307f536a62e6820a9b4f04fc2bc82969b4b17bc1fd4da38bb63686168859b1b3f1b8433f4d9d821a05aa6cdc6490d293666168862d0271365e65b827c9b2b162c1e54d93827a0572319c6330e4135fe0298cfc9a17114c67e4953823a04e21f3c19f07ce0fea435c95310d625962f78d7c92c317bc685495f88ba0c52435c95310d6255e1f28943833e0fda46ec18701a921ae4b08d7f0be2179c4b289530b8623744a18d790d0a19ec1ee8d9110d60d8c4ab83f70302257c1ae4d9187ba363e0d083f692bf0c9c198895f1b1b05041e78d8b8aee0eea6c4c19f07c20fda6c3c3e9069d36161988cc29b070f741fd4d81829e162c1e44d7f92a635f61ee83f49af70c041af85cd074d35e60ca8d778bc20b426bac1a107f935a630e86848dfb1a1c37e4d678be61a2a6a2c3cd07e934f60d083fa9a4b06841fc4d11833e0fea316c62d0d09343e109807a9a0312cc1024cfb88a6351267bc6bb0d2133ae35c8d6899cf15dc1dc4cd78d2618d2667c04f00a20632663c6010c691b6e0bd86da973312ec1af472b886a359a394c3cd071d1c9e25d84da8e4b0c041d34723825214fc666837704fe03d411a471d81ea13e411a471b8b3210bc2cd465b8356196a38bc2dd19ad18860d686208e2b00b45cc407d875601f2386c02b1a211c1e0188cc68e0310bc67346fb857e34f2167c2b9059d1be616e8d008def00e469246f5891e343a374c3ed19ed1b9616f86e88daf00dc66741bd834e06f236ac2e719f51b2e01c8cea836f069c0db4203857e080a0f9c1ab03e507de0d581f683eb06ac0fa42f985be0be2132c2bd04c9073e0d481ce839b06a40e64205857e0812100c2bf04010cb6170832c84c30af413041f1835607c20dfc1a7037d089e0d68226859b0ae416642cb85720b2a344c03905d90dc6171837085f70b7c17d42fd85be0bf21b7c2e306dd0eee1f683ba876f0fb41db460f8d12183a343c6890d0d19e634486788ca71a24329417b8dae05ea071c6d701c518c636b86308d571b5c355467b8dae1b2a30ec6d70c3918b636b862c800f19ec00346498cf6192230dc67b0c35183633d860c8cd3)) (q (ReplayFast.packedGroup 6 0x33f279ec1e115a506f622281e103793cee7528c1495c713842864ad195c607845684f3995ee2f7c0ef8c2298270a3c1248ecc899313240f181e5175913265e381df18250d661ac84c89e6f00e43954f3588623412799c13f1b713cc62948eac8fef0d4c3fb4f2f885a3832796c4391bfd3cae2f084d49e53178426a86fd1aed3c9e0bf818901a90e6629483989e4b0b9418e4f2381ea0e2a790c57702820f3c1dc4f1f8332065444743db87b616aa6eec0611bb9073e02581ce9b830eac6e04f1d87a636c278dc17f07f5215e0cc819110ad3b3e1518ece8a9f1b642c8854e9d7f3afc1fe434987ba0d22736c3d91cd93c6607583869e2f1c7412883889e2b123438b4e5f89c2397a76fc0331dbd3b160768ec49e27367c38e838a9e23115418b4f0f96de08fc5e94f0d89de08ca5c7c23d171d3ab62ef8eac8c1300b43044eaf8bbe3aba785c455061d3b6e7738eda9b8304746e04f0389de3c0a719c4311c653c2614f82b49e0f12441a14f0585d20e1a781cee507153ad61748eb49e0304a4772827e8c6715dc1e781410c651b0636086849dff17340948eff01e60b9469b81af036209fa77fc4c1098a17341748ee51a6e06bc13f4efd8b861734527444d889a11f277dc19505a118ce0ae86331a753be609f8e2a9def0aec33e4ef584f609e40928cfc845b17242e6822d1de33bc413f4ef386ee0e92778c185053d3bbe1b5839a9ddb06bc0d882788e330aec2bc87190b313bae226847a9b9b37ac09f8dcc897f130c25f4ee98d0219ac1224dc1833204046e04ee785d20b941d04ee583620ba427c84229dc733341474ee180ba09fa0a1c57b02860ee276fc43303753b7627c838a9db732e41d34ed986ee0e8276bc57702821664319815c9dab04746cc431f85ea0c7a769c19100f93b4629582ba9d9b04a413f4ec98b8617342b24b8d971a3b247668c089d9f08dc12c4ecd847e09045e84ecb82fa0f1a131c11b04c50e76294839c9d932e345b64ec78bb63662762c0f103193b0e21d8b049d8304a413e41c98892072275fc17f074d3af60bf83fc853303c414c46c78d8e19fa706c0331c5e38340dd4ab3820204ca0b6cab3157a08ec576413b806e06ea09bc13b02da04da5a3c23d168d3aee1208e249d73016c0ed4d998332366275bc23f16cd3ad61bc80249d67053c14f4eb180be33f2336c5df033219b2757c1991d5b0b44668855485330a6411a4eab8016004c03c4ea98a56046c36d469f847e2eba326c64d0d3e0bfa753c3ab12a534460b48d108cdb378c33682d0814303a4119409d8a561552000c0a10002027266bccd719a5392e18c80551c95340e68186f8844f138406d822686e70dcc1794ea581b639da0dcc43303711c5e21887169d0b066c742443f811610fa284c42f0a11188611f86209d4710c41754ea1806606ea74fc03505e538ae15f8e2a8bfb00ec2fe4e9d87ba0fda74dc195059d0bbe16e82ee8deb06ac37a46d7834e1b5a74cc42b0df13a5e0428e95891a07d2749c43505e53a461de8344879314fc1e44e8f889a113c2e942638a56098a746c18502fe05aa745c491068d3a2602c818c9d0f02cc25983569d0b0b2c32e86fa971b3a14634824117193a1611e823b17513a0e2e881e114d510fe21f8a0a9d0313cc11a4135833204d23b1c7610ec6108a73fc1950336066441d44bf897e108a6d2c3d51b4939f62f185649cf7147c2b54dab832a36aa73cc0ab015a184404d4e7789c2089273ac3931c1139ce27785209ce3095465f4d19834e1b5c68c86f49cdf0b4c1454e6d86fa0e2a178c03905e61a2c68680db044a378c1784e6b885a00ec2fd4e698d160baa6e1c69705fd37066e081349a73370c69c45098b2a1422733ccd705dd350616e8d410caa0bba732c4df0a15398e0638e2e8e2b011438a4e618d2a186c71745fb8bf60bca6d6cdad0375397e07082269cbb0d4c17e4e5b9b5e33926c9cd9305e5396601e805300f1395e074823484a313bc07482510469395634a861b013d394e7088d931a3d0bf6025844905f91a962fc86798d4a33e2024c4e10c4e10d416e823f0d96036c286850b032205042728227044a0f3c1dc811b0d921b3433786790c1e378c0248da68bff17fc3484e5188320df2502ca050d29367e2778234816313f407c838a815b02b405885f28b2f367c2cb4df783be37da727c0b304051b0e361868c9b4317841664d3d9b3e1662375c6eb0d260baa69ac0eb06f9257e109829091bb176c2bb8da0877710c41dd44e589ca15e4113446980be257a1b9cdc308d10bde0be88dc839b17ac69e41c980960732026c639010a06ac3518d3503ea0b8c35c85f306e60dc408f80af03920bdc679867300992ace559823d047e2aba559cab304822b0a726c2931c1d332e043848b1995392e22883128c47188c30b46bd8d7a199a724c5e90aca391e2e684da9c8b152c1d64e43810e026a67cc08709160cb2507c26704652816313810481e714fc079463580260d0a2fec033005a2a9a21fca07087e0e0c507443f887200ec2fe8a09142a139c21c803b05ba17440d48a0505e61a3c3498603091a126c0dd86350996078421f8cf91425390621c803b037d27f65008a0b0116281c4fe823b1c4938fe1128d0d0c7d386e16786050cf936e60ca8db89c27038427383729b3704c40374cd18d0e1c4a4eec5df0aa6) (q (ReplayFast.packedGroup 6 0x170c1f883ed06ee160c6a6830703121a222c1c41308220fc41f683ef13920df4181801b068a0d6a261c3f107da0fbc0bf81811a9a272418184c306bd0dde20983dd1d3a05fc1c78d4d1a690c2e04786530b060f741fa83f70b82170c0bf82e907e20fb41f789a113361fec1bb83a706ba0c2c29b468986be26c232fc3f107da26c2329c1810c7b0fdc306c3dd0b070fb44c945378666108a1d4c189075114066658ce08897053c6ca43d18b06161c21143ad89760d7205dc0bb06bd0cae2278537084507ce1078eb081c7135407184d307e20cac26a80e314f210a40f9436f87e20fbc7b689cc86cf1ad41b340e39506135421480e286570d9435986c506550bee2f484da82f317ac7be408f811e05e450683dd011e0fc417d83670d6e186c52180331c5e296a195c3ef1c890bee0478a8302f2135421e80cd13da031c03d8a4308ee0bec6708239197e29a217dca43019a27b418c8a710066031c204842507e20fbc31f8ccb0d2e1ae453982fb06de010453b8e9105f3002c03a4179811e135453d832b14fe2a0c50683ad1506165421283f1093e100417c817906cd0be61f883ef018e03344f6807b063229c417c83d10d9e1a6a1d6c6f10da60f42195c08f09aa29ec54183f109a60d940bcc6b30da20f42047c4d5084a023c071c17901c507ce34483f109a60d920bcc3ef0a960bac36183ac81c70fc4175868d0d5e0d942698a90811f135438789f10d2a1ac4324808f13ee27a401d865313de0e0436b89e4811f1a3435783f113f60d9c1b280cd1406109404780651bfd023e34a86490dae1a2c212802f0d221b1436f86950c1a112c38b806f03be1924047823d1c81023e32f81790b76081433a83ef0d2e0fc417d8649034e330419584250dc61a8c16e85b502ea05dc14a850101c6001c047848d03e514062dd85b90e2218f4280444b884a112c38bc0691bfd112e38583ef0d2e0fc417d802f0c9218342dd85b900de077c2258501834e109416e8e410a0218e424b85b90b5e0fbc65d45018806140438b49f1884a1be44fb89e90076347a358c6910da21ac44fb83d113e11ac634886d1084a27ec1e886b1019a28424fdca491f2e033450b470f89aa27ec21283f107de1c3c020805505d61a2c34886970d721b4417d836f07a22a24545838113fd1c3e2128e690d720dbc3878d5113ff27ec38783f113fe287c669868d0d5e0d9450184cb0d4628dc74b81f904320b4c51f49ff93f6102c6f286950c92288c50d89fe94471b5c51549ff9bca1a5432486d713fd286e67086d7047208f451280f5046a0a4c66f8a2293f71c3c5248de50d161a54324869713f6354436b8a2e93f70fc41f7804100aa0bec546470f818e109435846e385e633dc1b746b187e20d9c344c6b105d50dbe26f83ed07de0dba1e8c3ed07a1194e1f683ef09be194c68f43d18b2a0f42329ccf706dd0cae1f883ed09160caa26aca871f3228c41f883ef1f3a2a4c344868b0d2a1a4434686970c921b1435783af075a0d9409884d51532134c54e44d593f616ec2dc85af07de118418c8551151e1c4c38782ff0ca61b8c50d8a4d09aa07ac76f4f9d95263e6451883f107de1a24348868d0d8a1abc1d783670262031c03d89fa9f333e645434f9b8bde1c9a7cbc3f11f2d3e665268f9913f60fc46f2868d0d5e0d9c0668a1a9f3300f452683f11bca1a2c34686970d5e0d9c063807507e20fbc020805505f62a3a7cbcde50d620d9a6fcc2391c49139e0ef8f2c856f077c15b422589ce0892197c48b065d117616285350ba501f60cb806900f9017e02f845c971737e41fb4b6b88e611b42114b4596d6090411e8b8a965f2cbc11e8b4488bb1174189453b8a760e9a5b5cb6b047e2f3a7cac411081211fa278c4f509e2174a7c9c45303b53e460c88193108d3e3e45a887300d224327c6c3690d631ac434744e989d613a42e94f8b88f2136a7c4c109021a02f2680c0b31a013e1e25981c30df53e16298852f08453e0e17a8de09f0314a41d585549eff0f7c1fa4f7d8a6615927bdc3010e4a3de60c4835e873b04741d5839c9eef11c423b857c9eeb178c2d54f73963608fc5944eb79d6e2f027b8c50f1cf93dbe29983a69edb17ac1fa445988b2174a7b5c1af041536a66d4827e80b301641884f6983360b427b3c05500ed3d96249833e9ec716fc2e385689ec311cc236857c9c53114418c847c836f069c0ef80451c5206da7a2c4391e89215e0cb88569de714dc7794ed98a6e3b627afc02f1d253d762f58d749d8314fc7604eb188ba3ac21cbc3ed072d39e60408e789b670b1c6d941178236045a7adc65505d5398673082f29eb3003400a80789eaf193c3404f5589220cfa780cf0119993d4e007801700f104e609c862d8c5a0b2a7a0c0531e813d460c283c69b87370c3454ed388ca3b4a7a7cca303c230b2684c1a11a113d2e088803e987f122c2468c3e98632f9457d81df184d2c3e5878ad703c22b22570cd1b15c12c5668e8d2d1d2d2b6656c8c31180e077c58a4ad99e962b340f08ad89e9707947a540b98172035259dcb3103be2cea555c1df18512a8e55181e115553d3659881e3164d3d2e5de81e3180d195e36f8656995b10b46564f499e922b1479ecf3d15f13d267a38bb103c62f8a7a3c1e503be30927a2c4310856301a7a1c42d086610e46504f4188ae33f279fc4570412) (ReplayFast.packedGroup 6 0xba412384fd069a0e1a123cc0317be0ba43de841d081a0b4c3f2824701f20e242d485211bde1dd40808754848f091c3c9866b08961a0439f8da11b7e200a387cf2505b61e4c0f281df0f921e4c6178d5b16b6313c0fc844b0e1d1f2620684150e63380439f844b80d21d521a6c3dd0fe90ca6011801102250b6e79287bd083a008c17382e916162c2456482db0f9208cc575823d04760874589892315710b6e5648af7087223fc79287bd05ce0b6c575823d04762c4c55c87f5070a0d3216dcf2505ca0ba407987f905ce2c245858b070e62107401182db04ce08d456b82930096112c1b682f30d161a5c2f9832905f9248e22583b5070a2c3247fc02f00762b223d6c4ab09521eb4420880a80df340c03741cf8892073a416c47906351f96173834b0fc91ff617282e710591f6613781da88970b9c17487d908961ff247ecf4d03ca2cea087c41d081a0ba41c4810f070d01f62ee846500f923ee5978b5e821f043c29048c98a663b9a420c4c705ca0b9c0628360905b12ec1ad427b850a14d4162827b04f2049479f85d290570034005816302a11fee11482908297052c04a43c381260d1a1c6c3c307190b8e5a282e28fc70c1c29f8f008f4317342e1856c8f1f3d0c7a28bef084e2fb22dac5ed0b691db609183a48ebb0bbc01a8dc4893b3d6c24e47178a6a09fa388c25302251c3e01a80850136184430d86a30d2a07d41ffc3ff05e51c2601c8d708ddf3d7403a46e389763c42369c0e31ef91b4629f8ecc8d9f34e474c42e385c62fc2361c589053d1ade1e08f648d6b02ac1f886810d0a18ac30e817b02661ace0aa80ce8d6308f471246679a1a06a427080db0c7217cc0e58e768cbf0e3c748838a8ca7137c06e8e148c7b081c67e4623857a046c307460d8bb605041e78db8845714e413e827f04560a422dcc1e30aa916d614285af8a6a15b2117c433045d165e3f287e30049160e3ae87590049140629482bb0e123e02112c46503d503860708224887f10fc50042e3968a317c11d8ba2845f00cc28041f78822102423d41c7882e103c23d41b787923ac476041578a6a09ea026c2c10ba227840d48a410b0608e415782b114b2282c5408e35006612346708d1b0c7e191c0fe86a31a1a07dc2cb8a85009a299c1298a2901b639dc12e81c7038618043b6878f0f42055c16585931ded01362cb8a851482282c2c182391502338431f843314b212340198e350ba206a416182c514c638641178a7505c6137c0db804c8b2f160c12a8a668b07380c533422f81ae0b0c1628e19045e093453a80dd145114de2198ce91dbd130e06d8e771c4e199a24fc48d093d0f5e0d580850be50ea6311810485f3004c17c436f9b8a1be219dc033087205de37c86950c361bba0b7c8411086087441f414d82fe34ca071c51b0a22108a047c17707e20fb4071808f07ba26c2047c3f102ee0fb468a898b011e13f42da816f0b5e0fd42f585ef0bce274c4e884c313a9038e0718375029a34540bb808f09fa16d41f8816f0b5e0fbc4c489cf07a60fd41b785ef0986272a0a6c5e707ae0fd2071c0e302fa0f4c1e385bf07e905260a6814882ef05dc6d2860d0be2179c2f783ef06760ea44dc897f137a023c27e85b502de16bc261c5830b2e19121d4c33b02ee369430685eb07de26ea19dc177067618320bbc3ed07de16e44d083a907de18342f783ed0b72275c2f8898d0b06023c0bb843b152e1194491417787de0fb4415882d0c1a05dc2e186531d3a0f742618537171516e630683ed060614544c94583811e13f42dc816f0b5e134c2c1451587ba0d3a1d4c60d07520fb41f785eb13b10ea630683ed0bd60c0c4d341778c1a17c42f385eb0cbe0ea41f783ed13b226344ed808f09fa16e40b785af119218f40bb84610aa21c4c34382ce82ef0fbc1f689db011e05bc0bb85151b12256447f8d9d064a04046ee86808c7b0fbc1f689a08753183432f808f09da170c2e083a906020e940bf863c8cbf023c276860d0b7e0f4c1e3817d07ed0ea61d4835e8c1b0fd430683d30d6118361fa83fd02fe06046bd83d30c1916ee2288e228b070b4426accd10aa10c2e3768cda811f0c2c2c1808f06160cee2e083d31bbe05fc1fb43038b8617047bd41758342038e1e983f6811f345418580e309aa16ec1f8817502de16bc1f7808f13120f4c34483f51286273c2f788fb13960b443428f290c6216540ae80f9071d023e32f830b011e0fbc6d283d31e0a0fd41fb8dcf02fa060419d8cf506be203421183031321197e18585c30b070f4c1fa414982920092185c5830616194c1ee83868ca70fbc1f689b68b070fc41f686530cbe26c4329865f06160e841f685828cbf0c2c1d2817f1d39194e18585c107fa05fc1d183f507da0f7432f85838602264a1bbcdb705a10c2e1f683ef0b060c2c34489da861734541f783ed0b06263407184d50b7605bc32985ef13ae0c2c2ca8f288617160c18586530bd617bc047837701c61ac423d8a948d630fbc1f683dd136d194e1f683ef1afa26da2c1c30b011e0ddc2c1830107e20fb432989d50d13179c7bf465387e20c2c26a808f01c60ddc2c1830107da362447e8d15131616ec0ba816f13620f746be85eb0bde0e3c4e989d101f2191479486850b2a37422c1c5831a66379c23d831a8b070fc41f6817f03020e9c2e085cd1afa1a221bbc4c307fa)))) (q (q (ReplayFast.packedGroup 6 0x1bbe40180ff0386085c3e881af0cb63d24069800f002e1eec20f81b10042103c37787d307fa362423285e7022614845c648058b8235d2401c0ff03f206c420b8ef50b8235d413bc40f035e06c41968417001e005c03a8f4908f6053413b47fd835e13262648ad1158104e60cc81388ff320cc76387e88fef0b4c14447f58da20a3a3f2c03505d91ef659c81e1169d1c5e0d881af0e2d1eae20587aa8f73176c6fe432988620ca213dc5ed04f50f6e2c083da8f6f3d1c79e47b58bbe37023d9c5eb1af91ec62978f70817b00440fc80ff017901261f680488f5f0af475447ad9cda0e3a3d5c4131e051ea61e78ed6822f06b408b47a78bbe02723d2c3ab023a372a3d1c7d7027e1dca3c2c23d1c091dbe1e78dda8e9b19f42bf8685057e02a40cd86fb04be05ea39bc5db1ed23a6c39941fd83fa1b62396c1fb0c091ca613f87888cb7085c20784170cb51bf61f78dd88cb73d7423d4601835e0b4c7a4459b8bd23e2a296c1e117c90c2e79586fd1b41056e0cd8d7681ff0c2c0d780ff0b86082c0c08e9d02b50c2e6be815a859f06bc159c8fd15462a8212ec1af04472ce459581df154908860c4820a82b703fc107874101fe06bc0ad8819097a082c0c08d3282b703fc0ad8363100d056e06284c71ed503fe07f87b91b0e1eaa07fc7bd0b1e056c15187a70af21dbc09f8d150f52176c07f8195099617bc74d86850cfa19fc31886710dc20a5c6a28dab1b46072e38d830b1d2d056e3dc876f1a2a056a07fc0ff03960acc3b741cb81fe0ac43d181cb02021d320e5cd150f5206543da85e105a219f433880ff054e1e9c09f8221052a15c40e542219a2a1ea43d181950f6a178416886850c6203fc0d881af1aae08741e687a50bce072c2e38f1b04fd072e68a87a9032a1ed42f082d10d0a18c46ab83cd01fe1eb42f385aa81ff34543dc87bd0ede03fc0adc7a302b61ecc0a782b482b734543d48141079e1f343a640ff8f721ef43b787ad0f6a0a8c3d3815b04a61d3468a87a9032a0b3c340870b0bc206c40d780ff0f4a1b4414187b10f6e00643c240ff9a2a1ea40ca82cf0cfa19c46d38deb0af204fc33f86e10d0a18c4340866f0bc21cb40d282210446046c12e80ff0e52057c2cd871b010a3a5c32d86590a5a18040e582648e5334543d485e1079a0f3c3d587b31b4a1ebc1f884a906c60aec39b852b039a1eda12ecd150f52065416786850c621ca46ab415b9a2a1ea40ca82cf0cfa19c46f5813f0d0a18c4340862b0bc20ae439681b1034a06bc12c80f91aae056c1e787ab0f6636943d7874d07e212a415d852304f21e94110811b04ba04cc0bd8bb1005a39e23dec9570f551eb63d687bd0fca0abc3b747e58f5a1ee427e8d150f521f943d986a18d4216623f2c7b50f5a1ef43dc814f0f4e15e468a87a9032a178415c87ab1b4a147c3d787b707e212a43f287a50a561b6433e82ce8fcb34543d482b9036206bc36887b10a521b6433e8e9a8f7b1ee427e8d150f52107c0d8840f035e1e8c29085eb1bde1dbc3de867d0cfe19c437085990f66053c1e987a707f637ac10e817f0e2e1e922ccc3cf0b311ef668a87a91b3a1d323d6c7ad0b5216941fd47ad9a2a068410c43e7832e01a4099414f829e0f9a3c9c4c104151df61a6856b0a6a0a223a1c0111ec2349a39fc4c71e0d18ee00885190b8e3ddc73e4573802217a423c8d588aa7176c69e82cc883b00442c2858916d50f9e0d8858b053d0f2e0ca81930e790d8673f82ca869b17a452742e98572050470d42e78a6a09f2037c02f00dd0b962ba85730c75043e28184ff19ad03ce2958552816311947564023833235da00fcb67170208f45c3401988ca3e02008c0b10032007c00c802300220ba41c3838904ae044a00fcdef07ce043a00cc019069a1ef43be83dd1039006620e873f07be008c00c801f00221e4c07983dd03220b9477385cd05ce0ba41d1818906c206142e383cb057a05fc2e088c9103a205c405882107da05042eb85771a6635d440d87430f5a02ac75447cd9bb636dc6ce47c98ac20c6a3becf5d0ef91ef61d580230032007c008879387ba160a1cbc2b9072e1dd23bec2e51a920c723bac6851d351cfe1ee83e10ef903ce17282e901e60f743e647318a6a15a2390c195028205722ccc5770bb61662350c7210d0e3a6a241ccd51bc910860c98dcc883b0f74407440d890637aa196c53504f10ca61a98e9f0d4233e2185c6a3061502c619684210e6202c420e840d05d20ca41c483df0a423d746a4442188421cc6159873105d20f841c34731883a10346f7852088430ba4011801102260e2a1ffcc53047a3222196c421047238941728bf305ce2fe41a984210e62031c5968035010e026c308861b19821a541ff832c8e633524058442198e60ba412a841584a60e2a123c02d086633a40dd40b19e4a02c421082470e7e10347928415048e1cc43c9473f8e7e1e4c3aacc2f03be2ffa39fc7930e1f07940f18bb8848f3c943c98247161d0b6e01a82819c623a5a123c2e716120b945838f25081a105416d40b19e4a0b9417480f30ff2091c387828105061f943aa8805033204742ef852905a21a04315870b026a02c42a9470f9e4a1e4c17282e718fe31ec79c8d5b10821fda16dc47d0ffa1fda123cf25048e2bfc5f582db0f25112e1c585a907110b6e0f287c91935091e792870f05b6) (q (ReplayFast.packedGroup 6 0x4421141339ee62cd2057c4f5077e0df203bc7070b2a185c30d86df0de614342018700803302bc00c825b00ee09543fb40778032096c05782d3051e006412d80af00ee0abc3fb4077815e01dc0d88021035e003c09981fd04ee1c445ba42778a8200840d7800f04ee1c445b24277804206bc007878500661c4458e41fd815e01dc01081af001e1c445bf4133803201dc0d881af051607f45df8c1f167a30d460a813305de30b20fec54100ee06c40d781fd175e389460c41fd80ee06bc27081fd164e2ef4217850b0e061a4c1778bb283fb00dc3c24019803202bc03b81fd04ed0a2e0d881af05162efc11d8c1e851706c40d782410d3d09de07f80af0fee1c5c0bf82d303f217ac6ba8d33043109766f7811283fb15040d881af0472200c1298255082e09dc0fe825d175d006605782d300ee0a2c00c82911ce208e41298276851701dc05782d3052239c411c8253082d0066057801905a61fb4167867d0ce21a140d781b10fa61b4441883ef01fe0afc145803305221d9c11c82b1055e0a8c08e819919c220e43c087df0c8e04fc6d3861902f602a4717428b815e0064169807705160a42167cda1059620d40cd82170e8d0a2e0d781b1175e08e4129825504bb2d945df80db09c210bc3314019815e0b4c03b81af00321f1414585df059a08e412982550d02105c13b864f03fa07a40f38bbf0a961c3a00cc0af05a601dc07f81f9002e003c00c82190996097411c825304aa01d420b82cf04ef06c40d78b27166e2c7413b8b3c882f06c40d78bbd183a2df461a827781b609dc36b42cf835e0b3c5d68bbf157e12342178d1d1b5e126a167c1b1035e10cc670863f0c8634343018cdb181a3cec5b9427789c238fa12eccbf015d07ee11d8b728033085c0d781b10da202bc169807701fe0a4415882a3059e177c16686810cfa193c385857f1a020064684806103d611944178765034b04741d581388033209441180190ebd02be03b81af176201dc0d881af034a07ec05741a580ee031c0d78b39184e069420b40af84ee02bc03b841f0362103c0d787d304ba085415482ad0fa2071c3dd852108ca306c11e8c8e84bb03fc39c80af0fa601dc0fc841f0362103c0d787c50432066c16585df182e2ce46138e850d0207f42db84a30e1608e411e8c290aa2148423085e509b507f621980330f76338415882af05520a8c32386430faa1dc43e287c30c32180c74d867d0ce2369c73180ff03f211fc10c40af83fa06bc0d8832d00ee03fc0fc8bb1181e2ce46138433015e031c12e87bb19c20aa432182190c0611fe2658cda84bb01dc0d781b1065a07f405780c7047209720d2c1af0c361a541778c20815f06bc59c8c0f010a2ec40198c270362305c39780ff034a1ce410b8213082e1f443e286110c3218542558da10d46191c33e8e0f19c215fc10f8205015e17e220bc1af176200cc7178c0e83fb01dc0d881af176207ee60b8c0f1672309c019843302660bcc61041338d161a5435186491c1e087467040778dde0a8c099821701fe070c377807703f603fc15f81b1035e0ac415782a90faa1f843c1874910ae1fbc368813f01520b2c41986fd0d0907ee158876880ef04cc10a813300ee1bbc0fd84790bd2136c28f8efc83f71bbc099821701fe0abc0e182bf036206bc0fd87c50ee61cf43d187530fda1b441e580a900d21fa41f787a483f703fc0e186ef0266085c15782bf036206bc39b8e7f0d0a07ec3e987670e8e1f7c3c086d1015204fc37e883083f71bbc0998217055e1cdc340870b0cfa176c0d881af03f61b440fe874b09c61dfa0fec5db03fa17bc23f41fd8ce203fc15f841f081e106c20b87630ea20fbc294857903fa369a23fc5db08fe138e08e83ab0a52138a23fcd7d101907ee07f800f002e01d409981c3035e0a3c7a484d91afa1f2a099c6ef01fe07e415882af05520a8c10c81fb1eba09540d881af051e1b441678133106e1da4419883908ca06641d58f308267071c04781af03621b4416785db059a1a0433e862b0e1611fc29185b104fe045479380610a0214a43b0877f0ff206642a281330a8e2d840ac85528a0319c407f82bf0fbe1e0478f813f0e5a369a23fc5db08fe1d944178835023a0eac271c5b91b3111fe07f84ab05761f7c3ee80190ea10b3e07f87eb0fde1f5c3a987ed0fd212ac2ee846507de14020fdc0ff03f21bbc15482190cb603fc0fc86ef0552086415182af056208e473d808f01fe070c15f81b1059e1cbc3a787c50faa1dc43e187d10fa635e42f08195027e12ac2328c57169e310c5f1867d010a07ec01982bb0c0a138c08b42cf81fe07e40d88417100a3bd203bc40f082e01dc23e86ef047203fc0fc81af1ea61bc47a4860115b21ff416784d304a6095410c8085195e031c04d861b0c321a543238ce117da30246698b6c80ef1bbc11c840f082e132c03b86f108fe1f1c401c1b1035e0a0c19647c781fe070c3e34077802e003c10b80768de31e3c0d78ad90ffa0b3c0428cdb0de21bcc30c86930c9233946708e9f158d1bbe07f81f90dde0b4c401881d043217bc1488ebd0e2d2076377881b85a6205e7ae82908b3712ec2cd480f88f20c92401c7f70ddf200c07f81c30dde0972405cb9b03c22da212ec7390f7606c40108017035e003c3a7807500d230c412e8add15ce2b1411d81b3156a044c0a98e5315dd) (ReplayFast.packedGroup 6 0x12dc25c83cb0bf11fbe0e081d70fdb17446a145739c92145c2b943159d62114477083148f8f17a426b855b08390e362e984f1071a1f1a198c3310da11fae2df85c909b518ce26d828b897218ca036c42900d903560d080d4812b061404a828a887f10fc4fe46eb888a1baa3f4c2c5051600940c680f104fd16ae66785aa8fcf177c79947cb921a1f2c49847e180762caa375c42b0dd51eee01c8b1a8247048c3dd47df98422f5c0f08c748f7b1ef459547dd923e242448e8891122e160e2eb85828fb70b0c0c647d98a323dd23ebc5c11c8d03be01280e581ca03bc1c547d584fa1fec13f47d39f1a3a7a1b9c03b088a07841b947d184da0a3a036c1e300d91f3e1278e728dd71bac233469998260a4215bc439056d123e184802486a7309c63e8c81011b123c04683530d3239723e6c24900bd1f2e0e189688f8f124c2c647c58cce1a2a02fc6d100be0f223e1c1290a7e08a413f40af815e0e2a3dfc49503f91eee1bc83a28b0b16242c286188e8f114c27c87468f4b17742aa476b886a10e479a8c0a853f0a7c2c2876a8f4710ec27485208f3f13a4278838a8f3b17342e185688f37114429d476f99e21dba085c10b00491e6672f86bd1c111e562c2829e8f1b171c3c6479184a60a323c6c4950a711e2e2c58eb28c6712dc0718efc8b4f040431945a18b42169a3c4c5390ba51e1e5f38bcd047e2da23c1c27d04fe1e0612482908eff3b243d083cb05111d7e5f2875f17391df66a181da8ee709bc2e9477197b20d4c5ed40f781ee00923b7c58503f91dae2c481fc88b30b1c22c8cfe8b4f169c2e947699a622a9229cc53d0a7207f23b2c52b11511d8e0fc80ff098a13040718ec88ec3124c2e9475f847631623a8c5590abe174a3a6c4f70b191d2622d87d88e8f076c0a3828b0319178e2e385bf0acd16ae095818c89e703a4279437388560dca036c045088a01b2167c5e3059e16aa3a2cf5705950dc667583708e83038c083473d9c5e0f5c30844f389e608ca39dc0850e05113626b844c8e73124c1a345618ac20954737441d858610742e943a980620ea4721473796562f840ac8b688e6b085c240442388460352399c0bd041513e602d8057031903d607a84f9141d05de01781768e5f08fc75246cb8d96348c749472d807a3312394c195156514ce299856c86ef2f7c562813116d10c4e0ca83771aad041e280856880bb017418940d981b20554083471789a6336a388c0f91b791c1e0298d0a8e0733840198e168d37104c205847c8893112431c46799cba0d4c33c869a8e030b4c14746fd881611ea369c4350da51bce68582111aa51bc60048dd28ddf357c0ed46a78c4e1a9a369c23f1ac511ae228831687270e4c289846b1c111a7e10b807a822700f4089466388a611f2326c1590e11179672883468ae30784796451d8ac239c2289c39305fd141e1c98dc2843b138410e43f199a600e450242038156080a1c6c3c107190fbe7418a3c87cb3c3c1208b8e8797147428981fc86633ac41e4421d886a16542ff8d1e801f0064007414f89563ca2007c14f0f0e003c15782b105521dac3cf878d1d361a1433d879506960c9c1988d8d0f39053e00c83f1029e0f943ca41b196562d4c11e8b40829f00641f884cb0796003c1a882150c9a1cd43b5819b05961a1433e867f0cf619c437081b10f16053c153879d0f3e18342cc8d8d079e23742838cf9197a33720d8c19b01fe02a400c876b04720afc0d881af052604fc15a85e5043a1e24368879b07de05ec08a827f1a9e0fa43ca43db84822e2210ec13f043a375c14a85710b560fa41ed88128cb714cc2b4464382821dba2d4c3dd071d160e1d58ed4881f0f3c30043cb87960fc607f81f91a2a08621e5c3cb0032003c2f4872708f21e421e5c0190472107c20785210b520d3c3ca425f8bd637ea00bc18107f9003e12f83cb07e2259400e8021002e003c68a859687e30fc43f543cb8c8608e412f841f0042103c00783cb103236241ee8d7d0f66179c2908113071d0f2e67783cb0c8625942f78021002e007400785830d120fd440f83cd07a61f340a088128c87196c15882af0d3e190c331469f8552360c3df43f19b06206212fc3f10e8a1d0412f8d870e91097e07f84ab0bb2360c0d88d891afa3a7439985bf02fa097c14f873a87e303fc255808f06c6201c6c388290bb20fc46c187e687e33da433e8d8710520fc43d9882687e306c40d78d7d1d3a17042df817d02fe09fc14f87cf1da21f6a1e5c0190ed5097e09f80ff01660fc40d881af07961cf416886850cfa38ac2bf82bb022a0814291825f04fe1ce20e7c11b023a073a331c0190e69190e15180ff057e06c40d780190c9a190c3c5876b0f32066c2ed8737027e15e41f884b30d0a19f471586d9022a148c3a687288cb700643c3464d80321e32321c0190f3d017602e8e888c3311dc23881fc8c2f11e43be461581860092300c14119ce1b1c74d429d853a0ad22fcc5cd0b86159a2dcc3d307f605fc6ef41cf8c9a073a2bec02b1b35116622a84588023004436940e38022038a1e8c01107a10cae008832a829300440a4454b80223e220a3c011028d14060088f8489c700446cb44bf80222daa23fc011097d108e0088df087d700441f54417802234da201c0111aa90efe0088d16859f00442be428b802232da13bc01119710096008802483fb))) (q (ReplayFast.packedGroup 6 0x250c1c5823106d6076428b8993133218044724151829201ec0f38291055e0a3c151820f01a603447ac8eab0fa235fc0c6841302a23724454450b83ce1e021c6cca11c4a301a194ce8d04fd079e0a48f5d00f507665ff8cab16b608bc6534149829207643e48e70829307640f3829105120f240a488c91bce37bc4e5817d11521a2405784191e11079e0ec81e706520f24147432983ce07647b7822b82fe379a0f3c329071a13640f381490a161c1c1fe817f04a60a3c11588c911511a7626d87271e0d142e108832983ce08e40a481d9071a07dc10c8de105f20ca41a1874911fa0a741b1876086530be441941e786521a240f3432988f239220f3cde70302063c7b68def0bd61a740a488c90506150411c82f903b2018410c81f91bc20c6c230847708e2156c67d89b707a6094c454838b041613741b584a310721b8c6bb8f290d023cd432781e7134238943958bfd166a0ca45fb41e78ea2142c37f87050c9619244f681e7176607245f44751989a3264616808d19251d263a48e2517f230045f9832916591d265f58c9516aa08bc64e46e390e20d8c4be40bd817a1e4a34ec1d9105a07640a4825311920be410c8de1106d195e5a1823d16b113b6652823d18b90b365b18b471665052640b81d91eba0a3c1e482cd1eba0524068821703b235d46c785c306be0c6c0fb8806859b3d7406980d1042e0764129831b0dfa03943d64149902e0abc7ae828f03b20f240a483cd1b1d05261248f5d05620a3c068807300e2034c10b8061069613b44dc87dd012a06340a48d750baa170413f81c10cae0b3447188af1da62612166c2cd0d02193c11281eb1e3e27044e384d311b9195e4dd897f101a3d5c112451792fe22bc1d5898489db018400c87dc83cf079c0f684d310690e360ec831a853b26cc4d783ab117907660ec8def071a076432b829d04aa0a242af8319060e3334276869d0dc61df428b8eff0ea11b8e12a800f056a157c3b180110b121d4234ec00f06321a7214ec65704aa0a2402a838d1192003c0ec855f06321b8c10c89e50ea21df414e8813056a348436180e28dc71b8c26d469d8c66086232bc65703b20c644e4465783b20c647648e49050632d41c682190bcf082c261c1811bcd107e34e86571d2d0fce60584d318110e367ae81d886cf0e3459841d983b236441b3438d89a62cca1b3c1d91aea179c2e0820f1d62363c6c4807301a60344063831913c20a4411c828f00aa0184738825304921a643c18121071622a41e9836b0826107c18b87e906a201fc3c787dd10820d9c5e38c0917da301c5dd8b6d17a2123416e89a10f8a0bca1b3c9ed06ce191a0ecc9e10632015403a8d5104320a4411c828f04b639c4157824905620a8c4f4874904da0764103851513de1e3c013838f07a60e2c415836b031a20e41f9838d1986216c4208b6d18122f442618bec93df38940fc838f07a60e2c415836b031a20e41f9838d198627bc420885b90b60d8c48a49ef9946325c6258d19174127b64cd81be93d3092436889e5041606246f48cfe93cb131c78849e19a6605fc148828f063209241088eb10fae09fa0b1c16702c606323c6c5cd0f19270e2038d6a9373270c4c188c3034a26e222fc4b908bd276e647823d18ad16be2f585ae93b30a4414489d78bd6159629a856493ab3adc5e547db97362f8c11d8c568cbf124419f423187160e3c32f83bd1ca103c678684ef01db03c407687db0461274e24883448ec3230c4dc83ab138507361ea81cc892312443b049b79e0e26da09bc101026d27467a080ba939f245448d836310b51df62cf898c822711743be40eb81d6044a4e6c0e91e45272e4648d890225272676485eb0ad6263422e8288933700ec4cd4789858a1e224dbc6d50ba5269e758831a88131044204847c8a7b3b743d643338a7a14fc29c8333062d268671287bb806a1eea4cdc033006e2c8a4c6c5c70b7e159241cc83911e9262e67182fc9083210448246fd88261bf24c4c47f06bd250e486899708ca2652491c0351cc1241647a846511ed23fe48e88910756245a47ec84711020eac43e48c9801a351a454c38f07160f4c1be4841907211944e38985081e270241cc9c51306103c4df481f8916126a38bcc3904762e1220ec5e90839109e213871685d30654174481d8632207a365c0390d95036601880d88fdb10cc24f40f38bbe03ca3d5c0351ca5106620c87aa8d6b13dc40e45bb863216ea334c1c10fd9130e11f84c2809319a402443ed832e1ad21cbc3cf072d0dbe017836e85d30fb417447e38fc60f2232ac65519b520de41984190f5920d65fd8bf5011a2f223dfc217001e1efa0dcc1b917ad20ce1a5834707b30f641a748319122242448e891711aa1ed4482482990522512417c259056920a64cc899711ca22d44c985a78322169a35ece130d7a038208bc4e1022d209e0098cfc89c73bb4271444b854e1c74225482589e20e92411c5d70a0a1542410c27707491efe20187be815f02bc1c7481f8e0e3b042dd481d853608c240cc3091d6a3332409c29b04923a02387ceb10e1d1d567588f488e1f2c3c3878754901b177c166480787a60cfa3bfc4b709721dfa296c52d184d126e2188f5b0935200e63b8e2517c91ff62e889eb03be28f23fdcd0715dd048e0918ed9004a0ce40fe47f997be32140f28af68bf32f7c7128c728797) (q (ReplayFast.packedGroup 6 0x8e47128a3c8587084c1614393872638945ef8bd916562ec45ee85070fc90e4e6398c51184231b41c98c708587083c3838077058608e40638257049a0d3c1c086b088133aac20483468d63185c40186b11c4a0bac34586970d721cec5db8bb9176a39d45d7473b97ba2f7c2898bd88d632f5c5a5873b18790b0e06980d111ce0b0c3968169069d0b0e16282c31c0601346ea8a6f147a1ac453048e7870a0d3a444c0d106be170c6ba47bb93361eea443c21300ed10362068e9a829f053c07f45b987a60dd42dc83fb0b8e3b2a113c23f044d11564ca887306c6263a137c26f03ad0c2e10b87610a2e0a74254830a86b311541ac482192f223a44d2860d13551e8647588e707562222036c02b00d91e7e2d885508ee717444fc871514951dae5138a3d1d7629ba3b2c23905690cbe043832e8497123412543e587ca31ac605823b1755185e3b58d048bff08243b9424b885e092a2f2c9b112fa103c4da446b88d2082c0628f0a878b10d42ff433381260f142f241118e0e044204ac095042a185c14841218a521d9204ac253042a01dc192831d08f211d426c84d7042a0a3c162879f04b60b9c230807704220e2c00782490662025409081e70a460df400a846b06660d441c5837d01ae08e426587a11122242448e88ff1d5d1e8665783650d5a1abc686868d05da1df473b866c812b1e3404a437980360de44104121858a174c05781210f410c1600480150609216e73f8886908331e411e8c5090270aac1578290819f066c6b480ce8eab11ac18e47418eaa3a7a2ebc5010ada11c43a0409181222622253c5bf094d14ce2f585328a9f175c2a74049807201223a3c1af0e8d199e11f8666821f0b74087444b8562112a1cbc195072d129e2e48812894b12942538638860b0c1405f4837810a384469681f4906b043408480248eab00d472a43218eaa0c82418c31b064a01546a8482d99fe352c105482b938a0d8c4da46e38dc6260a412c20704fd205e5508a9f04822ab23f4c36b081d0e8e1d083a30b823af229ec9cd0a791f760b28161199d192e435894d0756227a0e4c6a30c961bd462481c918211f46135829b0ba502fe05f835e8f470e1c3d1837c8f932c1411e8ae88f8b2ba43c28b048f473c641c741dd84ce07723d0c9cd04fd1e0658b81df186518560f281e115b5025604a827e817f02fc30a477d95d230640ef8bce8edb2b540f08b008ea303344f34749936226fc1b1887e8d831b041ce466d97e22c140ef8c2c8cab2b3c60481e3177d18d668a80768467343c03b40ed81da08ca2fccde1196a0312196ccfb196a0c6a188c4ef06590c3e18783110b9f104431a409583123d2c04a4583891a091a27bc03507750fce24683ba846b10c432a8e9e8307062404a408d97b22f0c5d8808d17b5055e63a8aef03ca2f5a0a4c157046a08441f98127042a060c4b282170d1205221f9c5e90f4234ac22e87ee85cf08447584237846e38643b6423592ca055c1928f491219060e1928157830611b42f78217001e084426b83fd02fe0b9c67e8d3f002a14d422e81571be6107427b824f04690b9e0c185ef07fa05fc173821108f2085c3d983f2877b1e6c0fe832b1049091e2198ce9037d06e657e82411569060e2f783fd030605fc6ae83f509ae085410884cb0d120f741e985cf0f4617e43788d0b105206e41de8830837311bc23a8217001e132c7608ef303fa06e42428583048d17e634485ef0b9e0fd41e983dd1aba08444148111042e17bc1fa83dd042a173c26b83fd03061e7c34487a307a605f46ae800f099620a423a846f03fa12142fc8583106117e6414846f07163b041bc8233042a085c007882908ea07f436182b48b9f17bc1fa83dd0d12085410882170b9e049c758831d0291173e11c85ef07ea0f743368ec10996173c2fc466d842a08e42f783f507ba0ff40bf821109961d243368475037119b645a87cb12d2265c33689768e9308e42fc8ef30b9f173c47f41499f1e05220dcc217001e132c23781fd090a160c0dc470598a22f5c11e8c7887e73e3c3e58ad2877b160c618848d0dfd091e1f983bd0936091c5eb41b99006126c0dc4177886205da37fcbc3181e077c56e46f79186211c1b188bc8173068405c4601954a2d3c0f28b2a88b3352c22c879281870d7c0618d0a8b9f30c43fd85831c4a12345e145839862126c3fd453b9d1e07f2062c4c7018a082a285c53904f113e62158431191913ce21d847a82233ac418e410b8222042a23fc3e9071d0fce6488be5048208f45ce80a118b10ef65628afd047a090457384f315690e365558be686cf13e4685435b996a3ae47b7434d8bd21172093c1b703aa3ac40eb81270a7508c623f835a83cf0e2c1de838e80ef01dc1628289051e147c03b82c5051e08c40638077058a0a2411c81e68463173c163807b069a08620f3c04d1c4a079c21a8a4a83cf01347128a01124628d200fc01f13aa08ec1208c3a83b31eb41184151869e0d2c1e0873880ef079c7388076829326644cb88b512ee160c4c8407783ce0a4412981e70522142c158828f0472052403d82170902031c030878f02a21b4428a81d90fba250c4dc838d0c0201dc1f98bd116da2fb437b836680ef38947a78b5700ee2e82300cc9f1c4a30120ecc14903ce0a44285828f04720ac40a886d1055e01ec7ac8eab07a60f3428a82170902) (ReplayFast.packedGroup 6 0xc7424043e3832a19121ecc3ab0da50f160a5807487870f1474943a1885e14346b282ee85bf0b7c2244205895608121c9c5ad0f3d0de666f87ab084238ba0bbc08502ed0dce1278d9e86a7052410c434783320b421a2c00d06f1015e02b863c8673172c2534333803a01ea195c3271b190c36019824681230d14048833e861706440c9819510890c0e0cc862d0e510c0628d84770ad5039e07385e10bb62712073c9830bb2261a04dc241194500a604d80291751026e5b88ba31e5a079455e8635173d00a60148b9e808319042fb80e680530c045d5809b157a2dc45928b87086601040668d1d1c1a00a43084301970e2eac0fc809b157a2c5459241dd8546257a020c09b1a5e2af2014c6a30526021404d8abd005212340ef870316fe08e422981dd005a3ac4020821f174a0b7c1eb42c384720a42073c42d09a6039c29b409b96e2007404d82c306a22e8c21c803b174a378438382f313162dfa161cba31c962e9421c803b05e61a2c34a868f0d2e186c3018bab05862dfc17e8bab174610e45928b8705b3336c1b1819c85872e8c01d843905e61a2c351870703f22e1c74b8b24856f078c796405988d2031402c846a850b16543f6427b86a63112137c5e90ad108ce2e88a3d13d629f438a41f595fa08f457341c7864a052e443814a833b00cc717414b829600740ce8b4f16a22ce45a584d3038d06760a5801d018e09bc0fa8233033909be0638085188630f4622842b09a61f4a11bcb4f09a62d42119cc7709a631d20fac4f91b8d06763c7819d169e2ce45a581c786e62caa0cecdc70fbe31d45eb8f2f1879060e269852c82e7064477c414b841e3ac400e831a8083000c02081f503f233f209dc5c70b8219a4137412b8bda0a143984071802e2392028c41308220f8c1fd83d50b19013e0c1878d04f900de0a48480805b2f54016803b18bd00b65ea803718d200b460f81e1088a10b46d6803700e231a2025c0cd056d00de0168c1f006e2bb45ea81df02e500de62f8037007a00740168c1f17aa29946f2868b0d2e012c62d8c6718c2354472e82fd05fe144c03b88c9009e014463183510722319416c83330319012e00e83191ecd00de01b804b15da007404dc31900f5012e62f802d183e2f545c88df70262319a01bc02d183e31840258bd5172200dc57681df0136191c305857d18cd026e5ea8c6b086604aa01bcb91013631ac6308bd50866085c2658037005a307c62f82f30d161a5c72e82fd18c60d4424d82f9090a079c1a3409b8136317a095c13b1721026e5ea8b91005a307c09581df15da007404d8c6a825700dc21c82f30d2a192409d409b97aa2e4401b843905e61a2c3518c5b05a62d240a58218805b00b46358bd518be379434586a302962d22035ccd51d2d00b60168c6900d601c62698c6a80d7316c0168c6918d62d245ea8c3b091a18d429b81e515d900b65a4870715da00b4635823917aa33843238693025500b6035802d18b501ae63581f9162a30ea016c02d17aa31ac219806b05a6086461d84cb1cb6336a016c1af041e342c633802d00d7021461d402d802a010400480c717aa00b404d86130bea01c4035819d02621bc45c841739e5a317a0a5c1f91d2e30ea095c12b0862317a095ce9f18bd048e21884d3093903c676d8379091d03be103874681db168c2ce84e90a75039610b807b029103260b980c902bd02ee25f898c802f02ec00b4095842e0252069c3851b6103460cc83ab0a52277200bc3010606005c1af40bb860201ce2e185cd1d7d01c600e8422804b1d54192401d803a0c641198025003a0c6472585bb061a01e401e8027042e12042a08e290876109434d8f5901a603440638ecf01da01c417986950d22186c36f807317ce2f345b4823f1c0d01ce712801f1c5e2c841208b5280e32f5c63c878518a1009600e820f103900760698de7018e084c03b801d190e2d346398431006a3a7c34a861b1c5e310200ec217017611ec22786fd01a2071c4c48d2501a6083c383821300ee1204038807303ee00742308d7507ee171440380e506fe35b41d0823901de0094762839281df0a7410980c700fe03bc18540e581a2034c00e821709021bf40fb81c700e601c410980771a4a02ec23d8d891aea16fc2e2844f13120fdc4038461018e0394012807f01e103be09187708177034c10b848100e201cc0e380d1087635d42e280ef003a085c0fb821300ee15bc23080d3087620140688d2507ee35d42e180bb100e17142df8d890dfa031c03f801b01e3052c078829d11520c2c3b8872d0472048e7128703169503c61e483a3074e08dc1c081850d6102be21c8e6081273bb413c84ef03f900761a5888907b21024038801d01e20b0c06980d1042e048c04981f707860d1c0c6801b0256085c0fb86fd1b0e1eb421d851d1ada093c6a9850a8127048c44483d9003a10244ab80f10586034c068847708e20cac00d83390126038c2d5847f0a7a02bc14f827b00ee20ba195c0d311120f642048071003a01cc07880d11d161ce40128cc901c9048e44483d9081201c400e807302460caa00ec41b003a0d1a204c2170811048e23b847102450cae1a782c306560dfc2d4432b842e07dc0e382c307420cac21d838a8d63096478445078f3a3baa078c2c301a6034416080770a0e0b0403b804d058a28f4513876b1c4a03c471b4507809a))))) (q (q (q (ReplayFast.packedGroup 6 0x345400081dd0ef2238c73f85df11160b4434086850cde19ec1ca85ef1a6636ec0be817f079a009c1e480730746237c1b58263043616e4479831b028611d41b386c311c1009e1dc80171c960c24000885911de02ac47181dd1116177c1db80cf072a39fc16886810cde19f415c87770ef6235403b80751062009c1ed88df196a046c6f18263038a1f7c04b846b01b60bb40418d6687b708440db43b98002238c0ee85df076e0e54699817f1cfe0b44340864f0a822354192846103d607040a4828f0a7e1e0a1dbc0011116216403488d4872b000400b83b8800307742a0821711ea222c6ba8d250be223e400088e2868f084c47141dd91ee077447288d51a66068c47184791116085c42c81970ef2166c477821111b20f6c47c85db05a219f42bf8f8711be16bc03b880e83bb23dc44588f51a2a238c15c85e1033223541a386810d0a19f4315864f0cf63d7442c806911ca0ee400b8f6d11e20f344a983df07a623e447985770432330c062832703820edc0f5839509a21112038c21511c5000647288d5033223dc6bb86850cf61a04385867d0572176426587770ef624140388f810932125c478801711de12a41b188590296363c1e683d311e615dc22285250a4e14ac31b88df0c363334000838106d6050c3b481dd11c101c647b84cb120a176468a88e30332008c794868109521c2c4778f8100e223c226ac9991326103c47244cd842e003c14542c5870e0b143d144bf8ace178c29a87ee896b0b4c12487f486a706f41e8835288970a9c128844a882f10ec15b847c8807085c0078402811f07e407f841680c7023c03144a7811e1b6a24ec08f0a9d124604787188577023c15d448f811e181a23fc08f0c3d05ee047817a88d7023c3024469811e183a227c08f0b79112604786dc888b023c36c44418b4a167c0de443f99162f8411e8c54886b10ec16081fc8847123441b41ad8b7217042df81ac82d7067c0b544218bd6196a20dc2ab04310fc6658820905190fbe5778f2d158909be34d852f04dd0f6e23c87b10ae50f0e0de858105e10efe2ef84d507c50ef63c383bd005200b611d802c877b08f41ed4295827e0a521dcc85911de0d8c47a4007800e1f72076c00701d903be00380ee8753001c2ff43a1800e1f421b3c00707790d4e00389d282c7001c0b1430b800e1242178c0070cbd044e003811285c3001c2d0405d800e017216dc0070e850b1e0038e80858b001c27842c1800e13a215bc0071d1d0a5e0038d26851b001c6894233800e0efa0f1c007199106f600385d2831b001c0c641ad9bbe0dd47a841a9833236d20c5c5c70edd060e59a8aad03be2cf20afc195115d030e25d8de1018505562188e310de902be21882da81170dfc1fb40878af2368a037c3cf0aee05040ca86850cfe18c433d86e10e42057c6c583b91a7603741d4404d87923ac43e1404585c2021c352402b8616215c42d40078056001c02289f3058201dc5354045809a011403780350116221c51984cb030615c42e8408b80de001c02685d113ce07840ff89f480df011400382c100ee278a022ca3d00560fbc796804c800f0134017802b0ba20b141608007011610fc50089fd14262864503823d037a28242a08790800f0114063804d005629f40d6800703150116026802b14fa06b403080af000f17440f18445008a00bc16e81a9058a0b040aa8a47146a38cc0428e990d9e01bc3a086950a82001c07d828d04a628720d6c5d109ce29120c5c0610465055615b85d0815f0b1c16083528097085c0a4847900f500ae02680af087200ec015804b02aa06b43fe81bb0c8e1a4c0c582ef009a10fc50c8f5f13c507fe21c803b0376191c34982ee835b0b1c160801d04310556162815483170134057804b1e5a17440ef8a33003a27d2025c04d015e10e401585d1042e062c50a8a5d010a012c3a089f51c4a054c11c8d72831700ac0578e2d009a0b140c5848d14a6389411e8a570ac2297a0c5c04d099602bc01d83ba82ab094c3fb40af815e01345008035058e0b0400e82190996060a057c04d14021d4401a8a35015e38bc21a8d92815f0b145258561147900ae02682c50f7600ac2b080af1466132c53683f314ad00ae02687bb0056007451984cb02aa060e51a83f3148d055602687bb02aa0fcc5108ebb14bd055654d8ebb145900ae30b804d0f760b14160802b0ffa05543fb828f047209242a087730e5638942708a3882ab00ac3fe89fd03060132015c9fd009a055401581839c0608e4712875082ab052471c402b8c2e013416287f7047209243b9802b1c4a291a015cf2d143a277c4f3802b147102be00e818a815b29441b3409d803a1f7c3de809d0856031c0c187d2813b00743de80c717c61f7c01a80af1885025e4058b7681133ac44e8404380a639640a58d50805710bc270802b0786334c79b85930b221a2c34a868d0c4e010a031c03905ba138406d83a105de0fc438485930b221a2c348819102aa343436f872f044e381c08d8da70a5619d433b86730cde05ec36e82650102121c33340438d961b4c0c88d0d044e04fc39784e101b606b401c82dd0e1a018c14b848d0c72010c20d84410f5d010e02180890be5018e29582bd0236036c0d6803905ba19d433b86730cde1c2c0bd86dd05e202740568441099a121c0ff84b4800f025c03180068837188c389809c8813) (ReplayFast.packedGroup 6 0x19ec30681411b160ba404c811f0089071e1e68d8900021a244638d15115e04147ae8f9111ba0772085c1051eba071a082c8c51b12000445a8689118e019c46187591a2a22bc74d86810d0a1afc33d81f503b622f400b88bf020a0fd41fb85bf0b8605f40c0830506ba0d7c19382f51b1a23041e3836b0732042c232889082171a2446388af1d361a1433d83271b1a230446288bf0a521a0438580670eb20efc41184fd0216079a082c8b51b12000468a81f503b622f400b88bf108e1a2446388af1d361a1433d863102be0f341e988c101ce03ec30681411b162374390836d0a0a026467c86a7020907d66c480010d12231c68a88af1d36031c6c7806f03bb0f4c46041db86a2071e03386f6822b36240004067842a22d408a8067115d045645a81c70eb204520e3c1c708f222d20e3c8af00ce22d20e2c4d315f106be298846d08bd069e25e84b90976209c783418d85160d320a6c0490da505165668f2d160504f66c8807a80f30f1403c412987c20512019cbdf025232142168c41169a00cc643848d0bf631ca094cc730252132c6438b4d006a0fcc620412982522bdc2b78e2918f6321c2188bdf1bca1a2c34a868f0d2e186c301813d041a1c1c61182fd169a0b64620413d82522bdc00e821903f2321c5a680af188104a65ef8b4d18e60534620405b80b6342c25081f9025204f40b2ce25187a31dc68d8b4a821723f4325876106c6042c19e829c82c307d456241298942016c6858129027b2cac5e181f917ca3a5c32c869305de2f5a094c05b025210ec11586f282531284229805b03b609c41de813d035e06140bf8d0b025209d41048239036a08340b0816504720b8478485bf07f905961fc8f09056a16fc3c582c482c31c146f2868f0c06054c41a816900fe10fc3a082cd16a60a1459f413d80b6114c0ed8271094204467968840821f05840b2818c8117177c2aa87130d0e3da2026cde707fa175468a8d89011613f474e8d330d1206b400b8391000203ec0e286e3009a069a045c08b060e34cc0a584f30649022e04583a281f722bc46386a11181039e45788c7081e2302026c3e30cfe1b842a0804d079e07742cc404d835a264c00b8749035a26fc1f186810e16363c1e6804d0aa60e4c2328918809b363c1e681ad1326052c1f186850c621a04337867d0bbe15040c8850501ce253c0ae8d57027a25d410f80b90099039e0d683911a2a1a2407381c5137e0f8c340866f0cfa06440a980fb04020dac10f81290a7e043c2f2872509a9043e0d688110722345434481c507c619f415c819109520d8c43f81c70b22125c22285450a4e150c0878c9b18e6083c39a81110d31071e2548f29132611840e3421f937e2054408850309fe141415c896d1326098c2958017136212a4222859109ca15d4794866508c61012100c1ad137e141415c8d150d12039c1c88ccd12da264c131852b002e26c42548445057616443cc8ee3190507761c88d150d12039c0d681c509fa0f8c342867b0c623c843888720838b26144e38e9b0d0a19fc318867b0dc2270432183cf0e423c842cc857701f6137c38d8370835b0f4c0d641c38b7e0fea0dec1bd05360b1a0dcc99311ca0f3c4cc404180823b7a050c24d0141019e03388c4834f20ac441415592ca1ecc24041158bd218ca06bc34b000100be5c98b9d01ae2ad40178b6881af2da406b84d31736132c712815516ee2e0c5b48de50d1e180c34586970472069c06b84d31736007400784310996123408a87ed0876163c7148d6d172a155c2ae8e5d05be2e5c26e830b0c3201ea0aacb691c4a00ec00e800f00ca114c38381f91706055408a8b9709e6062e2ae80ce81af035c590414d810a0cea06bcb9d006a0eec2468b8280cb08247a0402f972600bc5c1814d173900be5c98439005e0b745908b83173a02140ff8d1f1c4a0dbc34580650d460f5c70780d70526087c1b98b88829b389408ac02916d22e4c01d83bd0436379434a868f0c36180c3f6859506f22c8206fc4411385036e0e186fb0b6e0992067c557061610d204bc4e1047e3cda03ac1b91589000e06684331d42182432380031c79019e033807399de0002033c211113601cc10b82111136211c0cd82c90c8a19f42bf86850cf61a04385866f0c9e177c04b8075115604fc2308217108e066c322867d0ce215fc340870b0c9e22442ef82b90eb61d5c054846b022a019c0e188a7019e148c2d8827f04360a52067c461042e211c0cd86450cfa19c4340870b0bbe15446dd83cd0fce0c4c04c86211bd61a244634067815207ac0f486fb0402019c03285b70b6612bc25881ef0aa20a5421b84e101be331a04bc89b03823ac40618d01117901d62308217108e02a42a08891099601d4453828f0a56070c613855104c207ac0f48201047a019c2c140758bde085c007846f08ea062c2a0814d0faa173429c8dbb092a1a241e98327118e36344604073842e211c0cd85410592191433e857f112217bc26d87d70e4e128c45e86fb1f0e0704453814d0f0501c61e98dba804f01a40c886810d0a18ac30e817b0d660f9a000c1dd000223c446a8027042e216444583ab00d2065c4a9862b0d0219140384027800223c40ee80270756222a013c1dd11aa23d400088f1004e216403e888a804f23d40ee800111e214a42a088d5120a1e943898687068e008c445400191ca)) (q (ReplayFast.packedGroup 6 0x1efa07ecec104921b4207bce4f017224c2077c0771a11039e17786f91549033e57d8aef022a2a92064cd61181502be2d78535001237ca04cc931131e25dc4c88999132602cc1cb409384a632fa031c55b05a61f1c16d82b480a314742e484d709f6023c082404d847e018a01bce250f8900367618e25159d0026004801d00990026007804d001a00dc004843b00a63bac0fb80c9069d003601b800d00971454029400d815e00340048037030a1e6c279400d88c213f400480930132147421d80371aa602bc76080330076033c12b802f0262012c00680fd00a200fc13b80f1063a0c241cf80f680971d2c3a9876700961d3a067c0fd0a420ad477981850f2902be28e803b006600dc00480af026200bc12b8d6c815f02640498009087603f401b84fd015e233c44788d1116635e433f86e10b3223343c588ad01e60f341a78044815f147401980990126002421d80fd006e354c27e8461015e177406785510e261a1c40685150a2d033e2918279024102be44688cb015e22c204cc03700120aa46b64093809a00dc4ab805280a3013c026c04d006e0024204404f8026002c03c404d806e002422884f2809714ac1df403789b235f4006851d02920c6410b8061001e136426b82c1001210ec01b8231008a08540198cef1b76012c01580d711fa0a7428b82cb070a0ae41f6812d005d012e6dd837f074500de006851d042e135c0a4831905f234cc0c0835f002b01c41a0400d80121474073400980121474025400980121474109800f0066003400a8053008a00ec09880d3005d00562ae85570a3a0264185834a801b1474004821305420b542ae843b066611f420b803700a23e3a004c0091eba0862004c5570a3a10ec00a800d0012198c110827c801b023c104831080130054238804d0a3a155c004809300a6003413c8cd900ae08241ae8024801b08342ae843b0aae07e407f847102be013428e84ef049e186404781bd053204a4006801b1e2e0ad4027816701dd024e238834b009b07e407f85570aba147421d80cf06160824049401583f203fc28e8165002a161402640158a3a083c0fc80ff0876005417c8e2900a637840a8804d852a078a00ac43b0aae07e407f816508e2057c2ae820d009a08247c9835b03c60b0400a83d106fa061a0c5cac916222b8455441879f2611c475c80570a3e04d415a8163071101360b2851d03f203fc23880e3052a03143c98181009a20b418e41658876113433185e682bf143c0478232815f14a41df4091830e06040e183c680772bbc5528ac51c4a00ec0578afb01221a5430d868b0d721a8c347843102be2b7407c860309fa38bc7088cdb093e383c0c985d905261ea41288ae70706384c57a415f805e011408081158f562b72048c2ef154900de01b8afb08762bbc0488af31d46207c34584cb0d2e11f4331845115a639745784091815e1fc42ab855d061610ec28880e308a20adc04883c11ed902be0578115069d02be57d831d08a22bbc1a58aa502be163c177868f0c0610c456283ef15ba389400c80af19b608e40fc84cb1ada0d640c5415f85de1a3c3018431093e2b7208ac34b15de2a9401a8afb08620bcc345869708762b147968019006e11342ae8033019e1144229837f15e22b4c2898af481a3094c1484047850a3a9c02385db05723e041ce80d10a5210a471d844309fe1b9c2fb86970c720b9437284ad089d044e12a844105690416169821881f7079c79083b511b902362f7847902be136c141877e80cb17b41004053803a0be402983330632345400e82191bc2273a029c3330632345400e82191bc202340e0805300ca03ec1a1834103ee161c2f5811281f70ccc18c8d15003a08646f0806108c2362406b80fb0dc61d140f5408d820a023408a410586660c6468a801d0432378439f83430416130c0fb408d8c6a0ccc68a801d04320c640a981f9001e0594017808d02020b6408241659ae608e4046c16501190b666f38181052a082a162c1c70ee90a56260879d098a038a145c51512350a160cc86c10c890026004801303a2138a061ceb1018509d610b800f0ab61072003c03d00f2001c37842658c6a32420d4c433195904d608786f080bb35d42e082f71a123c9c02e83a681e715e42a9406d82361e9c07981a91bc601b409a426387aa3db2130c2670d6a0fc210fc7810ca90806280856c83eb0eac148803283cf3a6c3638d8c83bb0fa431d87d883b71a140e3c34b0cf60caa0cfc5350a3e0a0c6f941958dc211220afc217001e0f2c17d41298b12125208fc43319b5042e0cf812881fb112c3e740fb8322057a010c021068903b621585fa81cf039424040518b7e0142064c43b01d9029e0c980c881330c042eb406780ce17c46be891c80cf029c04c868900cd029e4b2891c8133255c48e4067922224a449588d712163a6c3428631112e0654033885d06c6247449080171b4a2494493811d079e032417440679b222472022cd8900021a2446381050a823d744238d15008a08e404c88c1079e019a04cc10507a63db2033c689118e22bc74d867f0dc21a1431880671186176446080e701f615dc30687210e3602643294045913e042c34488c71b12000468a88af1d361a1433d8631116a04147ae8f91108e1d5c1a880171eda22fc1e680fd038e0f4c460860d0282362c08f8099014e011208fce9b0d0a) (q (ReplayFast.packedGroup 6 0x1ec0208c771696027461e404198ea31dc5eb87df00822d2a04ecbd718ea134c08f86ed0d463a5c0fc89a680af0904017403b95f6027457e803b15de2b1402b87b71e59027605b8add15de2a946a08085091a06ac21882ef09ee337c067875d0d161a3c0c9813f0d46180c0ae8e97093e18bc05484ab0bb237342bf82bb09c20814223809c816f2bbc75d8ac480af2bbc55280b709960714004805b08a62bf402b8ebb005e2b740a081f9039a342c15481348283120c74b40b7954a2bbc11a8adc815708e43fb409583ca30aa03ec045012a25fc05b8909015637bc4c2807d19de260a055c001016e067c4be80ab012a25fc08e819706c6260c108892f057e0644314846b028201c44c0419192ee02544bf811d016e242403481971d4e06444c2808d0351067e4bb829f059e02dc04a897f121225dc14f898300fa26146f780011eda0474034819704be0c9c0db83d3130e26040a08d8d0d921b3431582b7032224bc0d4819f0bf106de1ef8200812b25dc15e8ccd002e25f405b8363130636ec108837f012a06da15ec045121202dc4b3811b035a065c4c082bd125e02dc2fc897d06c608444c142bd857a02a46c48001028211fc24786610cde036a167c4c7039906a616a81a9059e0d8c4a0420184021f6216ac2cf12820b6443581a9127a24e400b893f05aa227216cc7b312750b3e2f782ce85ab01f448142cf9afa24ea01dc51d007509961328b18809b10bc026419183222aca137c26f0c49074e0e981cc830f13ac2c4818685831b5414642b7857e02a4234429f9f360a540a4c01502910a56004809480c722ec489806902c9014610481cc80330064028400f801e018a032c00f00c90236007808c820b006408241dd801e07720c6c00f0319041e007810684fb003c1a9427b8032106a015c019005509e600c84548177003c05d4277801e0b3a05fc00f017d095e007829e847f00647c74233803222e2118c019139d08860078788843300644644217803223f2109c00f0b09083e00785388403003c31d41ff80320d82008c00f0021038e00780e283fb003c1e8416f803205ba0fbc00f0a95051e007814683e7003c1f541e3801e08ca0e6c0190431070e00c884e8373006443641a9803221820d2c01910c9068e00c883e834300644214187801e07f20bdc01910bd05d600c884882cf00644294165803221e20afc01910e5054600c887a829f0064440414b803221a209ec01910f904c600c8876824f006441e41198032218a07bc01910a903be00c884a81bb006442840d5803220ea063c019108902e600c886e816f006443840b58032220a018c01910cd008e00c884c8043006443f400f8032003a00ecba716ba056465440198426008400c8f5d00620a3c124801d01aa02dc05c8d090662009200cc023042e01b401082171eba00c4145828f00320084129801d01aa02d405b8d09007e009440c83c880630a4401040239b2205d469289991a4a03bc0938021008a263c01186850cfa15fc01882af103500c633d8631132615dc02281990fe60ae400e80c703720004374860d0282103c0ae8355006203740bd80f702321cf2077c021042603ba093c21312ed04865f381e5191d03c65e18e251879039e21880e6815b0f4c3a6402183420fdc010801d0342083c17b80ad03e60c8c7ae80f107ba34941e983e1105103c61ee8021041e00740d082f7024e0ac415780ad1a12084c48688e507a602643fc405d8fd20e92010c121027a36440d083f7003a0354684804507c200040c883d308c202d405b8f27017234940d08217006635d468a85c1029600843cd83a500ba0dac1c0803f01e220e4098814f0b2d052e00e8025013104c6019802f0ed20ddc09881ff15dd04f600e81211b220c944864121803a028c618842f018e088c37f89230ff5028e7a48009071a2bf2044c089084101ee00e807a813b0b747334091992208f462c4089801214ca036c089012225e46c4806c808f066432286810e161afc31586871d4e01a4023409182423db41ee899481131a244d5406d916e23a4044860d0592163c41081990bb60b4433e86710d021c2c33786bf0c561a1c3ff8801035a0f4c4d18f6d1352069402387b507360eac034836b00da37d435e8deb12dd02260cc85db05a21a1433d88e9011226946c6832706922652044c1990bb60b444ca8089133a024443a80cd013a1ecc4d4409d834a06b44d1409187aa0ecc33e857f0d0a1aac34086bf018e007406a80b9039a0da40518091126626a4356836b0966393c680869719820e6c71082ff06ad0226044858f05923694410408986a206642ed82d10d0a19ec47483651b4a1ab44d28cc11b1a33e407d401d910e052c00e821701123d74107809d036e049c09e87cb1286309204ecf5d0066083c6c48d8f1a4a084c0a587a107a604f404c4089910e083c0448151029602744864151829604f2094c4d30dd503fe0028740802b1a7c094821705f203fc4b2801481ff03fc10887070252392c265827b187e126c0a840ff81fe0c6a0a8cc21169631b433c8c6e81ff17bc26d84b709721f5c3f5821705f204a402a83171a6636ec0bf8833074a1a741bf8ef301fd04a62f78727063234cc0c08b9882433c740d1812107f226aa090c9a50be204846ae88e8824326a409082a9128d04862d388b6822b10dc0d440ff887a) (ReplayFast.packedGroup 6 0x1a5451d803506ea003c0a680431799003e019802f086200e4179868b0d46010c12c800f1145010e0218bc300933a5c15480628087010c789400f805e04b40978be7007210c417986950c4e036434886df0d1634343518a3b05ba09645e687c1003600c404b84e1044e013457184a50a9215142bc800f094d00d65ee8be7147600bc01a841906f609645e689590092228203cc033005e10c401c82f30d161ae434886df17ce01545ee8cc1072200d426e84191e6e0f645e6403583b200d41be40559ade39941d586ba807b018400a8219000e00bc01c8be508620bcc34586b91a1a00cc0048be3007a0dfc5ee8d6f00aa2f3470480e10756096c1968129176101561278d9f00870a4c66f8bc2807b00bc5f2843117c21cdc07f864c806b0ecc1978bda800f00cc0308015007a02dc218804300f2015405f8bb117b20bac34586970a2602ec5ee838317ce00d4003824d07022f3410e8be0817f02ec0308e25002902ee11c8006816f018400a8be51bf2001a04dc09b1741014602888ba80c707e4039405182ca01b468a897b02b61a04327891300c60d8c4cf8051135a08940e080c500e501460318051016e0a0c4a485eb02ca01b468a897b02b61a143188d5d1eda23b41e6830302e2376a05bc16500da34544bd815b06c6267c489867d0afe1a04337896b0236036c2fc893480a301ec031803a8017002c02840b38016074a036c00b00d9014e0058052815b002c14540a9801609ea052c00b04f1027600585068133002c118408d80161bf2045c00b08f5021e005848080e7002c0e640718016070a02fc00b11b5011e005814a8083002c45240378016256a015c00b12c5009e00589508037002c4ae401385de1a3c30186950c361a2c351842f1a82248c7078e11093e032c6e6401180160412007c0a9014a3a52006c6550c2a087a005c965001e00340a48f9b0022002c143828300fa08444c7815f12621f2c2598e84801700440a48215051e084410a800b0bde3574000800d1f36003c0a48dbb05620f4c3e680988023003c006814912c234cc046807702fe0a3c3eb832305ce1e0a007c21502920a442f4800d0512159428d851108060bea005c073001e05240088239042a01dc0058012801f003c2f4800d016e08fa008c011047e003c10a8149051200340774011842a01f40a9800f03fe1a0431585e9008a003409c811d09b604dc25c84b700222532007c149001e0854148823900fa0a3c03b8153008a002c26580130422006c0d5824905460ac40ff83310d0a01c403480670f2e247c023891680370d4400d814f008219741f1401b80d2019c48083e30cba080a007c211042a052403b82910472003a009c4cb16222aa45848ac909160c32007c00b001e08fc5888aa9161208bc564400f801a0a7c191870f122900360a48295001a3e5426c8149001635741fa8d1507fa0a44015828f03020eb406b807d008a08fc007805f0d1208a404e400f8572057c4cb898f1322191408e83ec801b01ec26c84d70292147400584cb0a820b4c23684730ab60a3413a81e31bde097c0fe83f5000208fc1e6807d03fe1a1433e867f001e092410886310afe19c4370823904a604fc657838b02921474265836b0bca00dc7278acd07e62b1a005c00b004e0a7c072400b80163e6c013400b842a009c10880c30bde147425d800d051a124c05d800b09ea1052006c04500fa0664013829f047e0844061851d08c201ec25d828f1f2a0a4412d8239096a024c12482cb195e022c3408523041e193c043842503da06fc31f800d1c4a343455b872f0ef9002e01384bb053e0a4414480ad08da156c239872304fa002c009801b1c1602fa045c7010d321e0c18a8f78804f009c09a84d907e901c60bd80b9027a04740b9402780e2085407182af0056052435b80cf08c211e414b87010a4614fc013808780ce01f447f8eac804f033c26b84d90d6e01c423a814908f21c041108485052e14fc108852301c611841e68253042a01dc65782af05620a8c265802b00fa000402281ff0d0a19f433f86310ce21b8409f808b0166009c0a782171d59009e340864f057208e4034802703da047412389bd010e25ca045c151053a022c4d940cf879a01c40a480e304a6085403b8caf04220ac415182af04720c9c265807d0002011415c81ff0d0a19f433f86310d5615fc33886e1019e04fc09d880902a226d44b880a9004e10346d380f303de045a09fc92d126e15e46d387b91b56176c0e5413b864e0c7c74340cf8d56241c480891502e634040e78e8680e317bc0a480e3042a033c14180710fae136c0d38ebd0f0501c60a480e3019e0a0c7ca8071067d033e0a480e304aa1c04067817908da04ea067c211019e052438080e304aa0c3c0d78e490277052426b8473058104d62f784db00e23d52071c149042a0a4414485e90a6a0c2c1a1800b0036097407140ef8fd60632071c215052217a4144853506160d0c00d82f1026a038c22e83c319da06f435b83290569038e10a82910bd20a2429a830b0972038c26b80ee826b0854108813b026a0c2c2f48290826b08441a180131a16069c17d8cbe81df085414882890bd21592067c1d70b9e075205bc4cd09b502b6148828908e609d41168402813b09ac0568296809706b4077404182f6393c0a84035806a1f8200ac0410076005402540418076)))) (q (q (ReplayFast.packedGroup 6 0x9a41698073001a00cc011800d01260104011800d049a0b4c0398267018a03a419c80150ac6117437884c1008611dc3f180248087008c16980730082099c062815501490106006824d001e008c07c821b05a600ac0ff86810cd6091427e89d7012500ce0fb810e8047003412680e9002a008c16b82a1041a0aac1288e57058e104c205809d00021bc467e87b6804700341268023196602846ea841308160a9c02080430066022a021c0150dde015a020c00f002a09bc2b5806d00a20104282804f0261008e015800d049a005400780f90436010c02c80330096023472b803b03fe0a9c340866b048a1454000804500d2053c28280b48027005401d85fd0002008c1118c3100261bfa02cc043015e021a021c015064a0034126804307063334277829904a20a6c1c283c7002a0a9422584fd001e1e3c03981f9005617f407c821b00b201b402885e100b6081c1048db3031e3ba4168405b802a3d240dd8f2d11a6243c31f81c903cd010e00a8325002a0034126800f0ad6010401d807300b6081c104827104e6043c02f82a700a21414021405f8e3a0ad4170838680b7005402bcf490001003602b82d3001a093c1488057001a093c3fb8057001a0b4c2ac855f00e61474225824f0ec60e840de810b0569015e0068009002a000401ec60100a6005401d81e5191a05dc6214023802a1fea006c0570046092400782d3001a01cc0fc803d1e5a077c130805b163a2df40a08b7280b7090459e8c3502ee3052006c02305a6015c124800f007a3cb40f281df00be00540068ebb16f500f603981f9002a00f440b82ef0d161a8c74b8ab104822b9202bc02300020b4c124800f00ae07940ef80730136098402d405f81ea0e2a02dcc2d04822de202bc015156e0904582402380ae389400a8075004600bc120805a80af015c007861713da017631f86a30091015e02b8c7880b72d4c0bb8c4680ab2a9c5818e9715bd01265a58c77009230f2029c01502ad00b6120802c803b1c5c00e81e103f500d6650803516ad007660681e11871005e0f58f5703fd005603086350061000668a80151bde00543d98689123e00ac00a80730002026466183271eda079c1e98918802b14544868515013200ac0338015002e245c0398f830509005668a8689113200ac0228957110a00541628894802b02b400a8da506c6224a00dc01d055217b41068f49097e16d400d81d6809f00ec0668236809b3454039404b8096170c6ae404b821a042405481f70e66016c0874033809600cc00484771a2a17ac057808900e6041c18e85f908b1012e3d98052808f209408740438466019a020c03b18f22f9c0908f2c807b099455d8241159900e6151800e806f01cc00580b30752061c08940359a36312a015c51500f9009e157800e80472f9402b8c908037101c208845308ae116c03280de802b01143d98071004e031c2f0801501aa006c01180dd1df601bc6c38166804f009c00d8023002a03541e7802a804f0a840d082a9001e005406a82ad02ce006c011857b00e2071c33b871f19e634a469d816f09fa04ac06e401b802a1a2400d83d31b620ad42c58d81008a0cdc19a8da51065006e68a801b0546068200dc68902ce005406a8027018e3a6c03881270956006c06e82630089009e013802b8d12059a013c045002a03541ea8db1018e3a6c1ea8f6d01ba01c46c281750952006c0d0858b1b020cdc19a8832803719f403885d9057614a4025401592ae0112007c015001e00ac00d802680571a2401585db1ed200d200dcd8900be1a2401580390d021afc0ed801b07aa3db44358d7d1d3a06b42df817d006e3bbc1e34039801e010201ac00f008d00ce69580091ec50016002803a806300ec00ec00500f5003e007801d10d61ecc08c401d9a2a003c00e81a50a8207d40d1401d801e046400786890372360c0d683dd0352255c01883f507ee03dc2e0817f00b9003e28a800f002b34540d4400f801e0d8c4a2894b002e192c4a2800f10d61a244aa8d8900020b241b1894b002e253474d86810e161a1433d85290cfa066c15c80b1002a03ec4a782b507a62d746fa801d019a03ac0a2401589a6133c24e400f9b120d8c344800f1eda0f343d9804512aa252c00080171d362534342811d0c62029c17483d3129d003e3d98944800f17347784005800a003c0038b51005e018400a8de50d2a192434586a30dae3894622826504721d7c042803505260a8403181f0800b018400a800f1bca1a543248007005e001436b8e25047200cc5a78c8f0fb6310c66f8293006b08646cf4033801e018400a8e25000e00bc6f286950c921b5c34786030d221b1421c803300a600241a78b53079a311c3f68cdb19be1eac2ec84cf092204041d78529076100160308015001e3794347860309a6047c2308007005e1a342fb843900662cfc0788a551cd6048c0028401090e12240ac84671a76151c2a68194801f2cac0308015000e00bc5f2803908620bcc3478033001e00d40048be3007a2f0a002c03908620bcc34686af0d2a186c3138e1f0e8200140418081020604bc096847f0d52134c076831b090e0bd41ab8364807b180c2134035805e00e45f2843105e61a443628be717861eac12581010a0a0ec2007c00717ca00f40308015009e086403c8033005e10c401c82f30d161ae434886df17ce01545ee8cc10d46) (q (ReplayFast.packedGroup 5 0x2d2a010c001001e0044011401b855201ca008c011001e094c0008255002a32bc30b81bf0c7e1a8c15782d3005607fc342867b00e607e415180031c4a015400bc04500d20e2c1c783d301720dac1e6814300410046008801b0126158c688801b0022000404985630ab608e4169828908c201cc0158003001a1a2415a801d03820ea400b8213047d0076115827e803708e400882d300e607e400081b3036a003400e8e710512156400d804704da00ca00dce710ab2157c28c801a803b08e416989d88023007428e8010803b0004014815300020b4c11c8289002a00fc03981f9003a081c0e8826d028e058c0b54029805e39c42ac855f0a3208e400dc2d30512146c00d401d8366003400a8ad90566108c00e401b85a601cc00682b5006e3bc4009cd21030d0046169807303f200a2001c0150bfa000c00080110472389402980090c2e01740df40118006000402f801b001a0054007805101f2004400981f9006a002404881b10e0a016c03580e68027017c0078051002a02a419086f11a15004600a80a3047a004a001c00304a609542d44003997e003c00d82d3002207e401d851d0ab6158c23b847100521fdc00184a1040e08241d4810f03c6084c15a40038fee003c00881f900761474014800d197e006c23884770ab60b4c2a08003036606d4016827f05e606140bf8189024a1a5434882570416186c36f808f09ba01040b481530366003400a81f300fe027c16688fb0a12060a020c1dd056900ce00a84c900662b6414082b2805b003400a877d047a19b2014c00d005a0b8c00f83e5005208f40a08b1e8077006c01ac015064900be0068015171a07940b64003801e006c00a8f2d064a003400a851d0f92015c00180588037006c11c8035002a0aa403981f9000200bc00485fd0c2e06fc31f86a31c4a0122017c015008200ea00dc015001e00d4006802f0086150400d800902c202440d8870507fe039c34a86910c361b1402d819d00d20ec202dc00d188e08f461b401b80be06d400a85fd00a6180400d82f300e61a2c0fc86a300b5010e007805f00a206d400a85fd010e014c300804305e61a2c35180d3010e01cc0fc805b80b63232017c035001e3cb4017800d11ce1c1202fc01503ca00ea01ac155002207e400a805f0472094c12a8caf022a06fc31f86a31c4a00d4000405f8f6632fa02dce97188500be017800d18a1016600684ec80af003432b4051801a0ef400487da809f30f474b8c76809700340884043801a276a017c23b005d010600a860103ca323468d8c42806b005402a81e5006900ce01981df012900ce00a876c804737e4029400d801a093401187f70046) (ReplayFast.packedGroup 4 0x9dc3b2401188ee11c42ad81e3051a084c3b2400f81a2000e01a800f007e009c0a9851d0156204c2388477004a0f9417180030f56007a007c0350a3a005c657847708e2003c008803f1c3a0096133838b139a00f477240178586003e015800f006a14740008461007207fc34086850c9e19ec01187b3002d003e01a828f000200ac230803703fe1a04327801503820104007803b0066009201dc03b024a0092007c0fd001d0106062804c807b02f40264003800604ca01dcda9009900de124800e80670304026402f84a6003a016c00317ad00a60018b2a8047000c0f6402180062f9200dc0031785005600181e88027000c121400d85a600546f78015001a08e434482b50bd601cc14489d90ec611741d0851b00250056161800c8023000c11c813305c60f9400f801105de163c34582b50d463932008c2e307ca3c5400f400d8c6a003c124825304aa006c0fc800d00062a84567818b159a2b2c5618aaf083e2b02006c00d002a004458a8003178a2f2c5b38d61178100560018c07162a2f1a008c00318022f4c0648b6e801b000c58d8b3516522cc46b08b2c800700840088003001a005401180090e0a185c0b0804b0362016c49180690089008e0008011002a00f2010c0210012003c00d81f9002a17f430b81bf0c7e1a8c7128011009e))) (q (ReplayFast.packedGroup 2 0x19443418d5d03fd001600080030009001e006800300020b4c015800908c2009c01781ff0d02193c002c0230b5208fa001c003000a0084016801b02ee00a2001c2d300ee000c00381691bda204a003c0350056000c01780f90a3a07fc340866b0026086c007855b08e211dc00885c9001600640558381000e) (q (ReplayFast.packedGroup 1 0xc16980071c3a0004043802b000a158c68880f90ab611840ff86810c9e19ac00a80130382086c00e4005801a000c16980870ac600ac0048461000a) (ReplayFast.packedGroup 0 0xd1500c60004018802100522c5400d4001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20194 : (runProg 6 (evenMask 217) (s20194,get4 s20194 0) p20194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h76 h84 h86 h88 h94 h98 h104 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20194 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4579 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1150 u24 24),(R (R Z6034 u70 70) u82 82),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2514 49),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3325⟩,⟨⟨(R u1 Z195 1),(R Z4874 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1421,(R (R Z6562 u98 98) u118 118),Z1421,Z1421⟩,⟨(R Z2698 u84 84),(R (R Z7665 u28 28) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3616⟩,⟨⟨Z471,(R (R Z5213 u38 38) u84 84),Z471,Z471⟩,⟨Z1796,(R Z6845 u98 98),Z1796,Z1796⟩,Z2972,Z3847⟩,⟨⟨(R u79 Z744 79),(R Z5720 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z2169 106),(R Z7069 u85 85),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3153 127),Z4182⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4620 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1247,(R Z6110 u85 85),Z1247,Z1247⟩,⟨(R u113 Z2539 113),(R (R Z7333 u28 28) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3412⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4973 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z6714 u70 70) u82 82),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7766 u98 98) u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3661⟩,⟨⟨(R u79 Z550 79),(R Z5290 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6889 u28 28) u70 70),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3013,Z3879⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5774 u36 36),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7134 u98 98),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u94 Z3213 94),(R Z4251 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4738 u76 76),Z88,Z88⟩,⟨Z1308,(R (R Z6194 u82 82) u98 98),Z1308,Z1308⟩,⟨(R u49 Z2595 49),(R (R (R Z7429 u28 28) u85 85) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3489⟩,⟨⟨(R u79 Z343 79),(R (R Z5024 u38 38) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6749 u82 82) u85 85),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2847 127),Z3722⟩,⟨⟨(R u15 Z622 15),Z5539,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1919,(R (R Z6959 u28 28) u70 70),Z1919,Z1919⟩,Z3071,(R Z4014 u38 38)⟩,⟨⟨Z917,(R Z5809 u38 38),Z917,Z917⟩,⟨Z2329,(R (R Z7189 u82 82) u85 85),Z2329,Z2329⟩,(R u127 Z3249 127),Z4401⟩⟩,⟨⟨⟨Z141,Z4815,Z141,Z141⟩,⟨(R Z1363 u28 28),(R Z6402 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2647,Z7604,Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u1 Z426 1),(R Z5129 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6788 u85 85) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2921 49),Z3774⟩,⟨⟨(R u94 Z703 94),Z5584,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2029 u111 111),(R Z7035 u70 70),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3112,(R Z4098 u76 76)⟩,⟨⟨Z974,(R Z5915 u98 98),Z974,Z974⟩,⟨(R u112 (R u106 Z2387 106) 112),(R (R Z7234 u28 28) u82 82),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,(R u63 Z3273 63),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4591 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1162 88),(R (R Z6054 u28 28) u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2526 113),(R Z7291 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩,⟨⟨(R u1 Z206 1),(R (R Z4911 u36 36) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6579,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2705 49),(R (R Z7681 u28 28) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3620⟩,⟨⟨(R u106 Z492 106),(R (R Z5259 u38 38) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1800,(R Z6858 u108 108),Z1800,Z1800⟩,(R Z2986 u42 42),Z3858⟩,⟨⟨(R u79 Z751 79),Z5726,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7095 u28 28),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u127 Z3165 127),(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4646,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1262,(R Z6130 u98 98),Z1262,Z1262⟩,⟨(R u49 Z2543 49),(R Z7342 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3432⟩,⟨⟨(R u15 Z308 15),(R Z4985 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6726 u70 70) u108 108),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u63 Z2814 63),(R (R Z7844 u108 108) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩,⟨⟨(R u79 Z557 79),(R Z5310 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1886,(R (R Z6904 u70 70) u82 82),Z1886,Z1886⟩,(R u63 Z3024 63),Z3885⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5786 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2241 u111 111),Z7171,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u94 Z3222 94),Z4326⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4743 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1315 94),(R (R Z6227 u82 82) u118 118),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u49 Z2610 49),(R (R Z7444 u85 85) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R u40 Z357 40),(R Z5042 u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1606,(R (R Z6759 u82 82) u108 108),Z1606,Z1606⟩,Z2855,Z3737⟩,⟨⟨(R u79 Z657 79),(R Z5550 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z6970 u70 70),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,Z3083,Z4046⟩,⟨⟨Z936,Z5823,Z936,Z936⟩,⟨(R Z2345 u111 111),(R (R (R Z7200 u82 82) u85 85) u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3254 127),(R Z4432 u36 36)⟩⟩,⟨⟨⟨Z158,Z4823,Z158,Z158⟩,⟨Z1370,(R (R Z6455 u28 28) u98 98),Z1370,Z1370⟩,⟨(R Z2670 u36 36),Z7631,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3561⟩,⟨⟨(R u65 Z440 65),(R Z5154 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6808 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2940 113),Z3794⟩,⟨⟨(R u94 Z716 94),(R (R Z5608 u36 36) u38 38),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z7041 u28 28) u82 82),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,(R Z3120 u108 108),(R Z4118 u76 76)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5963 u82 82),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u106 Z2391 106),(R (R Z7248 u82 82) u98 98),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 Z3295 127),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4601 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6087 u70 70),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u113 Z2530 113),(R (R Z7297 u85 85) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z6683 u108 108) u118 118),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2738 113),(R (R Z7687 u28 28) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨(R u106 Z505 106),(R (R Z5275 u36 36) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1813,(R (R Z6876 u108 108) u118 118),Z1813,Z1813⟩,(R u106 Z2994 106),Z3863⟩,⟨⟨(R u15 Z759 15),(R (R Z5755 u36 36) u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2189,Z7106,Z2189,Z2189⟩,Z3182,(R (R Z4214 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1283,Z6167,Z1283,Z1283⟩,⟨(R u49 Z2547 49),(R Z7395 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3456⟩,⟨⟨(R u15 Z318 15),(R Z5009 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6733 u85 85),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u63 Z2824 63),Z3691⟩,⟨⟨Z580,(R (R Z5464 u36 36) u38 38),Z580,Z580⟩,⟨Z1899,(R (R Z6914 u70 70) u82 82),Z1899,Z1899⟩,(R u127 Z3049 127),(R Z3934 u36 36)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5791 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R Z7176 u28 28) u82 82),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,(R u63 Z3237 63),Z4346⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4749 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,(R Z6254 u98 98),Z1324,Z1324⟩,⟨(R u113 Z2623 113),(R (R Z7568 u28 28) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3512⟩,⟨⟨(R u88 Z385 88),(R Z5056 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6764 u85 85),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u40 Z2865 40),Z3746⟩,⟨⟨Z669,(R Z5556 u38 38),Z669,Z669⟩,⟨Z1977,(R (R (R Z6980 u28 28) u70 70) u118 118),Z1977,Z1977⟩,(R Z3093 u28 28),(R Z4074 u76 76)⟩,⟨⟨Z960,Z5829,Z960,Z960⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z7224 u82 82),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,(R u127 Z3261 127),Z4458⟩⟩,⟨⟨⟨Z174,(R Z4850 u38 38),Z174,Z174⟩,⟨Z1381,(R Z6535 u98 98),Z1381,Z1381⟩,⟨Z2681,(R (R Z7646 u28 28) u98 98),Z2681,Z2681⟩,Z3589⟩,⟨⟨(R u65 Z449 65),(R Z5159 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6820 u28 28),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2952 113),Z3816⟩,⟨⟨(R u15 Z731 15),(R Z5672 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2107 u42 42),(R Z7052 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3124,Z4138⟩,⟨⟨(R Z1044 u22 22),Z6015,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7256 u82 82) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R u112 Z3300 112) 127),(R (R Z4554 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4610 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6098 u70 70),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2534 113),(R Z7322 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨Z258,(R (R Z4936 u76 76) u84 84),Z258,Z258⟩,⟨(R u94 Z1479 94),Z6707,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2764,(R Z7747 u98 98),Z2764,Z2764⟩,Z3644⟩,⟨⟨(R u15 Z517 15),(R (R Z5280 u38 38) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1854,(R Z6883 u118 118),Z1854,Z1854⟩,(R u106 Z3003 106),Z3873⟩,⟨⟨(R u15 Z764 15),(R (R Z5760 u36 36) u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2210,(R (R Z7113 u28 28) u108 108),Z2210,Z2210⟩,(R Z3200 u30 30),(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4730,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1288,(R Z6182 u82 82),Z1288,Z1288⟩,⟨(R u49 Z2551 49),(R Z7420 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3464⟩,⟨⟨(R u79 Z334 79),(R (R Z5019 u36 36) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6743 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2837 127),Z3697⟩,⟨⟨(R Z590 u28 28),(R Z5532 u36 36),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1907,(R (R Z6920 u28 28) u70 70),Z1907,Z1907⟩,(R u127 Z3057 127),Z3998⟩,⟨⟨(R Z886 u22 22),(R Z5804 u38 38),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2318,(R (R Z7183 u82 82) u108 108),Z2318,Z2318⟩,(R u63 Z3242 63),Z4366⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4759 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1338 u82 82),(R (R Z6310 u85 85) u98 98),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2634 113),(R (R Z7576 u28 28) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R u1 Z411 1),(R Z5093 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1649 88),(R Z6777 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u88 Z2903 88),Z3765⟩,⟨⟨Z689,Z5572,Z689,Z689⟩,⟨Z2015,(R (R Z7000 u70 70) u98 98),Z2015,Z2015⟩,Z3101,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R Z966 u84 84),Z5855,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2379 106),(R (R Z7229 u28 28) u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u63 Z3266 63),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4867 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,(R (R Z6551 u98 98) u108 108),Z1389,Z1389⟩,⟨Z2690,(R (R Z7651 u28 28) u98 98),Z2690,Z2690⟩,Z3596⟩,⟨⟨Z459,(R Z5164 u38 38),Z459,Z459⟩,⟨(R Z1786 u36 36),(R Z6826 u28 28),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2958 113),Z3829⟩,⟨⟨(R u15 Z739 15),(R Z5714 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z2113 106),(R Z7058 u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3128 63),(R Z4154 u38 38)⟩,⟨⟨Z1129,Z6026,Z1129,Z1129⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z7267 u82 82) u108 108),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3321,(R Z4568 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4580 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),(R (R Z6035 u70 70) u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z7286 u82 82) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u1 Z199 1),(R Z4875 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1424,(R (R Z6563 u98 98) u118 118),Z1424,Z1424⟩,⟨(R Z2699 u84 84),(R (R Z7676 u28 28) u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3617⟩,⟨⟨(R Z481 u42 42),(R Z5224 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1797,(R (R Z6846 u98 98) u118 118),Z1797,Z1797⟩,Z2976,Z3848⟩,⟨⟨(R u79 Z745 79),(R Z5722 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z2172 106),(R (R Z7070 u28 28) u85 85),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3162 127),Z4186⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4626,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1248,(R Z6111 u85 85),Z1248,Z1248⟩,⟨(R u113 Z2540 113),(R (R Z7338 u28 28) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3417⟩,⟨⟨Z300,(R Z4974 u76 76),Z300,Z300⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z6715 u70 70),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2806,(R Z7767 u98 98),Z2806,Z2806⟩,Z3663⟩,⟨⟨(R u79 Z551 79),(R Z5298 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6891 u70 70) u98 98),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3018,Z3880⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5776 u36 36),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7136 u98 98),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3215,Z4314⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4739 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z6195 u82 82) u98 98),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z7431 u28 28) u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩,⟨⟨(R u79 Z344 79),(R (R Z5026 u38 38) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6751 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2849 127),Z3726⟩,⟨⟨(R u15 Z634 15),Z5540,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1920,(R (R Z6961 u70 70) u98 98),Z1920,Z1920⟩,Z3073,(R Z4016 u38 38)⟩,⟨⟨Z922,(R Z5814 u38 38),Z922,Z922⟩,⟨Z2338,(R (R (R Z7190 u28 28) u82 82) u85 85),Z2338,Z2338⟩,(R u127 Z3250 127),Z4422⟩⟩,⟨⟨⟨Z146,(R Z4817 u38 38),Z146,Z146⟩,⟨(R Z1364 u28 28),(R Z6410 u98 98),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2652,Z7611,Z2652,Z2652⟩,Z3553⟩,⟨⟨Z429,(R Z5139 u38 38),Z429,Z429⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6790 u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2927 49),Z3787⟩,⟨⟨(R u94 Z707 94),Z5585,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u40 Z2040 40),(R (R Z7036 u70 70) u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3115,(R Z4100 u76 76)⟩,⟨⟨Z980,(R Z5954 u70 70),Z980,Z980⟩,⟨(R u112 Z2388 112),(R (R Z7235 u28 28) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u127 Z3291 127),(R Z4518 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4592 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1181 u85 85),(R (R Z6062 u70 70) u98 98),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u113 Z2527 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u1 Z207 1),(R (R Z4912 u38 38) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1442 u84 84),Z6587,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2706 49),(R Z7684 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨(R u106 Z495 106),(R Z5266 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1808,(R Z6869 u108 108),Z1808,Z1808⟩,(R Z2989 u42 42),Z3860⟩,⟨⟨(R u79 Z754 79),Z5727,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z7097 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u127 Z3166 127),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1265,Z6147,Z1265,Z1265⟩,⟨(R u49 Z2544 49),(R Z7359 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3434⟩,⟨⟨(R u15 Z309 15),(R (R Z4993 u38 38) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6728 u70 70),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u63 Z2815 63),(R (R Z7846 u108 108) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩,⟨⟨(R Z562 u76 76),(R Z5312 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1892 u38 38),(R (R (R Z6905 u28 28) u70 70) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3025 63),Z3886⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5787 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2252,(R Z7172 u118 118),Z2252,Z2252⟩,(R Z3224 u118 118),(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4745 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1318,(R Z6230 u82 82),Z1318,Z1318⟩,⟨Z2619,(R (R Z7450 u85 85) u98 98),Z2619,Z2619⟩,Z3498⟩,⟨⟨Z364,(R Z5044 u76 76),Z364,Z364⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z6761 u82 82),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,Z2859,Z3739⟩,⟨⟨(R u79 Z658 79),(R Z5551 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R Z6972 u28 28) u70 70) u98 98),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,Z3085,(R Z4050 u76 76)⟩,⟨⟨Z937,Z5825,Z937,Z937⟩,⟨(R Z2347 u111 111),(R (R Z7201 u82 82) u85 85),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3256 127),(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4824,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1371,(R Z6482 u28 28),Z1371,Z1371⟩,⟨(R Z2671 u36 36),(R Z7632 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3566⟩,⟨⟨(R u65 Z441 65),(R Z5155 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6813 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u113 Z2943 113),Z3799⟩,⟨⟨(R Z719 u70 70),(R Z5616 u36 36),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2083,(R (R Z7043 u82 82) u98 98),Z2083,Z2083⟩,(R Z3121 u108 108),(R Z4122 u84 84)⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z5982 u28 28),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u106 Z2392 106),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u127 (R u112 Z3296 112) 127),Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4602 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z6090 u70 70),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u113 Z2531 113),(R Z7304 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3373⟩,⟨⟨(R u65 Z238 65),(R (R Z4929 u76 76) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,(R Z6687 u108 108),Z1447,Z1447⟩,⟨(R u113 Z2743 113),(R Z7740 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩,⟨⟨(R Z506 u76 76),(R (R Z5276 u36 36) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1814,(R Z6877 u108 108),Z1814,Z1814⟩,Z2995,Z3864⟩,⟨⟨(R u15 Z760 15),(R (R Z5756 u36 36) u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2191,(R (R Z7108 u28 28) u98 98),Z2191,Z2191⟩,Z3188,(R (R Z4216 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1285,(R Z6170 u82 82),Z1285,Z1285⟩,⟨(R u49 Z2548 49),Z7396,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3458⟩,⟨⟨(R u15 Z320 15),(R Z5010 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6735,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u63 Z2826 63),Z3692⟩,⟨⟨(R Z586 u28 28),(R Z5470 u36 36),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1900,(R (R (R Z6915 u70 70) u82 82) u118 118),Z1900,Z1900⟩,(R u127 Z3050 127),Z3978⟩,⟨⟨Z878,(R Z5794 u38 38),Z878,Z878⟩,⟨Z2295,(R (R Z7178 u82 82) u98 98),Z2295,Z2295⟩,(R u63 Z3238 63),Z4350⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4750 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1326 94),(R Z6298 u85 85),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u113 Z2624 113),(R (R Z7573 u28 28) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3515⟩,⟨⟨(R u88 Z396 88),(R (R Z5063 u36 36) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6767 u28 28),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R u40 Z2871 40),Z3747⟩,⟨⟨Z671,(R Z5557 u38 38),Z671,Z671⟩,⟨(R u40 Z1978 40),(R (R Z6981 u28 28) u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3094 u28 28),(R Z4078 u76 76)⟩,⟨⟨Z961,Z5830,Z961,Z961⟩,⟨(R u112 (R u106 Z2375 106) 112),(R (R Z7225 u82 82) u118 118),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,(R u127 (R Z3263 u111 111) 127),Z4462⟩⟩,⟨⟨⟨Z180,(R (R Z4859 u36 36) u38 38),Z180,Z180⟩,⟨Z1382,(R Z6539 u98 98),Z1382,Z1382⟩,⟨Z2684,(R (R (R Z7647 u28 28) u98 98) u108 108),Z2684,Z2684⟩,Z3591⟩,⟨⟨(R u65 Z450 65),(R Z5160 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6821 u28 28),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2953 113),Z3817⟩,⟨⟨(R u15 Z732 15),(R Z5674 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2108 u42 42),(R Z7053 u85 85),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3125 63),Z4146⟩,⟨⟨(R Z1045 u22 22),Z6018,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u112 Z2496 112),(R (R Z7260 u82 82) u108 108),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3317,(R (R Z4555 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4612 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z6099 u70 70),Z1235,Z1235⟩,⟨(R u113 Z2536 113),Z7329,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3380⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4957 u38 38) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 Z1480 94),(R Z6710 u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7760 u98 98) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3645⟩,⟨⟨(R u15 Z518 15),(R (R Z5282 u38 38) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6884 u70 70) u82 82),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u106 Z3005 106),Z3874⟩,⟨⟨(R u15 Z766 15),(R Z5763 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2212,(R Z7115 u28 28),Z2212,Z2212⟩,(R Z3201 u30 30),(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4733 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1296,(R (R Z6185 u28 28) u82 82),Z1296,Z1296⟩,⟨(R u113 Z2569 113),(R Z7422 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨(R u79 Z335 79),(R (R Z5020 u36 36) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2840 127),Z3703⟩,⟨⟨(R Z591 u28 28),(R Z5533 u38 38),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1911,(R Z6929 u70 70),Z1911,Z1911⟩,(R u127 Z3061 127),Z4002⟩,⟨⟨(R Z887 u22 22),(R Z5805 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2319,(R Z7185 u82 82),Z2319,Z2319⟩,(R u63 Z3244 63),Z4370⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4775 u38 38) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R (R Z6311 u85 85) u98 98),Z1341,Z1341⟩,⟨(R u113 Z2635 113),(R Z7577 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3525⟩,⟨⟨(R u1 Z414 1),Z5112,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1659,Z6778,Z1659,Z1659⟩,(R (R Z2906 u104 104) u118 118),Z3767⟩,⟨⟨(R Z692 u30 30),Z5574,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7028 u70 70) u108 108),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3106,(R (R Z4087 u38 38) u76 76)⟩,⟨⟨(R Z967 u84 84),Z5856,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2380 106),(R (R Z7230 u28 28) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3268 63),Z4482⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4868 u38 38),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1390,(R Z6555 u98 98),Z1390,Z1390⟩,⟨(R Z2695 u84 84),(R (R Z7655 u28 28) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3613⟩,⟨⟨Z460,Z5166,Z460,Z460⟩,⟨(R Z1787 u36 36),(R (R Z6827 u28 28) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2961,Z3830⟩,⟨⟨(R u15 Z741 15),(R Z5716 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2115 106),Z7065,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3140 63),(R Z4155 u38 38)⟩,⟨⟨Z1141,Z6027,Z1141,Z1141⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z7270 u82 82) u118 118),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3322,(R Z4570 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4584 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R (R Z6042 u70 70) u85 85),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2524 49),(R Z7287 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u1 Z200 1),(R (R Z4904 u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1427,(R Z6566 u98 98),Z1427,Z1427⟩,⟨Z2700,(R (R Z7679 u28 28) u108 108),Z2700,Z2700⟩,Z3618⟩,⟨⟨(R Z483 u42 42),(R (R Z5226 u38 38) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1798,(R Z6847 u98 98),Z1798,Z1798⟩,Z2978,Z3849⟩,⟨⟨(R u79 Z747 79),(R Z5723 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2181 106),(R Z7079 u85 85),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3163 127),(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4638,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1259,Z6119,Z1259,Z1259⟩,⟨Z2541,(R Z7340 u28 28),Z2541,Z2541⟩,Z3418⟩,⟨⟨(R u15 Z302 15),(R Z4976 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z6719 u28 28) u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u63 Z2808 63),(R (R Z7768 u98 98) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3665⟩,⟨⟨(R u79 Z555 79),(R Z5301 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6900 u70 70),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u63 Z3019 63),Z3881⟩,⟨⟨Z811,(R Z5780 u36 36),Z811,Z811⟩,⟨(R (R Z2238 u108 108) u111 111),Z7144,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u94 Z3216 94),Z4318⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4740 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6222 u82 82),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u49 Z2598 49),(R (R (R Z7432 u28 28) u85 85) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨(R u79 Z346 79),(R (R Z5027 u38 38) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6752 u28 28) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2850 127),Z3729⟩,⟨⟨(R u79 Z645 79),(R (R Z5542 u36 36) u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1922,(R Z6967 u70 70),Z1922,Z1922⟩,Z3074,Z4018⟩,⟨⟨Z925,(R Z5815 u38 38),Z925,Z925⟩,⟨Z2339,(R (R (R Z7197 u82 82) u85 85) u108 108),Z2339,Z2339⟩,(R u127 Z3252 127),Z4426⟩⟩,⟨⟨⟨Z147,Z4820,Z147,Z147⟩,⟨(R Z1366 u28 28),Z6446,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2665,Z7622,Z2665,Z2665⟩,Z3559⟩,⟨⟨(R u65 Z434 65),(R (R Z5148 u36 36) u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6792 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2930 49),Z3791⟩,⟨⟨(R u94 Z709 94),Z5586,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z7037 u82 82),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,(R Z3118 u108 108),(R Z4110 u76 76)⟩,⟨⟨Z986,Z5959,Z986,Z986⟩,⟨(R u112 Z2389 112),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u127 Z3292 127),(R Z4520 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4598 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z6063 u70 70) u98 98),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u113 Z2528 113),(R Z7294 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3359⟩,⟨⟨(R u1 Z213 1),(R Z4918 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1443 u76 76),(R Z6595 u118 118),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2707 49),(R (R Z7685 u28 28) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1809,(R Z6874 u108 108),Z1809,Z1809⟩,(R Z2990 u42 42),Z3861⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5738,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z7104,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3175,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4676,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1274,(R Z6162 u118 118),Z1274,Z1274⟩,⟨(R u49 Z2545 49),(R Z7361 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3437⟩,⟨⟨(R u15 Z315 15),(R Z5000 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6730 u70 70),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u63 Z2820 63),(R Z7852 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3689⟩,⟨⟨Z569,(R Z5445 u38 38),Z569,Z569⟩,⟨(R Z1894 u38 38),(R (R (R Z6912 u70 70) u82 82) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3036 63),Z3915⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5788 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R Z7173 u82 82) u85 85),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,(R u63 Z3232 63),(R Z4336 u38 38)⟩⟩,⟨⟨⟨Z113,(R Z4746 u76 76),Z113,Z113⟩,⟨(R u94 Z1320 94),(R Z6231 u82 82),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2621 113),(R (R Z7452 u85 85) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3505⟩,⟨⟨(R u40 Z366 40),(R Z5049 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z6762 u82 82) u118 118),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,Z2860,Z3741⟩,⟨⟨(R u79 Z659 79),(R Z5553 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z6977 u28 28) u70 70) u108 108),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,Z3088,(R Z4062 u76 76)⟩,⟨⟨Z940,Z5826,Z940,Z940⟩,⟨Z2348,(R (R Z7215 u28 28) u82 82),Z2348,Z2348⟩,(R u127 Z3257 127),(R Z4436 u38 38)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4825,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1375,(R (R Z6486 u28 28) u118 118),Z1375,Z1375⟩,⟨Z2678,(R (R Z7643 u28 28) u98 98),Z2678,Z2678⟩,Z3572⟩,⟨⟨(R u65 Z446 65),(R Z5156 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6817,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u113 Z2946 113),Z3810⟩,⟨⟨(R u15 Z727 15),(R Z5620 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2096,(R Z7050 u82 82),Z2096,Z2096⟩,(R Z3122 u108 108),(R Z4123 u84 84)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z5991 u98 98),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7254 u82 82) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4603 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z6094 u70 70) u118 118),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u113 Z2532 113),(R Z7306 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4932 u76 76) u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1470 u30 30),Z6691,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7743 u98 98) u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3641⟩,⟨⟨Z512,(R (R Z5277 u38 38) u84 84),Z512,Z512⟩,⟨Z1815,(R Z6881 u118 118),Z1815,Z1815⟩,(R u106 Z3001 106),Z3866⟩,⟨⟨(R u15 Z761 15),(R (R Z5758 u36 36) u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2192,(R Z7109 u28 28),Z2192,Z2192⟩,Z3194,(R (R Z4218 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1286,(R (R Z6174 u82 82) u85 85),Z1286,Z1286⟩,⟨(R u49 Z2549 49),(R Z7397 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3460⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1549 94),(R Z6736 u28 28),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2829,Z3694⟩,⟨⟨(R Z588 u28 28),(R Z5472 u36 36),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1905,(R (R Z6916 u70 70) u82 82),Z1905,Z1905⟩,(R u127 Z3051 127),(R Z3982 u84 84)⟩,⟨⟨Z879,(R Z5795 u38 38),Z879,Z879⟩,⟨Z2300,(R Z7179 u82 82),Z2300,Z2300⟩,(R u63 Z3239 63),Z4358⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4754,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1327 94),(R (R Z6301 u28 28) u85 85),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u113 Z2632 113),(R Z7574 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5064 u38 38) u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6769 u98 98),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R Z2881 u24 24),Z3756⟩,⟨⟨Z676,(R Z5558 u38 38),Z676,Z676⟩,⟨(R u40 Z1981 40),(R (R (R Z6996 u70 70) u98 98) u108 108),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R Z3096 u28 28),(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R Z964 u84 84),Z5831,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u112 Z2376 112),(R Z7226 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3264,Z4466⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4865 u36 36),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1387,(R Z6546 u98 98),Z1387,Z1387⟩,⟨Z2685,(R (R Z7649 u28 28) u98 98),Z2685,Z2685⟩,Z3593⟩,⟨⟨(R u65 Z452 65),(R Z5162 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z6823 u28 28),Z1765,Z1765⟩,(R u113 Z2955 113),Z3820⟩,⟨⟨(R u15 Z734 15),(R Z5675 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z2110 106),Z7055,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3126 63),(R Z4152 u36 36)⟩,⟨⟨(R Z1046 u22 22),(R Z6022 u118 118),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R (R Z7263 u82 82) u118 118),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,Z3318,(R (R Z4556 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4616 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1236,(R Z6102 u82 82),Z1236,Z1236⟩,⟨(R u113 Z2537 113),(R Z7330 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4968 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 Z1483 94),(R Z6711 u118 118),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7761 u98 98) u108 108) u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3647⟩,⟨⟨(R u15 Z519 15),(R (R Z5283 u38 38) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6885 u70 70),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z3006,Z3875⟩,⟨⟨(R u79 Z786 79),(R Z5765 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2214,(R (R Z7116 u28 28) u118 118),Z2214,Z2214⟩,Z3209,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4736 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,(R (R Z6186 u28 28) u82 82),Z1297,Z1297⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z7424 u28 28) u85 85) u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3467⟩,⟨⟨(R u79 Z340 79),(R (R Z5021 u38 38) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6747,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2841 127),Z3704⟩,⟨⟨(R u15 Z619 15),Z5534,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1912,(R Z6931 u70 70),Z1912,Z1912⟩,(R u127 Z3062 127),Z4006⟩,⟨⟨Z888,(R Z5806 u38 38),Z888,Z888⟩,⟨Z2326,(R (R Z7186 u82 82) u118 118),Z2326,Z2326⟩,(R u63 Z3247 63),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4782 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R (R Z6342 u85 85) u118 118),Z1356,Z1356⟩,⟨(R u113 Z2636 113),(R (R Z7595 u98 98) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨(R u1 Z415 1),Z5113,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6781 u28 28) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2912,Z3771⟩,⟨⟨(R Z694 u30 30),Z5578,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z7029 u70 70) u108 108) u118 118),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3108,(R (R Z4088 u38 38) u76 76)⟩,⟨⟨Z969,(R Z5879 u70 70),Z969,Z969⟩,⟨(R u112 (R u106 Z2385 106) 112),(R (R Z7232 u28 28) u82 82),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,(R u63 Z3269 63),Z4490⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4870 u38 38),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1392,(R Z6558 u98 98),Z1392,Z1392⟩,⟨(R Z2696 u84 84),(R (R Z7658 u28 28) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3614⟩,⟨⟨Z465,Z5167,Z465,Z465⟩,⟨(R Z1788 u36 36),(R Z6828 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2965,Z3832⟩,⟨⟨(R u79 Z742 79),(R Z5717 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2135,(R Z7066 u118 118),Z2135,Z2135⟩,(R u127 Z3151 127),(R Z4156 u38 38)⟩,⟨⟨Z1142,(R Z6030 u70 70),Z1142,Z1142⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R Z7271 u82 82),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,Z3323,(R Z4572 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4590 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1161 88),(R Z6050 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2525 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3342⟩,⟨⟨(R u1 Z201 1),(R Z4910 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1433,(R Z6567 u98 98),Z1433,Z1433⟩,⟨(R u49 Z2701 49),(R (R (R Z7680 u28 28) u108 108) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3619⟩,⟨⟨(R Z484 u42 42),(R (R Z5249 u38 38) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1799,(R Z6851 u108 108),Z1799,Z1799⟩,Z2983,Z3854⟩,⟨⟨(R u79 Z748 79),(R Z5724 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z7081 u85 85),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u127 Z3164 127),(R Z4198 u84 84)⟩⟩,⟨⟨⟨Z35,Z4642,Z35,Z35⟩,⟨Z1260,(R Z6122 u28 28),Z1260,Z1260⟩,⟨(R u49 Z2542 49),(R (R Z7341 u28 28) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3420⟩,⟨⟨(R u15 Z305 15),(R (R Z4982 u38 38) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6721 u70 70) u98 98),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u63 Z2811 63),(R Z7809 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3670⟩,⟨⟨(R u79 Z556 79),(R Z5305 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,(R (R Z6901 u70 70) u82 82),Z1871,Z1871⟩,(R u63 Z3023 63),Z3882⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5781 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7165 u108 108) u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u94 Z3219 94),Z4322⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4742 u38 38) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z6226 u82 82) u118 118),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u49 Z2609 49),(R (R Z7433 u28 28) u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3495⟩,⟨⟨Z353,(R (R Z5028 u38 38) u76 76),Z353,Z353⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6754 u82 82) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2852 127),Z3735⟩,⟨⟨(R u79 Z646 79),(R Z5548 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1923,(R (R Z6969 u70 70) u118 118),Z1923,Z1923⟩,Z3079,Z4042⟩,⟨⟨Z934,(R Z5816 u38 38),Z934,Z934⟩,⟨(R Z2344 u111 111),(R (R Z7199 u82 82) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3253 127),(R Z4430 u36 36)⟩⟩,⟨⟨⟨Z153,Z4821,Z153,Z153⟩,⟨Z1369,(R (R Z6454 u28 28) u98 98),Z1369,Z1369⟩,⟨(R Z2668 u36 36),(R Z7626 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3560⟩,⟨⟨(R u65 Z437 65),(R Z5151 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6806 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2932 49),Z3793⟩,⟨⟨(R u94 Z713 94),(R Z5599 u38 38),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R Z7038 u82 82) u85 85),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,Z3119,(R Z4114 u76 76)⟩,⟨⟨(R (R Z991 u24 24) u28 28),(R Z5962 u82 82),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u112 Z2390 112),(R (R Z7237 u28 28) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 (R u112 Z3293 112) 127),Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4600 u38 38),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z6078 u70 70),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u113 Z2529 113),(R (R Z7295 u28 28) u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3365⟩,⟨⟨Z218,(R Z4919 u76 76),Z218,Z218⟩,⟨(R (R Z1445 u76 76) u84 84),Z6599,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2719 49),(R Z7686 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩,⟨⟨(R u106 Z504 106),(R (R Z5272 u36 36) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1812,(R Z6875 u108 108),Z1812,Z1812⟩,Z2992,Z3862⟩,⟨⟨Z758,(R (R Z5753 u36 36) u38 38),Z758,Z758⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z7105 u118 118),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,Z3177,(R Z4211 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1282,(R Z6163 u118 118),Z1282,Z1282⟩,⟨(R u49 Z2546 49),(R Z7389 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩,⟨⟨(R u15 Z317 15),(R (R Z5003 u38 38) u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6731 u82 82),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u63 Z2821 63),Z3690⟩,⟨⟨Z578,(R Z5455 u38 38),Z578,Z578⟩,⟨(R Z1896 u38 38),(R (R Z6913 u70 70) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3045 127),Z3923⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5790 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z7175 u82 82),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,(R u63 Z3235 63),Z4338⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4748 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1321 94),(R Z6246 u28 28),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2622 113),(R (R Z7480 u85 85) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3510⟩,⟨⟨(R Z374 u24 24),(R Z5054 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z6763 u82 82),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,(R u40 Z2862 40),Z3745⟩,⟨⟨(R u79 Z660 79),(R Z5554 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R Z6979 u28 28) u70 70),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,Z3092,(R Z4070 u76 76)⟩,⟨⟨Z941,Z5827,Z941,Z941⟩,⟨Z2358,(R (R Z7217 u82 82) u98 98),Z2358,Z2358⟩,(R u127 Z3259 127),Z4438⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4840 u38 38),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1376,(R Z6490 u28 28),Z1376,Z1376⟩,⟨Z2679,(R (R Z7644 u28 28) u98 98),Z2679,Z2679⟩,Z3575⟩,⟨⟨(R u65 Z447 65),(R Z5157 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6819 u28 28) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2947 113),Z3813⟩,⟨⟨(R u15 Z730 15),(R Z5669 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2104 u42 42),(R (R Z7051 u82 82) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3123 u108 108),Z4130⟩,⟨⟨Z1037,Z6007,Z1037,Z1037⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u112 Z3298 112) 127),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4604 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6095 u70 70) u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u113 Z2533 113),(R Z7320 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3376⟩,⟨⟨Z249,(R (R Z4935 u76 76) u84 84),Z249,Z249⟩,⟨(R Z1471 u30 30),(R Z6703 u118 118),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2755,(R Z7745 u98 98),Z2755,Z2755⟩,Z3642⟩,⟨⟨(R u15 Z513 15),(R (R Z5279 u38 38) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1817,Z6882,Z1817,Z1817⟩,Z3002,Z3868⟩,⟨⟨(R u15 Z763 15),(R (R Z5759 u36 36) u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2193,(R Z7110 u28 28),Z2193,Z2193⟩,(R Z3199 u30 30),(R (R Z4219 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4726,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1287,(R (R Z6175 u82 82) u85 85),Z1287,Z1287⟩,⟨(R u49 Z2550 49),(R (R Z7411 u28 28) u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3463⟩,⟨⟨(R u79 Z331 79),(R (R Z5018 u36 36) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1553,(R Z6738 u98 98),Z1553,Z1553⟩,(R u127 Z2834 127),Z3696⟩,⟨⟨(R Z589 u28 28),(R Z5480 u38 38),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1906,(R Z6919 u70 70),Z1906,Z1906⟩,(R u127 Z3056 127),Z3990⟩,⟨⟨(R Z885 u22 22),(R Z5802 u38 38),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2316,(R Z7182 u82 82),Z2316,Z2316⟩,(R u63 Z3241 63),Z4362⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1333 94),(R (R Z6302 u28 28) u85 85),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2633 113),(R Z7575 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3522⟩,⟨⟨Z406,(R Z5071 u84 84),Z406,Z406⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6774 u108 108),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u88 Z2892 88),Z3763⟩,⟨⟨Z682,Z5564,Z682,Z682⟩,⟨Z2003,(R (R Z6998 u70 70) u98 98),Z2003,Z2003⟩,Z3099,(R (R Z4085 u38 38) u76 76)⟩,⟨⟨(R Z965 u84 84),Z5854,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u112 Z2377 112),(R (R (R Z7228 u28 28) u82 82) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3265 63),Z4470⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4866 u36 36),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1388,(R Z6547 u98 98),Z1388,Z1388⟩,⟨Z2687,(R (R (R Z7650 u28 28) u98 98) u118 118),Z2687,Z2687⟩,Z3595⟩,⟨⟨Z455,(R Z5163 u38 38),Z455,Z455⟩,⟨Z1785,(R (R Z6824 u28 28) u108 108),Z1785,Z1785⟩,(R u113 Z2956 113),Z3823⟩,⟨⟨(R u15 Z737 15),(R (R Z5708 u36 36) u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2112 106),(R Z7056 u28 28),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3127 63),(R Z4153 u38 38)⟩,⟨⟨(R Z1048 u22 22),(R Z6023 u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R Z7264 u82 82),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,Z3320,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4618 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1241,(R Z6103 u82 82),Z1241,Z1241⟩,⟨(R u113 Z2538 113),Z7331,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3408⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4970 u38 38) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1499 u85 85),(R Z6713 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7763 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3649⟩,⟨⟨(R u15 Z530 15),(R (R Z5284 u38 38) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6888 u70 70),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u106 Z3007 106),Z3878⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5767 u36 36),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2229,(R Z7117 u28 28),Z2229,Z2229⟩,(R u94 Z3210 94),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R Z4737 u76 76),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1298,(R (R Z6187 u28 28) u82 82),Z1298,Z1298⟩,⟨Z2594,(R (R Z7426 u28 28) u85 85),Z2594,Z2594⟩,Z3488⟩,⟨⟨(R u79 Z341 79),(R (R Z5023 u38 38) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6748 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2846 127),Z3719⟩,⟨⟨(R u15 Z621 15),Z5536,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1918,(R (R (R Z6934 u28 28) u70 70) u85 85),Z1918,Z1918⟩,(R u127 Z3063 127),(R Z4012 u36 36)⟩,⟨⟨(R Z889 u22 22),(R Z5808 u38 38),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2327,(R Z7187 u82 82),Z2327,Z2327⟩,(R u127 Z3248 127),(R Z4386 u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4804 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1361,(R Z6346 u85 85),Z1361,Z1361⟩,⟨Z2645,(R Z7596 u98 98),Z2645,Z2645⟩,Z3539⟩,⟨⟨(R u1 Z420 1),(R Z5118 u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6783 u85 85) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2920 49),Z3773⟩,⟨⟨(R Z695 u30 30),Z5579,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7033 u70 70),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3110,(R Z4090 u76 76)⟩,⟨⟨Z973,(R Z5887 u82 82),Z973,Z973⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R (R Z7233 u28 28) u82 82) u108 108),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,(R u63 Z3271 63),Z4506⟩⟩,⟨⟨⟨Z194,(R Z4871 u38 38),Z194,Z194⟩,⟨Z1393,(R Z6559 u98 98),Z1393,Z1393⟩,⟨(R Z2697 u84 84),(R (R Z7662 u28 28) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3615⟩,⟨⟨Z470,Z5178,Z470,Z470⟩,⟨(R Z1789 u36 36),(R (R Z6843 u98 98) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2966,Z3842⟩,⟨⟨(R u79 Z743 79),(R Z5719 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z2168 106),Z7067,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3152 127),Z4166⟩,⟨⟨Z1148,(R Z6031 u70 70),Z1148,Z1148⟩,⟨(R u49 Z2510 49),(R (R Z7284 u82 82) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324,(R Z4577 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20194 ok20194)
