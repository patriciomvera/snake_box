import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s22465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848737299611694) (lf 57349) (lf 57349)) (node (lf 1368229) (lf 1080963973643927606) (lf 1368229) (lf 1368229)) (node (lf 102157552558725185994768402) (lf 6272631650169745866760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846119099) (lf 9002920938456868274236) (lf 16846119099) (lf 16846119099))) (node (node (lf 13490004101) (lf 136352529055828) (lf 13490004101) (lf 13490004101)) (node (lf 7852236851) (lf 1117010363385823316) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139091) (lf 8117396131735627300876) (lf 138003542139091) (lf 138003542139091)) (lf 3318163)) (node (node (lf 1220629) (lf 5637505048) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 909832138022010900) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369543845) (lf 7969840197942238478356) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 121508719763613) (lf 8043708243428550230044) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027664488512300269574) (lf 1098983324787834936) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007157) (lf 9002983975657512042532) (lf 2007157) (lf 2007157)) (lf 107212048072720))) (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 927847081992372288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158341) (lf 7969876220142187741192) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249050813) (lf 972885278631592004) (lf 17249050813) (lf 17249050813))) (node (node (lf 7453250302387237781643) (lf 109960826650640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 860264503768612872) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 9002893890470824935436) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 12282159251) (lf 963875879145439256) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 882810541331480612) (lf 8389107741) (lf 8389107741)) (node (lf 1958123) (lf 9002920916466635718676) (lf 1958123) (lf 1958123)) (lf 3391835)) (node (node (lf 778255) (lf 864793387331960876) (lf 778255) (lf 778255)) (node (lf 119310502125705) (lf 972885278027612228) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023543) (lf 7969822195638356869162) (lf 2023543) (lf 2023543)) (lf 13423370264))) (node (node (node (lf 10000375941) (lf 107215269298240) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 1117005970708299854) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 8117234002149041668108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138689183988937637950)) (node (node (lf 5301985295) (lf 1116971880478507024) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 666609717040283660) (lf 1515577) (lf 1515577)) (node (lf 17181671584) (lf 7231862348601457147924) (lf 17181671584) (lf 17181671584)) (lf 3457325)) (node (node (lf 3959660571) (lf 138546787287064) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 860290894061338662) (lf 1581247) (lf 1581247)) (node (lf 16913400036) (lf 7748398213060121411620) (lf 16913400036) (lf 16913400036)) (lf 3408249)) (node (node (lf 4362346525) (lf 138551887888428) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 1098989372571549770) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528306077785) (lf 9002956961756329164850) (lf 66528306077785) (lf 66528306077785)) (lf 927831143905607708))) (node (node (node (lf 11208351879) (lf 113260637093966) (lf 11208351879) (lf 11208351879)) (node (lf 3959840787) (lf 1135043458961997944) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603545) (lf 6936723446222775697420) (lf 48934106603545) (lf 48934106603545)) (lf 8657969217)) (node (node (lf 720655664502898824) (lf 9298086833846011674640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 972854491702034444) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 7453286327881157722132) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 85837127537679366701088780) (lf 9150422815860589019164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 882803389875388466) (lf 565315) (lf 565315)) (node (lf 8657969257) (lf 7231970443788607258660) (lf 8657969257) (lf 8657969257)) (lf 3506559)) (node (node (lf 1400995) (lf 1080973873409556526) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 5460866824533992112136) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315055288) (lf 9002902921859335503928) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 13423370284)))) (node (node (node (node (lf 1138821) (lf 981880387217866798) (lf 1138821) (lf 1138821)) (node (lf 1515685) (lf 9150449853951027707962) (lf 1515685) (lf 1515685)) (node (lf 120410953375891) (lf 7969732104954111623176) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227619388) (lf 1098981670956892220) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5033271307) (lf 1117010368419266646) (lf 5033271307) (lf 5033271307)) (node (lf 4094107685) (lf 1135039055815114836) (lf 4094107685) (lf 4094107685)) (node (lf 1126020867820241098) (lf 7305757406889440149516) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326217)) (node (node (lf 5704458261) (lf 138546786959384) (lf 5704458261) (lf 5704458261)) (node (lf 4094124061) (lf 972882532805312532) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 7453367392674450538516) (lf 16040911047) (lf 16040911047)) (lf 3260753)) (node (node (lf 121508719730829) (lf 963856087936303132) (lf 121508719730829) (lf 121508719730829)) (node (lf 127007486189767) (lf 909830485197799484) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389599349) (lf 9002812839971183280166) (lf 8389599349) (lf 8389599349)) (lf 1116982327450206224))) (node (node (node (lf 1409359877) (lf 109964250529850) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 9298086860234290741312) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672078421) (lf 9002920909869565952008) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980353213) (lf 7748542346939895201862) (lf 16980353213) (lf 16980353213))) (node (node (lf 3020038157) (lf 1080943082922508304) (lf 3020038157) (lf 3020038157)) (node (lf 135802102669491) (lf 738665112055087112) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 8117477196528920117260) (lf 14832853149) (lf 14832853149)) (lf 3490079)) (node (node (lf 14429905047) (lf 117661166649368) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 909832139095752740) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943819) (lf 9002956945263654748180) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 1319055) (lf 1116994970222805036) (lf 1319055) (lf 1319055)) (node (lf 110514207752328) (lf 1098986074036666436) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986667575) (lf 846770195413827626) (lf 7986667575) (lf 7986667575)) (lf 117660831105048))) (node (node (node (lf 13221666949) (lf 1080971125838446656) (lf 13221666949) (lf 13221666949)) (node (lf 1581231) (lf 131954818023508) (lf 1581231) (lf 1581231)) (node (lf 135804250415303) (lf 6567779557548658819084) (lf 135804250415303) (lf 135804250415303)) (lf 2105535)) (node (node (lf 13892706439) (lf 7600923328666862616592) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 860280996711710732) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 738671709728833556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440943)) (node (node (lf 10537361547) (lf 819740897712635932) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 1098983323579875366) (lf 1581121) (lf 1581121)) (node (lf 7449960527) (lf 9002776810074652622884) (lf 7449960527) (lf 7449960527)) (lf 3539321)) (node (node (lf 10805813393) (lf 136347495596076) (lf 10805813393) (lf 10805813393)) (node (lf 614413) (lf 115455701016658) (lf 614413) (lf 614413)) (node (lf 113643749955258445145505848) (lf 7231970454783723536440) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981891931620196380))) (node (node (node (lf 13356032135) (lf 981897981551394894) (lf 13356032135) (lf 13356032135)) (node (lf 133603213598867) (lf 1117005965339295822) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549287205854937112) (lf 7969759128750899150860) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 17249050817)) (node (node (lf 5570207763) (lf 1116971880478834704) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 1098983321835044876) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 6936804515414115024916) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 85837127663781805736230924) (lf 7896071240443822080028) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 945860937054306354) (lf 1614019) (lf 1614019)) (node (lf 1990771) (lf 846766896878944292) (lf 1990771) (lf 1990771)) (lf 89619861536784)) (node (node (lf 10773348923200854310916) (lf 1080959575597416494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130855776895118) (lf 6936606350433440595976) (lf 130855776895118) (lf 130855776895118)) (node (lf 8389615723) (lf 9002956965054864048184) (lf 8389615723) (lf 8389615723)) (lf 119859854393388)))) (node (node (node (node (lf 1138823) (lf 1116999921649516590) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1080966172667183162) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 6936741458422261956616) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025498824769596) (lf 8117477227315245695044) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10403029131) (lf 1135026965952036954) (lf 10403029131) (lf 10403029131)) (node (lf 7852204069) (lf 9150666042126304673878) (lf 7852204069) (lf 7852204069)) (node (lf 1126020317460381850) (lf 8117414146134136815628) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408153)) (node (node (lf 10470203538) (lf 864791188308672536) (lf 10470203538) (lf 10470203538)) (node (lf 4362575917) (lf 81370840555540) (lf 4362575917) (lf 4362575917)) (node (lf 15503777959) (lf 882786897804951572) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 8117414157133615939724) (lf 8855401011470265925660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 990896933999181884) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104933028083) (lf 9002857875967457067046) (lf 139104933028083) (lf 139104933028083)) (lf 10939105304))) (node (node (node (lf 2483134469) (lf 981886984287633466) (lf 2483134469) (lf 2483134469)) (node (lf 1351112876580225060) (lf 1135012667535818816) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327672045637) (lf 9002983960264349253640) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056879) (lf 9002983996548232970314) (lf 1056879) (lf 1056879))) (node (node (lf 702640716170477700) (lf 900805697044971536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418983) (lf 860290892048072712) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 9002956940865608237068) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 31337759285257) (lf 963883575726948376) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 972882533879054372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15772246187) (lf 9003001981259928535060) (lf 15772246187) (lf 15772246187)) (lf 3211625)) (node (node (lf 1564827) (lf 963875879145439276) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 990900776048754758) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 9002839868166017318962) (lf 16712130743) (lf 16712130743)) (lf 85766403620892))) (node (node (node (lf 1006706695) (lf 113263121031246) (lf 1006706695) (lf 1006706695)) (node (lf 1581201) (lf 1080981571735781462) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 7305649320498383061004) (lf 118211661586583) (lf 118211661586583)) (lf 2023615)) (node (node (lf 1140957193) (lf 109960827142160) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 860290892316508172) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 7748380189865518874644) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 14698111123) (lf 927827290380140572) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 882810541734133802) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194319) (lf 7969795170742057713700) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 1319057) (lf 1135024762163740716) (lf 1319057) (lf 1319057)) (node (lf 761925) (lf 118754235899992) (lf 761925) (lf 761925)) (node (lf 141303956283609) (lf 9002857885863061717048) (lf 141303956283609) (lf 141303956283609)) (lf 95668450738220))) (node (node (node (lf 13745036271621) (lf 1117005970372755534) (lf 13745036271621) (lf 13745036271621)) (node (lf 1089973376418857106) (lf 9298122896727891165262) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136903762043081) (lf 6789203536828359393292) (lf 136903762043081) (lf 136903762043081)) (lf 2105585)) (node (node (lf 12013707411) (lf 9150666003643397701648) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 860278798225293332) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 7748461254658811691028) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 103914386186381) (lf 109961632448540) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1098983324385181746) (lf 1613893) (lf 1613893)) (node (lf 16846332147) (lf 7969876235535350530084) (lf 16846332147) (lf 16846332147)) (lf 783715955024183312)) (node (node (lf 30239724199943) (lf 7600923349557583544374) (lf 30239724199943) (lf 30239724199943)) (node (lf 647185) (lf 6567707497755597504520) (lf 647185) (lf 647185)) (node (lf 16980599027) (lf 7453367414664683094076) (lf 16980599027) (lf 16980599027)) (lf 819750800632234030)))) (node (node (node (node (lf 1204363) (lf 864791194952532022) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 981894682815184960) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 7231970428395444469768) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980598973) (lf 8117513256112264724548) (lf 16980598973) (lf 16980598973))) (node (node (lf 13624270987) (lf 702640708586242064) (lf 13624270987) (lf 13624270987)) (node (lf 7852236821) (lf 105014367084580) (lf 7852236821) (lf 7852236821)) (node (lf 8389369947) (lf 7748515293456293724172) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 1237015) (lf 1116992771199516696) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 860280998322323492) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361844068098150) (lf 7748542319452104507412) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3178841)) (node (node (lf 221207) (lf 837769590141796396) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 891820484734795844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138555110105330) (lf 6789203553321033809962) (lf 138555110105330) (lf 138555110105330)) (lf 107214597963800))) (node (node (node (lf 4630814725) (lf 1135009371618508858) (lf 4630814725) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 113263120121934) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762089264516544363790356) (lf 6936642381429482881036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007711) (lf 1098993765584797778) (lf 1007711) (lf 1007711))) (node (node (lf 85771370446980) (lf 819734300642869264) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651925158) (lf 972852292678778888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836769) (lf 1098955282677825548) (lf 14832836769) (lf 14832836769)) (lf 3309863)) (node (node (lf 84628054144109948558278664) (lf 1135020364117164056) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 532543) (lf 90166933577764) (lf 532543) (lf 532543)) (node (lf 138554573144292) (lf 6567806592340562624548) (lf 138554573144292) (lf 138554573144292)) (lf 3482023)) (node (node (lf 855771900466610318) (lf 13422460972) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 129207314800843) (lf 945866978798223434) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 9002893911361545863218) (lf 16577781943) (lf 16577781943)) (lf 878301993364799516))) (node (node (node (lf 9597689991) (lf 119860190535770) (lf 9597689991) (lf 9597689991)) (node (lf 131954281660560) (lf 1117012567778066522) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108004270018969750) (lf 8117306059743079727116) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8658067569)) (node (node (lf 88520417976457) (lf 1117002668415320080) (lf 88520417976457) (lf 88520417976457)) (node (lf 136902151184567) (lf 891789698409218060) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 9002776801278559600660) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 1116978477548273692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559293) (lf 860288695843356722) (lf 17248559293) (lf 17248559293)) (node (lf 16040911023) (lf 7453313358275015016484) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 319523) (lf 1135043453861691436) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1098999268176199772) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284696) (lf 8117450199120411656248) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 102265520603180))) (node (node (node (lf 1188963496839159812) (lf 119859854393428) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3825623061) (lf 9298239990318203011150) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 6936804511016068513804) (lf 51133398278219) (lf 51133398278219)) (lf 3195139)) (node (node (lf 12013756563) (lf 1080949679992307736) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 846758100181942292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876165) (lf 9002839851673342902292) (lf 1876165) (lf 1876165)) (lf 3162439)) (node (node (lf 103914654638229) (lf 1117002669220626460) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 909832140437930040) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577880243) (lf 9002920925262728740900) (lf 16577880243) (lf 16577880243)) (lf 878307490117713936)) (node (node (lf 12282355879) (lf 1080973873946427446) (lf 12282355879) (lf 12282355879)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 882808888037507132) (lf 16846315739) (lf 16846315739)) (lf 878307492130979886))))) (node (node (node (node (node (lf 155655) (lf 95668451049518) (lf 155655) (lf 155655)) (node (lf 1515687) (lf 1116992771199762486) (lf 1515687) (lf 1515687)) (node (lf 102158438020455122562727954) (lf 6936714436824497684488) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298289549712696230074) (lf 9002956967253887303740) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13490069641) (lf 138551552344148) (lf 13490069641) (lf 13490069641)) (node (lf 3422855189) (lf 1135024762163740756) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139083) (lf 828739304229896204) (lf 138003542139083) (lf 138003542139083)) (lf 3178761)) (node (node (lf 15944596496389) (lf 117653515894808) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738222026781) (lf 909808494965243924) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 8117414150532183326740) (lf 7047274567) (lf 7047274567)) (lf 3195211)) (node (node (lf 103914386137229) (lf 8855364982673246896156) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 882810542942093372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867123) (lf 1098968476817358884) (lf 68727597867123) (lf 68727597867123)) (lf 981874338628845584))) (node (node (node (lf 7158066364012550996100) (lf 1116999922186387510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 7896134310629814681664) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 9002893888271801679880) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549853) (lf 9002983993249698086980) (lf 16980549853) (lf 16980549853))) (node (node (lf 1155085) (lf 927820693310210064) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 860268901815189512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 9002902897670079692812) (lf 68725718556701) (lf 68725718556701)) (lf 3359007)) (node (node (lf 14429642899) (lf 1116998268757737496) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 882795693293994020) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056427) (lf 7969939277134040809492) (lf 2056427) (lf 2056427)) (lf 3490139)) (node (node (lf 86441664369572614215221262) (lf 109963645501484) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502109321) (lf 990899676537126980) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 9002839863767970807850) (lf 8121147479) (lf 8121147479)) (lf 113260637044760))) (node (node (node (lf 11074117765) (lf 963875884313002048) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 1135020369217814606) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 666609717644263436) (lf 119311441748167) (lf 119311441748167)) (lf 2105595)) (node (node (lf 9731956875) (lf 7084369458605781860368) (lf 9731956875) (lf 9731956875)) (node (lf 4362543159) (lf 860277698176778252) (lf 4362543159) (lf 4362543159)) (node (lf 17181638816) (lf 7453223277486374420500) (lf 17181638816) (lf 17181638816)) (lf 3506477)) (node (node (lf 6107144219) (lf 981902372551442456) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 882810541465698342) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 7969759141945038684196) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 2214797329) (lf 1080977167783411756) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 1098989367538212938) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528306077753) (lf 9002983983354093436978) (lf 66528306077753) (lf 66528306077753)) (lf 927848736091652124))) (node (node (node (lf 13355835527) (lf 113262784577614) (lf 13355835527) (lf 13355835527)) (node (lf 63225878470707) (lf 963883575726997582) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882073) (lf 6936741460621285212172) (lf 66526426882073) (lf 66526426882073)) (lf 17249050873)) (node (node (lf 1204243) (lf 963849490866536464) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 990868890211549196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 7969795161945964691476) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 891817741525762098) (lf 581699) (lf 581699)) (node (lf 1657395039200723048) (lf 7453331372673524531236) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539327)) (node (node (lf 1466531) (lf 927837186387722286) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 6051162634893771505672) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153058410180837560) (lf 7969903268128231079992) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 10939433004)))) (node (node (node (node (lf 1204357) (lf 1080959579020197934) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 9298023806540972556346) (lf 1351817) (lf 1351817)) (node (lf 1089990970954113218) (lf 8117306057544056471560) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792889672658288700) (lf 7969885260326791331908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2885902347) (lf 1135024764781297750) (lf 2885902347) (lf 2885902347)) (node (lf 4094107669) (lf 1135043453861691476) (lf 4094107669) (lf 4094107669)) (node (lf 990912328639266970) (lf 7453331359479384997900) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457297)) (node (node (lf 5704491029) (lf 819750793317302296) (lf 5704491029) (lf 5704491029)) (node (lf 8389107771) (lf 972858889748545556) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 7748515297854340235284) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 6936696433977169445004) (lf 1080949679992766492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113812943986823) (lf 945860937725395004) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121131093) (lf 7969822193439333613606) (lf 8121131093) (lf 8121131093)) (lf 1116999919636250640))) (node (node (node (lf 2483101701) (lf 102265520816186) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 963875879145603136) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610181) (lf 7969939270536971042824) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445872513900345000124) (lf 8117513259410799607882) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3020136461) (lf 1116971880478343184) (lf 3020136461) (lf 3020136461)) (node (lf 101717107859607) (lf 860280996443275272) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 909804097522712588) (lf 139103053766813) (lf 139103053766813)) (lf 3522847)) (node (node (lf 963870385950048390) (lf 119860189937688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472861) (lf 909817291058266148) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943787) (lf 8117540251321749930004) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 1564833) (lf 1135009369000722476) (lf 1564833) (lf 1564833)) (node (lf 972888033719779464) (lf 1098986069003329604) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130803) (lf 9002857878166480322602) (lf 16712130803) (lf 16712130803)) (lf 136352529055768))) (node (node (node (lf 13221798021) (lf 1116999922857476160) (lf 13221798021) (lf 13221798021)) (node (lf 1433745) (lf 136352864600148) (lf 1433745) (lf 1433745)) (node (lf 119311441649815) (lf 6789140486433576091660) (lf 119311441649815) (lf 119311441649815)) (lf 2056439)) (node (node (lf 13892968591) (lf 7896071233846752313360) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 860285394758287372) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 12550643867) (lf 837755296490553372) (lf 12550643867) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 860285396771553322) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449731119) (lf 6789203550022498926628) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 12953329821) (lf 138546787287084) (lf 12953329821) (lf 12953329821)) (node (lf 6241738821) (lf 1098993770618060882) (lf 6241738821) (lf 6241738821)) (node (lf 136905775554777) (lf 7453331383668640809016) (lf 136905775554777) (lf 136905775554777)) (lf 1080971123422527516))) (node (node (node (lf 7305658333200028598407) (lf 1080977171206242382) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837769598262853778) (lf 1135020364117213262) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486510616) (lf 8117333081340843999244) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 17249018097)) (node (node (lf 5570453523) (lf 8043744265628499492880) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 1098955282677751820) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 7231952420594004721684) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 972882534818578482) (lf 1630403) (lf 1630403)) (node (lf 7852679251) (lf 9002857874867945439268) (lf 7852679251) (lf 7852679251)) (lf 734172510832263184)) (node (node (lf 15369281669) (lf 1116988373153251374) (lf 15369281669) (lf 15369281669)) (node (lf 130855776862350) (lf 7231754255613330292744) (lf 130855776862350) (lf 130855776862350)) (node (lf 8389615707) (lf 8117540271112959230008) (lf 8389615707) (lf 8389615707)) (lf 136350381572140)))) (node (node (node (node (lf 1204359) (lf 1135002774548742190) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 927851487286640704) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 7969795155348894924808) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599029) (lf 909834883848290372) (lf 16980599029) (lf 16980599029))) (node (node (lf 11476770955) (lf 1117024659922944112) (lf 11476770955) (lf 11476770955)) (node (lf 7852204053) (lf 9298239994716249522262) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 846753702739410956) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 10000416900) (lf 109963377033240) (lf 10000416900) (lf 10000416900)) (node (lf 4362575901) (lf 1098983322371915796) (lf 4362575901) (lf 4362575901)) (node (lf 1108016365720617126) (lf 9002893894868871446548) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359063)) (node (node (lf 270363) (lf 9150548916650155622428) (lf 270363) (lf 270363)) (node (lf 8486466157489772093634) (lf 990895278490615868) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104933028069) (lf 7748515307749944885286) (lf 139104933028069) (lf 139104933028069)) (lf 13086588952))) (node (node (node (lf 4630618117) (lf 981891933633462330) (lf 4630618117) (lf 4630618117)) (node (lf 1351112876580225036) (lf 8043744292016778559552) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132995510293) (lf 9003001974662858768392) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056863) (lf 1098989367538286666) (lf 1056863) (lf 1056863))) (node (node (lf 702640716170477700) (lf 7600761199080276983824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418967) (lf 882810539452432392) (lf 135801968418967) (lf 135801968418967)) (node (lf 778327) (lf 8117540246923703418892) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 48929945329673) (lf 981897974504865816) (lf 48929945329673) (lf 48929945329673)) (node (lf 1135012671898730652) (lf 990896932388569124) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980517099) (lf 1098959680724336660) (lf 16980517099) (lf 16980517099)) (lf 3309929)) (node (node (lf 1237135) (lf 1080969471201902636) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 108858631249990) (lf 6107553867) (lf 6107553867)) (node (lf 16577880279) (lf 7231970451485188653106) (lf 16577880279) (lf 16577880279)) (lf 783715955829489692))) (node (node (node (lf 2617319431) (lf 13423108180) (lf 2617319431) (lf 2617319431)) (node (lf 1974465) (lf 1117010368754810966) (lf 1974465) (lf 1974465)) (node (lf 1108004270019068102) (lf 7453223273088327909388) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1958079)) (node (node (lf 10035172900632860393480) (lf 963880281084444688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120639513) (lf 846753702135431180) (lf 8120639513) (lf 8120639513)) (node (lf 1876131) (lf 9002758786880050085908) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 12550627467) (lf 85767544471580) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 882798991828877354) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943823) (lf 801730900605157412) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 1581217) (lf 1080983764853276716) (lf 1581217) (lf 1581217)) (node (lf 565261) (lf 1098997069152944216) (lf 565261) (lf 565261)) (node (lf 141303956283577) (lf 7453367412465659838520) (lf 141303956283577) (lf 141303956283577)) (lf 107214061027372))) (node (node (node (lf 1188959098322862084) (lf 1135020366734786638) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929061901273685835922) (lf 9150566958536455831630) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885001) (lf 6936777489418304241676) (lf 16711885001) (lf 16711885001)) (lf 2105537)) (node (node (lf 14161191059) (lf 85764859985944) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 860285395295158292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 7969822183543728963604) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 121506572230797) (lf 963880281889751068) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 860290895269298232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662547) (lf 882795693897973796) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816)) (node (node (lf 10847144912193109418018) (lf 864791189650931766) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7583948817) (lf 6789068426640514777096) (lf 7583948817) (lf 7583948817)) (node (lf 16980599019) (lf 7748515319844572790844) (lf 16980599019) (lf 16980599019)) (lf 837765199141748782)))) (node (node (node (node (lf 1335435) (lf 878307492667850806) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1080973874617516096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 7969840191345168711688) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249050869) (lf 945863680867319876) (lf 17249050869) (lf 17249050869))) (node (node (lf 11476885643) (lf 79167790186512) (lf 11476885643) (lf 11476885643)) (node (lf 7852040213) (lf 107764958093380) (lf 7852040213) (lf 7852040213)) (node (lf 6241869853) (lf 7969876222341210996748) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 3691192343) (lf 109964048203800) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 860285396368900132) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361844068098148) (lf 7969903248337021779988) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3211609)) (node (node (lf 221199) (lf 864791188308672556) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 909834889686761540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355885498596) (lf 6936777505910978658346) (lf 136355885498596) (lf 136355885498596)) (lf 102265520603160))) (node (node (node (lf 9463472261) (lf 109964250579008) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 963883583377424462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 9003002018643323879512) (lf 974959) (lf 974959))) (node (node (lf 85771571798148) (lf 864770297587662864) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361651925142) (lf 74773770788872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181671640) (lf 6567779561946705330196) (lf 17181671640) (lf 17181671640)) (lf 3162411)) (node (node (lf 84628054252200188107210772) (lf 117653516222488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516155) (lf 1098983323445657636) (lf 516155) (lf 516155)) (node (lf 16108044516) (lf 6789167521225479897124) (lf 16108044516) (lf 16108044516)) (lf 3539313)) (node (node (lf 1318945) (lf 119860189937708) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 972888576562495562) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577650871) (lf 9002902918560800620594) (lf 16577650871) (lf 16577650871)) (lf 837759151358033948))) (node (node (node (lf 10134560903) (lf 119860190797914) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1135026966287581274) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 738667311682322444) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658067521)) (node (node (lf 9731940489) (lf 927820693713305616) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 909804096918732812) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 6789203541226405904404) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 1286173) (lf 1134992876326191132) (lf 1286173) (lf 1286173)) (node (lf 12953526433) (lf 860290894866645042) (lf 12953526433) (lf 12953526433)) (node (lf 16040714415) (lf 7969822192339821985828) (lf 16040714415) (lf 16040714415)) (lf 3359103)) (node (node (lf 352291) (lf 837765193840148526) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 1098999263142862940) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 9002893914660080746552) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 102259078152236))) (node (node (node (lf 9731907719) (lf 131948912214051) (lf 9731907719) (lf 9731907719)) (node (lf 7852204083) (lf 9298276019115222040654) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357961242) (lf 7231952416195958210572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847)) (node (node (lf 14161240211) (lf 100059182366744) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 882810540257738772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876133) (lf 7231970434992514236436) (lf 1876133) (lf 1876133)) (lf 3211591)) (node (node (lf 121506840682645) (lf 1135017067730141212) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 972882535221231672) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315731) (lf 7969939285930133831716) (lf 16846315731) (lf 16846315731)) (lf 109964250185744)) (node (node (lf 12282290311) (lf 1117002670965456950) (lf 12282290311) (lf 12282290311)) (node (lf 50033618231379) (lf 7748299118475156291592) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315707) (lf 9002893916859104002108) (lf 16846315707) (lf 16846315707)) (lf 109962841055278))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061338670) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 900825491073138746) (lf 1368201) (lf 1368201)) (node (lf 102158438020456222074355730) (lf 7231862342004387381256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 9002983988851651575868) (lf 2072701) (lf 2072701))) (node (node (lf 900799099506311300) (lf 981902377450422358) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852154917) (lf 1080983764853276756) (lf 7852154917) (lf 7852154917)) (node (lf 121510733373595) (lf 9002839847275296391180) (lf 121510733373595) (lf 121510733373595)) (lf 3211529)) (node (node (lf 1946361877) (lf 131948911886360) (lf 1946361877) (lf 1946361877)) (node (lf 68723839311931) (lf 945860935041040404) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 846758100785922068) (lf 7047274535) (lf 7047274535)) (lf 3178833)) (node (node (lf 121506572181645) (lf 9150512887853136592924) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 882808887433527356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528306159701) (lf 6936741474914936373286) (lf 66528306159701) (lf 66528306159701)) (lf 1080953530431176720))) (node (node (node (lf 1089541) (lf 864793393975787578) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 8043708263219759530048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158293) (lf 7969885227341442498568) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549821) (lf 9003002007648207601732) (lf 16980549821) (lf 16980549821))) (node (node (lf 24740957921293) (lf 79170474541072) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957927) (lf 666607518017028104) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 7748542315054057996300) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 12282159239) (lf 113263120072728) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187741) (lf 891817740586237988) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925323) (lf 8117513229723985657876) (lf 1925323) (lf 1925323)) (lf 3539291)) (node (node (lf 1319067) (lf 102260219002924) (lf 1319067) (lf 1319067)) (node (lf 118760746303684) (lf 107764958167108) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147447) (lf 7969840210036866383914) (lf 8121147447) (lf 8121147447)) (lf 113262784528408))) (node (node (node (lf 13221601413) (lf 963877535526600768) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 117661166649428) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 9002677717688710758412) (lf 135804250415315) (lf 135804250415315)) (lf 2105591)) (node (node (lf 13892722831) (lf 9150404794865009737744) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 738667311078342668) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 7748371182666264117268) (lf 843877) (lf 843877)) (lf 3359023)) (node (node (lf 6107389979) (lf 1117010363385823256) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 882796792805621798) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 8117333094534983532580) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 4362346521) (lf 119852807913516) (lf 4362346521) (lf 4362346521)) (node (lf 614469) (lf 972892974609006674) (lf 614469) (lf 614469)) (node (lf 66527500640313) (lf 9003001997752602951730) (lf 66527500640313) (lf 66527500640313)) (lf 107212853379100))) (node (node (node (lf 11208417415) (lf 963883583041880142) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 981897974504915022) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426865689) (lf 7231889365801174908940) (lf 66526426865689) (lf 66526426865689)) (lf 17249050865)) (node (node (lf 1812111379) (lf 981863889644453904) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 105012756545548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 801722104512135188) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 900825489059872796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 909832140035276850) (lf 614467) (lf 614467)) (node (lf 1974511) (lf 7969840206738331500580) (lf 1974511) (lf 1974511)) (lf 95668450910254)) (node (node (lf 1351717) (lf 963865983540953134) (lf 1351717) (lf 1351717)) (node (lf 130855776895174) (lf 6272523563778688778248) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056315) (lf 8117477220718175928376) (lf 2056315) (lf 2056315)) (lf 13086916652)))) (node (node (node (node (lf 1335429) (lf 1080971124630487086) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 1080973874214862906) (lf 1515657) (lf 1515657)) (node (lf 981902380672499858) (lf 9002749773083725561864) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025499227422780) (lf 7748542345840383574084) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5033517067) (lf 1080983770423492698) (lf 5033517067) (lf 5033517067)) (node (lf 7852236857) (lf 9150566962934502342742) (lf 7852236857) (lf 7852236857)) (node (lf 1126020867820241050) (lf 7748479264659274694668) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490065)) (node (node (lf 85771907383428) (lf 95663149137944) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064438813) (lf 990873288258060308) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 7969876226739257507860) (lf 16577781959) (lf 16577781959)) (lf 3195219)) (node (node (lf 8117288054694580748428) (lf 1134992876326518812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 945859282216828988) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389566549) (lf 7231970444888118886438) (lf 8389566549) (lf 8389566549)) (lf 1134996725959720976))) (node (node (node (lf 4630585349) (lf 107214866645050) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 1080969471202066496) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972254741) (lf 9002956938666584981512) (lf 48933972254741) (lf 48933972254741)) (node (lf 1056891) (lf 9002956974950468698186) (lf 1056891) (lf 1056891))) (node (node (lf 86321394720907) (lf 702640709660016656) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669463) (lf 860285394489851912) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 9002920912068589207564) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 31337759301653) (lf 131954818023448) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565801365660) (lf 945860936114782244) (lf 105565801365660) (lf 105565801365660)) (node (lf 16846250187) (lf 9002983966861419020308) (lf 16846250187) (lf 16846250187)) (lf 3195235)) (node (node (lf 1269911) (lf 109964048203820) (lf 1269911) (lf 1269911)) (node (lf 118760746303624) (lf 909835982755938374) (lf 118760746303624) (lf 118760746303624)) (node (lf 16712130791) (lf 6936804531906789441586) (lf 16712130791) (lf 16712130791)) (lf 85764860043292))) (node (node (node (lf 7231862348606289805445) (lf 1135014321366990912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1974447) (lf 138551887888468) (lf 1974447) (lf 1974447)) (node (lf 135804250415255) (lf 6936714439023520940044) (lf 135804250415255) (lf 135804250415255)) (lf 2056431)) (node (node (lf 7600842263877932630150) (lf 9150449830861283524624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 801717705861644300) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 6936723450620822208532) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 14698127515) (lf 864776894657429532) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 860288695306485802) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194347) (lf 6936777502612443775012) (lf 16175194347) (lf 16175194347)) (lf 3219847)) (node (node (lf 1319069) (lf 1080981565829988396) (lf 1319069) (lf 1319069)) (node (lf 5033730061) (lf 1098993765584724050) (lf 5033730061) (lf 5033730061)) (node (lf 136905775554745) (lf 7748479288848530505784) (lf 136905775554745) (lf 136905775554745)) (lf 1116999920441557020))) (node (node (node (lf 1122313) (lf 1080977173353726030) (lf 1122313) (lf 1122313)) (node (lf 1089973376620322978) (lf 8043744299713359953998) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14564384969) (lf 765688909446594572) (lf 14564384969) (lf 14564384969)) (lf 2105593)) (node (node (lf 10134659219) (lf 9150548910053085855760) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 860277698713649172) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 7305739396888977145876) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 103914386186389) (lf 9298023790048298139676) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 990896933328093234) (lf 1663171) (lf 1663171)) (node (lf 7852679219) (lf 7453367401470543560740) (lf 7852679219) (lf 7852679219)) (lf 878287698908119056)) (node (node (lf 125355399856260) (lf 9150422830154240180278) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071970524325265550) (lf 9002641686692668473352) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389615675) (lf 972878681561825336) (lf 8389615675) (lf 8389615675)) (lf 136352529055788)))) (node (node (node (node (lf 1335431) (lf 837769597188259894) (lf 1335431) (lf 1335431)) (node (lf 25841543503883) (lf 109964048367680) (lf 25841543503883) (lf 25841543503883)) (node (lf 48933972369477) (lf 9002812823478508863496) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067245789) (lf 9002920942854914785348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13624254603) (lf 1117024662070427760) (lf 13624254603) (lf 13624254603)) (node (lf 4093943829) (lf 9298276023513268551766) (lf 4093943829) (lf 4093943829)) (node (lf 6241869909) (lf 9002857861673805905932) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 85771907383428) (lf 927841584031383576) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389140541) (lf 1098959680724262932) (lf 8389140541) (lf 8389140541)) (node (lf 1621357445551800420) (lf 7748524305053594992660) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424599)) (node (node (lf 270351) (lf 837765192095219756) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 105015977771068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135043461982863588) (lf 9002893904764476096550) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 95668450738200))) (node (node (node (lf 2483200005) (lf 1116994973108994106) (lf 2483200005) (lf 2483200005)) (node (lf 1351112876580175884) (lf 9150548936441364922432) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 64327672045589) (lf 6051198665889813790732) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007735) (lf 9002984000946279481426) (lf 1007735) (lf 1007735))) (node (node (lf 79174300680324) (lf 702640712344371216) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968320663) (lf 882780300131205128) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 9002983962463372509196) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 31338296188937) (lf 1080977167783411736) (lf 31338296188937) (lf 31338296188937)) (node (lf 138551150198940) (lf 990882084351082532) (lf 138551150198940) (lf 138551150198940)) (node (lf 16980517093) (lf 6272640672762163413028) (lf 16980517093) (lf 16980517093)) (lf 3342697)) (node (node (lf 1564823) (lf 1116998268757737516) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 1098987173548294214) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880247) (lf 9002857882564526833714) (lf 16577880247) (lf 16577880247)) (lf 878297595318222876))) (node (node (node (lf 4764803079) (lf 13423370324) (lf 4764803079) (lf 4764803079)) (node (lf 1974417) (lf 1135024767264325718) (lf 1974417) (lf 1974417)) (node (lf 972895731106496662) (lf 7748371178268217606156) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153058960071049406)) (node (node (lf 9731956877) (lf 981894679593959440) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 882810539720867852) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 6789167512429386874900) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 14698111115) (lf 963856087935975452) (lf 14698111115) (lf 14698111115)) (node (lf 12953559225) (lf 105014769811498) (lf 12953559225) (lf 12953559225)) (node (lf 16040943791) (lf 9002812838871671652388) (lf 16040943791) (lf 16040943791)) (lf 3441021)) (node (node (lf 1335331) (lf 1117024657037197356) (lf 1335331) (lf 1335331)) (node (lf 761869) (lf 1098997064119607384) (lf 761869) (lf 761869)) (node (lf 136905641107641) (lf 7748515317645549535288) (lf 136905641107641) (lf 136905641107641)) (lf 100066497314860))) (node (node (node (lf 1188963496369373188) (lf 117658683621460) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4094107699) (lf 9298140911126400680014) (lf 4094107699) (lf 4094107699)) (node (lf 136354006221000) (lf 8117369110137863028748) (lf 136354006221000) (lf 136354006221000)) (lf 3162371)) (node (node (lf 12013723795) (lf 864776894657298456) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 860288693830090772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 8117396136133673811988) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 121508719730843) (lf 981894680399265820) (lf 121508719730843) (lf 121508719730843)) (node (lf 125357748953282) (lf 882810542673657912) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443662515) (lf 9002893903664964468772) (lf 16443662515) (lf 16443662515)) (lf 837759150552727568)) (node (node (lf 10847144907794593103878) (lf 9150449851752004452406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 925713) (lf 6936642379230459625480) (lf 925713) (lf 925713)) (node (lf 16980599003) (lf 7969876248729490063420) (lf 16980599003) (lf 16980599003)) (lf 878304193596047406)))) (node (node (node (node (lf 1597579) (lf 109964250497078) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 1117002671636545600) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 9002857859474782650376) (lf 64327672045651) (lf 64327672045651)) (node (lf 141304224719069) (lf 9002956971651933814852) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13624369291) (lf 819734300642705424) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966112276) (lf 111063492976714) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718605853) (lf 8117450174931155845132) (lf 68725718605853) (lf 68725718605853)) (lf 3473693)) (node (node (lf 5838675991) (lf 927847081589604376) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 860288694903832612) (lf 4094009373) (lf 4094009373)) (node (lf 1925227) (lf 8117477200926966628372) (lf 1925227) (lf 1925227)) (lf 3277145)) (node (node (lf 778267) (lf 1080963973643681836) (lf 778267) (lf 778267)) (node (lf 119310502125765) (lf 909834883244310596) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554908754148) (lf 9002812842170206535722) (lf 138554908754148) (lf 138554908754148)) (lf 105564055535640))) (node (node (node (lf 10000343173) (lf 927847087293972544) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 981897981886939214) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 7453151215494289850380) (lf 48934106587207) (lf 48934106587207)) (node (lf 974943) (lf 1098999263142936668) (lf 974943) (lf 974943))) (node (node (lf 1171471) (lf 109960826814480) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 1098953083654496264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14765719712) (lf 6789140490831622602772) (lf 14765719712) (lf 14765719712)) (lf 3375405)) (node (node (lf 84628054252200188107210760) (lf 131948912214040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 1098968476817285156) (lf 516151) (lf 516151)) (node (lf 16913400042) (lf 6936741473815424745508) (lf 16913400042) (lf 16913400042)) (lf 3277173)) (node (node (lf 2214830105) (lf 131954818023468) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 990902975072010314) (lf 129207314768011) (lf 129207314768011)) (node (lf 9150697582724241866934) (lf 9002920932959310135346) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878307490923020316))) (node (node (node (lf 11208302727) (lf 131954818703472) (lf 11208302727) (lf 11208302727)) (node (lf 3959873587) (lf 1117024662405972080) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 9002749775282748817420) (lf 1777753) (lf 1777753)) (lf 8658034801)) (node (node (lf 10805715085) (lf 8043708236831480463376) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 945832893937762316) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 6936777493816350752788) (lf 1990891) (lf 1990891)) (lf 3506491)) (node (node (lf 33537050976269) (lf 7084387479601361141788) (lf 33537050976269) (lf 33537050976269)) (node (lf 9445602264933595545760) (lf 846774592856358962) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8855513644349823500462) (lf 8117396144929766834212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707)) (node (node (lf 1351843) (lf 864786791604420654) (lf 1351843) (lf 1351843)) (node (lf 7449731143) (lf 134153237332072) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 7748524324844804292664) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 105564055535660))) (node (node (node (lf 13490004103) (lf 131948912214083) (lf 13490004103) (lf 13490004103)) (node (lf 4094058533) (lf 981902372551442516) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357895706) (lf 7453313345080875483148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3285391)) (node (node (lf 14161436819) (lf 105557411594264) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 882786897200971796) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 7453331363877431509012) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 103914654638221) (lf 927827290783072284) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 990896933730746424) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 9002956954059747770404) (lf 16846315699) (lf 16846315699)) (lf 927831143100301328)) (node (node (lf 15503646887) (lf 8043708257722201391158) (lf 15503646887) (lf 15503646887)) (node (lf 50033618214931) (lf 8117233999950018412552) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250203) (lf 7969903270327254335548) (lf 16846250203) (lf 16846250203)) (lf 109964250431534))))) (node (node (node (node (node (lf 1106053) (lf 963865988708352046) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 864793388674187322) (lf 12416508041) (lf 12416508041)) (node (lf 133605361377491) (lf 7453223270889304653832) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619420) (lf 9003002003250161090620) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 2885787659) (lf 1080981571400237142) (lf 2885787659) (lf 2885787659)) (node (lf 7852154901) (lf 1117024657037197396) (lf 7852154901) (lf 7852154901)) (node (lf 138003407855819) (lf 7231970430594467725324) (lf 138003407855819) (lf 138003407855819)) (lf 3293449)) (node (node (lf 46731190542357) (lf 136347495268376) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 945837291984273428) (lf 4094124077) (lf 4094124077)) (node (lf 6912794663) (lf 9002857866071852417044) (lf 6912794663) (lf 6912794663)) (lf 3211601)) (node (node (lf 121508719730837) (lf 9298086840443081441308) (lf 121508719730837) (lf 121508719730837)) (node (lf 118211393167559) (lf 891817742196850748) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727597867093) (lf 6936777503711955402790) (lf 68727597867093) (lf 68727597867093)) (lf 1080971122617221136))) (node (node (node (lf 872488965) (lf 878307492936286266) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 9150512907644345892928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 7969903241739952013320) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664395965) (lf 1098986069003403332) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1946296333) (lf 963849490866044944) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957911) (lf 860277697908342792) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 7969903243938975268876) (lf 16980353243) (lf 16980353243)) (lf 3440927)) (node (node (lf 14429642887) (lf 13422460952) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472891) (lf 891802892548751396) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925291) (lf 945837292588253204) (lf 1925291) (lf 1925291)) (lf 3318163)) (node (node (lf 1319063) (lf 1080966172666970156) (lf 1319063) (lf 1319063)) (node (lf 972888033719779464) (lf 107759119622212) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798679) (lf 8117414162626811232298) (lf 7986798679) (lf 7986798679)) (lf 117658683621400))) (node (node (node (lf 11074183301) (lf 981891934036115520) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 119860189937748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 6125057699778824273932) (lf 119311441748119) (lf 119311441748119)) (lf 2105583)) (node (node (lf 13892706443) (lf 900825488254566416) (lf 13892706443) (lf 13892706443)) (node (lf 8120639543) (lf 860278797688422412) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 7969732111551181389844) (lf 876647) (lf 876647)) (lf 3408175)) (node (node (lf 10537361555) (lf 783712100156801052) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 990896932522786854) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 765702103586127908) (lf 7584210991) (lf 7584210991)) (lf 3506553)) (node (node (lf 4362346513) (lf 131948912214060) (lf 4362346513) (lf 4362346513)) (node (lf 761931) (lf 990907373118521426) (lf 761931) (lf 761931)) (node (lf 113643749955258445950812216) (lf 1098976173398753330) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 981897979403911246) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 1080977167783460942) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510676) (lf 7748398199865981878284) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2105597)) (node (node (lf 3422724115) (lf 1080943082922999824) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 76972794044428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 9002812830075578630164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 864776895999770652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 909824987639660594) (lf 680003) (lf 680003)) (node (lf 2105585) (lf 8117414159328276348964) (lf 2105585) (lf 2105585)) (lf 13423370275)) (node (node (lf 6778363941) (lf 981880382318870574) (lf 6778363941) (lf 6778363941)) (node (lf 113813011087502) (lf 6789032397843495747592) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389615731) (lf 7969939296925250109496) (lf 8389615731) (lf 8389615731)) (lf 117658683621420)))) (node (node (node (node (lf 1597573) (lf 1116988376039227438) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 981886979388637242) (lf 101166211170440) (lf 101166211170440)) (node (lf 1089988771729391762) (lf 7969741112153366380552) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020088513050675216444) (lf 7969903274725300846660) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9597722763) (lf 1117012567442522202) (lf 9597722763) (lf 9597722763)) (node (lf 3825508373) (lf 9298140915524447191126) (lf 3825508373) (lf 3825508373)) (node (lf 1126020867820175514) (lf 7969840193544191967244) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3375385)) (node (node (lf 85771907383428) (lf 837769590141796376) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 105013293416468) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 8117450179329202356244) (lf 16577781927) (lf 16577781927)) (lf 3277139)) (node (node (lf 8117414157133615939732) (lf 8043744272225569259548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118210990497927) (lf 972882535489667132) (lf 118210990497927) (lf 118210990497927)) (node (lf 112434676557187077582389332) (lf 7453331373773036159014) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212852920344))) (node (node (node (lf 1409392645) (lf 963872585778118714) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 1116998268757901376) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327403610133) (lf 8117540244724680163336) (lf 64327403610133) (lf 64327403610133)) (node (lf 1056887) (lf 8117540281008563880010) (lf 1056887) (lf 1056887))) (node (node (lf 86321394720901) (lf 7084252365015470014480) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617327796375) (lf 860288693024784392) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 7969939272735994298380) (lf 138553297944732) (lf 138553297944732)) (lf 3195173)) (node (node (lf 31337759301641) (lf 136352864600088) (lf 31337759301641) (lf 31337759301641)) (node (lf 138551351550138) (lf 945846088077295652) (lf 138551351550138) (lf 138551351550138)) (node (lf 16846250155) (lf 990873288862040084) (lf 16846250155) (lf 16846250155)) (lf 3178857)) (node (node (lf 1269903) (lf 105558753935404) (lf 1269903) (lf 1269903)) (node (lf 118760746287240) (lf 945864779774967878) (lf 118760746287240) (lf 118760746287240)) (node (lf 16712130775) (lf 7969822200036403380274) (lf 16712130775) (lf 16712130775)) (lf 89620667007004))) (node (node (node (lf 1105927) (lf 113263120769102) (lf 1105927) (lf 1105927)) (node (lf 16174669969) (lf 981902379933450326) (lf 16174669969) (lf 16174669969)) (node (lf 135804116164807) (lf 7231862344203410636812) (lf 135804116164807) (lf 135804116164807)) (lf 2023663)) (node (node (lf 1187857) (lf 927851484065415184) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 860288693293219852) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 7231871355800711905300) (lf 1990885) (lf 1990885)) (lf 3424565)) (node (node (lf 12550627475) (lf 109961632120860) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 846770194809847850) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194343) (lf 7231925407792333471780) (lf 16175194343) (lf 16175194343)) (lf 3375485)) (node (node (lf 12953329809) (lf 1117010363385823276) (lf 12953329809) (lf 12953329809)) (node (lf 6241738765) (lf 990910671653404760) (lf 6241738765) (lf 6241738765)) (node (lf 136905775325369) (lf 7969840217733447778360) (lf 136905775325369) (lf 136905775325369)) (lf 1135014318951071772))) (node (node (node (lf 13745036271623) (lf 1117005968225271886) (lf 13745036271623) (lf 13745036271623)) (node (lf 1089971177395601554) (lf 9150548944137946316878) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885015) (lf 9002776796880513089548) (lf 16711885015) (lf 16711885015)) (lf 17249018049)) (node (node (lf 10403094675) (lf 9298122862643030704144) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 738671709124853780) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 7453313349478921994260) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 121506572230805) (lf 927851484870721564) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 105015306682418) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 7748515306650433257508) (lf 16577896691) (lf 16577896691)) (lf 89619861700624)) (node (node (lf 1368103) (lf 900825490804703286) (lf 1368103) (lf 1368103)) (node (lf 925775) (lf 6051198663690790535176) (lf 925775) (lf 925775)) (node (lf 8255135803) (lf 9002983986652628320312) (lf 8255135803) (lf 8255135803)) (lf 138549404860460)))) (node (node (node (node (lf 1597575) (lf 837769590745808950) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 963880284305670208) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327403610195) (lf 7969822176946659196936) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599005) (lf 7969939303522319876164) (lf 16980599005) (lf 16980599005))) (node (node (lf 11476787339) (lf 1135043458626453624) (lf 11476787339) (lf 11476787339)) (node (lf 7852236837) (lf 105012756471820) (lf 7852236837) (lf 7852236837)) (node (lf 51133398294557) (lf 7453367388276404027404) (lf 51133398294557) (lf 51133398294557)) (lf 3375389)) (node (node (lf 10470203524) (lf 100061195714584) (lf 10470203524) (lf 10470203524)) (node (lf 35738221912093) (lf 860278799299035172) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361843598311524) (lf 9002902902068126203924) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490135)) (node (node (lf 778273) (lf 1080959575597105196) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 1098983325056270396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135043461982863588) (lf 9002956955159259398182) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 100066497314840))) (node (node (node (lf 4630683653) (lf 1116999922454822970) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9298276011418640646208) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 6789068428839538032652) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007727) (lf 9003002015344788996178) (lf 1007727) (lf 1007727))) (node (node (lf 85771571798154) (lf 7895909104260166680592) (lf 85771571798154) (lf 85771571798154)) (node (lf 7010591510958326464662) (lf 909801897895477256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248788697) (lf 9003001976861882023948) (lf 17248788697) (lf 17248788697)) (lf 3211559)) (node (node (lf 48932092846089) (lf 1117005965339246616) (lf 48932092846089) (lf 48932092846089)) (node (lf 138551351550108) (lf 105014367158308) (lf 138551351550108) (lf 138551351550108)) (node (lf 138554573144292) (lf 6936723459416915230756) (lf 138554573144292) (lf 138554573144292)) (lf 3285391)) (node (node (lf 1564815) (lf 1135012667535654956) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 1098987168514957382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781975) (lf 7969876243231931924530) (lf 16577781975) (lf 16577781975)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 117661167542358) (lf 4765048839) (lf 4765048839)) (node (lf 16174817425) (lf 1080983770759037018) (lf 16174817425) (lf 16174817425)) (node (lf 1108004270019068054) (lf 7969732107153134878732) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8658067577)) (node (node (lf 9731956873) (lf 1080973871396290576) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 882782499154460684) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 6936741465019331723284) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 14698373275) (lf 1080949679992438812) (lf 14698373275) (lf 14698373275)) (node (lf 12953559201) (lf 1098983323848310826) (lf 12953559201) (lf 12953559201)) (node (lf 16040911055) (lf 6936804524210208047140) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 303139) (lf 1135039055815114796) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 120953259155548) (lf 6241689613) (lf 6241689613)) (node (lf 141303956054201) (lf 7969876246530466807864) (lf 141303956054201) (lf 141303956054201)) (lf 100060054863916))) (node (node (node (lf 1188963496839159814) (lf 117660831105108) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3825623077) (lf 9150666037728258162766) (lf 3825623077) (lf 3825623077)) (node (lf 1794139) (lf 9002812825677532119052) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 14161207443) (lf 963856087935844376) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 860290892853379092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2007269) (lf 828743702276407316) (lf 2007269) (lf 2007269)) (lf 3342661)) (node (node (lf 88521223348365) (lf 1080973872201596956) (lf 88521223348365) (lf 88521223348365)) (node (lf 109964384813188) (lf 882806688410271800) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577880275) (lf 7969903257133114802212) (lf 16577880275) (lf 16577880275)) (lf 864780748316999696)) (node (node (lf 10847144912192639614982) (lf 981894682144096310) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 184725470298128) (lf 7231790284410349322248) (lf 184725470298128) (lf 184725470298128)) (node (lf 16980598971) (lf 8117450201319434911804) (lf 16980598971) (lf 16980598971)) (lf 864786796906020910)))) (node (node (node (node (lf 1335443) (lf 107214598209590) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 1135017070146060352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995624981) (lf 7748515291257270468616) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249050845) (lf 8117540277710028996676) (lf 17249050845) (lf 17249050845))) (node (node (lf 13624500363) (lf 864770297587499024) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 12818645087) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 882782499758440460) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 5838921751) (lf 105558753935384) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 860290893927120932) (lf 8389107757) (lf 8389107757)) (node (lf 7181262891) (lf 909808495569223700) (lf 7181262891) (lf 7181262891)) (lf 3293529)) (node (node (lf 778263) (lf 1116992771199516716) (lf 778263) (lf 778263)) (node (lf 110514274869385) (lf 945863680263340100) (lf 110514274869385) (lf 110514274869385)) (node (lf 138555110105316) (lf 6936804527508742930474) (lf 138555110105316) (lf 138555110105316)) (lf 107215269134360))) (node (node (node (lf 13221568645) (lf 927848738507571264) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 1080977173689270350) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7748299120674179547148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 909407)) (node (node (lf 3154255887) (lf 1080943082922672144) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 860268902083624972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752254075040) (lf 6936714443421567451156) (lf 140752254075040) (lf 140752254075040)) (lf 3391789)) (node (node (lf 1269787) (lf 136347495596056) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 860285396503117862) (lf 516143) (lf 516143)) (node (lf 16913350884) (lf 7231889378995314442276) (lf 16913350884) (lf 16913350884)) (lf 3375481)) (node (node (lf 2214830097) (lf 136352864600108) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 111057654505546) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2039929) (lf 7969939293626715226162) (lf 2039929) (lf 2039929)) (lf 109964250284060))) (node (node (node (lf 13355786375) (lf 136352865214584) (lf 13355786375) (lf 13355786375)) (node (lf 3691405331) (lf 1135039060915486832) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882133) (lf 6272640659568023879692) (lf 66526426882133) (lf 66526426882133)) (lf 8658034753)) (node (node (lf 10805715081) (lf 9150512881256066826256) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 972882532268441612) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925315) (lf 7231925398996240449556) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 900822190524940316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 882810542271004722) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 9002839860469435924516) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 1368227) (lf 109962840408110) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 134148204068959) (lf 131405532717255) (lf 131405532717255)) (node (lf 1121531563521802424) (lf 7969885253729721565240) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 13423108140))) (node (node (node (lf 9731907717) (lf 131954482479188) (lf 9731907717) (lf 9731907717)) (node (lf 4094058517) (lf 1080981565829988436) (lf 4094058517) (lf 4094058517)) (node (lf 121510733439179) (lf 7969822179145682452492) (lf 121510733439179) (lf 121510733439179)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 13422133272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 891794096455729172) (lf 4362575931) (lf 4362575931)) (node (lf 16443547813) (lf 7748479269057321205780) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 121506840682637) (lf 7896134290838605381660) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 105015709335608) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16309182643) (lf 8117540260117842952228) (lf 16309182643) (lf 16309182643)) (lf 89619862028304)) (node (node (lf 8486322024707295297670) (lf 9150512902146787754038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 9002677715489687502856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250171) (lf 8117477222917199183932) (lf 16846250171) (lf 16846250171)) (lf 927837191689322542))))))
set_option maxRecDepth 524288 in
private def p22465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b563a286d4999f333c6ca42418482025c1114ebd8a1e176a1bdc4f906f50eae299853509cd05560aa811680bb017403483aa9c2f01a4288839a86e70d841b94d939b26105c217842b1a15364e6c98425084234326c9cd23086e385a668c5f5095618aa207c36f081d333e6678cd1086e364a667c4250842333a75dc1c1060605040b14e19884a386270dc437084a386a350c6ed0d4138de0a285ef07f611ea712c5f705e9087610e82f486f300fc1bc4e038a9e153427347438e8a1d0a4d4cd131c46106470e496b9a6238942118e36881f15fc2074961935225ac4b0830112b1365e2db838d08b136566698d9708463652504cd071c06108c6fd440f81fa103a4d4ca09136a0c0c4d442f786860bda75cc04b06f53ade07984108a17143c285865494130c3418b8a089d6b0dbc079840e9d6717dc17b4e6d8cca39b2758c66906b93abe1b7840e9d5b140c02a851700ea3aae39986878e4e1a1a651cca307b632b2754c0bf04790be61a182f89d4f0d0c2fb82f89d4b14c404f822483db077427f81ec9d4713b428b45598ab215542734ea18ce2130a74fc4ed06e538461ea83d30792384274ec64b0c86178274dc1dd1d351bd639386f49d37010c0f64e998c4e166274bc4cd099e180a74ac10b02c53a4e06283e89d230d0433981d306b93a3e33984c09d1b151c19f80bf04753a2e32d834e9d1302ec33186549d0f19cc0e984c2867b031407042a3867a0a8a0f4c1e90de13a161b5806301960e6a362c75d0d893a0e0d581b701c11a663a98698817717cc2f884e6816f02dc00480ba9cff02541e04e5f8196397a73ec095078539e62f7814505c939de1a185ff1cdb153432a4def8686180432a4de78afe03f41374daf8ade139c2d6859a8d0b141c02b83848d03390c33dc0730d5e07a63a6868482e303c40b5404f9bda13e427d8d5b09ee37bc26984cf1bae013c14d8297050a33cc6e78daf01e209c41748da103d231fc0b5c04103060432027c04f182e375c27b867b02e2378c1b28def09d21ac434086f506e60f341e5843718fe37ac6798041030a05ac0874b7b8dde1cbc1b9858b0a2d1be62c58a4c8bc717dc32a45df8bc619142ef467b805a00ac37c8dd682e305c41b08e8482e305c474246778e261d74347417182e20f446f5417189ee37bc5bd8171009e305c73b86f10cf61a1437786770e1639e423b847f1cda379c679856b0806000c1e98c7f0082061405980cf00e539e60b884d1099a0f0a5bdc437086210846798deb1bce03cc5bd4e7789d2134426683730862108473e83c282e3013c60b84f71bde13a400c809518fe009c27c8dd706c239dc1b9817116f637aa73bc04f182e025463f8027013e368473c84e90dea1a0435884fb1c86356a0b8c3d7079639fa027c4fb1ab613e46eb804f09ee37bc0b882971b9d39d61e98dd696f7134426784211ced05c60b883d318fd05c6004809501b6378c05d83cb031237aa027c4f71bde013c1058d5b09a6134414d828519e636bc01e80f1004505ae35886810dea0d8427b8def09d203cc6f3842106e501ee01d8e82809f134c26880070026013c0b58dcf02e214046eb8033006e31fc679818300f602c20b8c04f1ab600c463f816b02e2373a0b5c4f71bde05ac14b8d5a82d7013c02d8059000e2dec2808dd7006600dc63f8cf301b602c40b581770371013e02784f91bae3a1c73a417180b601640038b7b02e1036606c80b082e3036c058817d02e206e2743c05b00b2004c00384f71bde134c2678b7b05360a5c1428cf31b9e36bc13882e905d636840dc81e902f2398463f46f98a02356a027c013009e017c6ef86f91d0b13e46eb4e8381b602d237cc6b10d021bd435686770df2140c1b184f71bde13a426884cf070a0dcc21d8421081e379a740c6f50d021ac47214e7f9bc6025463f4e7d9bd611fc6f34e7b8b7604a415d4e79845613ec6ad4e779bce11fc2084e758416356a0f4c03303b608ac27a81e89ce7138c267837a9ce315f430082709cdf16ec09484569cdb11dc23f8de706ce15ac07484029cd71a5439487469cd31b443ae873e822f17d42464111822e002c0884e6586da3992733ce5502193996298809f0781398e2ff82f49cc3043400c8e5501ba02c272ac0ef01da06e235ace550d69397e2ad83e886ef0da41bb46ff8e4e1bfa72ec36906f5396e33b86f89cab1d2c397470f86d2395235dc74b0d7519f633e870e9cb3140c1c147318cf61cc237dc67b0df5395e1b483788d6f1d3435b4e5589fa0dea729c0f1022939463a586b49c9f07740f64e4d81e60452345c7390d1515060918127004514f62a084cd0a7927d60928121004524662fa859f829a12321a8c33906a101fe078826e80f701ec03f80228b33167c2678598922324644fa82d3058e24424fac91913ea0b14491491985a20b0c16789189c970c1c5034de59c9637641e68de49c970f3c1eb8dd29c9305240a683c282f705bc0bd81b89c8f0a9416f4e4383ae07a2720c1df09ae099c0ff4e3f9c82390c71f4e4598e631341428c949c87390c6b582771b693906720828d04ea0a246aa4e4384f60a446a64e3f9c7e39067208281052e352a720cd5f04fa36c271fcd571b5a0a146e8406180c201940dc4be1808a0dea01ac041022900be0178035004e00ac61a4035805e2fbc0188be0805f00a4017803517c5) (ReplayFast.packedGroup 6 0x3dc62928e7c9edf0e7c1bc4f6d826e01d21bfc50306fd3d9e23f8e7c9ec7015406880729693017c1cc4b478c5206241994b4186860d1407e857f04e52cfe2928536962f0d0c1a38f62933f26d4164899e95e30d0c1a38edc958f060c196470f958e0d0c1a0870f065e2bc45a08343068a2cfa387caf10e1e2c5c1a18345168e2d0459fc29904fe2d2459f8f518aea09b25a3cb43068606ac0d883411ecd2d0e27d8e9a958f1c3c58b8047808e3bfa0f6c04703d91c3e7a88b3f050609f41428af116822d24088818703062d1c56383d70e1e2d0a7b5c3450682175416f4f69830a00d27b3c629031a0cb27b2c34306820cba7b1c093043d3d862df82de9ebf140c02a83849ebb140c7514f5b868e0d0412c4f5988863ad27abc0f302253d561d183789ea7192432885da9ea30d0c1a2826d1e2e15d4578829b16913d3e312832e9e77118c79d4f4d867617b43554e2b87f60ecc24a8e2a9dd315f47744f4b8bda18320b2c0a7037e05927a4c6711cc13d1e0e88ea09d930ee47644f45823a11027a1c1570c0212327a0c66d0bb93a3e0e98e8e9e7f073425f4f3d83a2130a79dc11d0b4610fa36dc6d50db53ce627a83729e6f04a422d4f358b46171a07bc0fb01ee06e201ece55007a043a799c1c5062a196c167834e9e630d0c0a581b89e5f12a42604efd8192154477e4ef182960be2720ce411de13cb60fc82469e57156c06583ea8d23047c3484eef85ce0d4436c86e28dcf024c360c52704451af61948eee8467084c18082330d7a1b0436286e7043618c41a84f2982963aca793c5750b353c9627b85969e47014c0fb4f21820a06f40b14f1f8bd6183278ec03d01093c6e09082b69e33097473c4f1781e209aa78ac12908b1122e1b7836d09151a462d482a282bf1a440af4f138c86191c24781af07d13c463ac860a88f7050c23d4ecd823a3b32787c1cd1dbd3c362a8838707d53c2e022837a9e13381468084371be93c1e01f83769e0b1a4c372823a9e07133426e859a9e03095429e4eff89f6393a77ec38b07d5058608381609df70d4477cc1651def1a7c37441498af216f20a3c1470292008a77ac14d03213bce2b98eb49de30abc1374eef82963a9a776c4fd0b353bae2d986549dd315e432a4ee78a96086a772c0471c9d3b8e0d78ea69dc3050418181649d870c6c7614edf8ce2130276ec52704413b6e32d8ed986a2183476bc73d0dc53b5610982e69d53199c7544ed3808a0dda23ec5ef076611f2768c60109213b3e02080b284d317ec0a7826905f53b3634c86a48eb31a843ac4ecb84ca0ada764c38909cd3b1e27c83749d8b047409e4ec38cb60d42754c1cd095a130274fc14d091d3a2e28883989cdb06bc0704e6183a2130272cc1570c02123a71bc10702c52dee1c383eb0c9e11624d4c66106a11d8e04a80b88e771bac39d46918d321a4234ac6950dd11d860c484c08ebf152c11e475d8cfa1bca3adc097013e0fa23a9c05900b606e23a8c55107d51d361c384588d7f03f42bf827084631afc118474b800e004c08a47458e7a184239cc4f116f51ca60208e608d0300ac34047279b2626a2391c4b11c6d08761a3821c8ddb00b474f45f38be639b21ffc33f1d510d8e19c8e8a86a70d8c72c423b86720d4a10dc33f0475076e0ed821a876f0d941db437f86c60dfa1c2c363070907de0ec81f683e707640f941f583b207d211ec33f047908e619f8238869f0ce41a7434d86720d321a5c33906950e061b1838087070d8c1c1436786ce0ffa202c367080910061b3840088fb12c423e46a78dda1a9a375c6ed0dd5068e39481a28d3f1ca434f46df8e521c8a346c7290d191a5639486948d671b7c35946898dbe1a22002c72700091c7e393871e8d831ce436047118e8a1c42367c7450d9d1c563a287148e7b1d4c3a847218ea61c8236cc7530db11b363a986cc8d7f1d4c35f46ab8eba1aaa33fc75d0cfd1c4e3ae87128daf1d7436b46d18eba1b4239bc7370e791c7639b871c8e371d3438d47078e9a1c1a354c74b0d5119d63a586748e171d2c38546418ec61902396c75f0c811cae3b086408d571d6c32044c98e5a1322354c72b0991068e35481a28d4f1aac0d146a38d4e068a33fc6a30345001633f80048cf319e400246758cea0012760c0491cb90b9619d82e485cf0cec173447b896211ea21fc4b3087d1106259844088070d9c201424183c209021bdc36906f538961a18e2486f30da41bc4eb186823ac25f0c36917c13ae61b48eb89d670d0c7594eb786de3ada73ec36d1cf939c60f18e709cf30cec73c4e7f86da39fa342c3630d09398e1a18e62923312ac48c4247868e091a10fc1e1043d088e0f08222844307841104ebf86da2f821bac36906e90efe1b683be80ff078c03f42b9868a0ae215ec34505790afe1a282be88170dbc20542fb86860bea17ac34305e90bce1a182f283ff077c0ff422583c20892135c1e304d509be0f1826e88270dbc209440d86de10321ccc36b07310ade1a282b685770d1415d427383c609ca136c1e304d909c60f18270844f0784113439b86d60e6a1cbc36b072d0e4e1b58392872b0dac1ca43c186da0f021e1c36d078510461b7841086bb0d041ae4e4986da392270bc36b1c2d3a960f08ea49bcf078c6f34e7b868a39ea387c0490e1d36560c381108d271d1434946a58d4a068a38bc7290e2d)) (q (ReplayFast.packedGroup 6 0x91a7c3c3db07053e1628285149f07061c3148f8186aa0cda112c52704493dfe29385389efb00c47214f7b81e209c21c1c0570a0e0e0a580c4cb16013dd627c8ec09ed7133472e4e9b9dae182227fc4ff1d353da607881129dcf0304773471b8e361bc276cced70c153a2e29283be9cdb017c1ca4e4d8c02055c17c4c0d8cb617ac76c4c0780d23a2a5fec66b0bc1178e33285e297f313b47ae4bf181ee3aba5f7c1a51cd92a8e01f8049180e2ffc025803f00922fbc0058c0d1546012401f84f90a7e18a41ea8bfc9547137429185250a422fe41e78bfd0c522a8c142829117e22fcc13782a90a7a19c432a4c0d809600fc0248bef052e2fd2603c4f9007e012c606829b180d302e2398ea0980f302c72683c9180d3d462e084669c9b149414c8e4d1805302e01f804b0536302a79bc5f50911302e1ea8c0a9df7149c29f4ea38a4e14ea614c23f0d81303601f804b181a13e46144e998b6e139a619c4ef1c8530a66198525079230a2619c295183a0f546198e4d8c5214fa5f5c52507812d6e29883c2968f141402981f49683140c02a83829677141479146b78a06145a33cc6b70cf12cce2dd8f36965b00441e04b2987260e6c02f83ae963f00c40158bea95eb010457a8114963b2b2c13e8b2515a12bce1a18341168d246648c822701c62bca58dc67f0dc12bde2ea8e9884c7070477d41f384c607ca579caf7164a2bcc14d8b7095ef2c94142828316252bb627a80391c85246611380e312322d6c1418af6940f188c4f9c4f70b39246611380e31231279e292853e923309f414a8af2884f1bac3a4422781c62c6c4f3822715da09fc58f422781c62c84561822713ce2c7c58e8b1b068a0d041408b3b1ed62cc4213891904ba0bfc4f9491996422c7c1408b3b1ed62cc42138b1f06860d0450383111349109e0208415084e246258cc65f0b8e1d24375823a941f197c11d49e781c62c6c561834306820cbc196818315da18941438b3a870b13341c249c581e63da248ccb2d16660614726490f85c6243a113cb1b1586089c5768343068209d45638b1e844f09e458d40e381c63a8c5618b4106860d141a3834104d63c5c136801909ba15d41138b191ea20cbc5968b2115da108c1a1834706820cb40c4891916663dc45948479141e279c10989c49ea32cec5768299163d3a8e1a1834504d609b400584cf1c9d2f7672881f481c7079459b851f01c62c3c14d89db17b92f2e005801901692f0601d8085176b004405a4b57803202ca582c00b15eb006405c4abf859a0b544f949db86860d147a8459785362ed228fc34506863c5a201c4cf0b2d01d6029807481c70d0c1a28f171ef62d041a1834501c62c1455f840308423d44589440386c2081c28283450682100c55180530dda1bbc3788e510e6207dc75182c70b7e0b7c57a44038072081c28283730de21cc47ba40e39ef600e41b082070a0a2d040ec8343068a0d1c14d826b04da038c00c856909ba15d41138ae916ae2f2c21184031c860dcc37786a9042e08644ed440386c2081c0ec86ad0e161aa4201851f08ee3dc45e04f7b84b60d0c1a28f17176a0a6c57d4f758a2a157c1a3834101b609627b2c0731d5614527b0cad504562d427aec5c50a2d3d3e7a7802d004e2b527a7cab300662a825ecc5030a292e5e02a85031ef92e464f782cd14391c3e043808916a23de45cd41e9805a0dcc0f48072840f1c3c1008206970f039c57a46f7805a1bdc37886890e6201d41668ea293370b3416a899a9603135429f42079602081c59bcb3709de13b45904b37974a13d459b42079602081c38746a38daa1a8a2b6c4f70ad92db626584d50a752da608e8f35169739ac09d4aa78a4a39fa39bc5950b2f137429f458f89ee188c2ca456d8a6e0e1626e8596840f3dfc1038b2116be3e0413e828317522e0c57d84f70c4a2e42103cf7f068a0d045a58b1b16d22c741038aa7005a0e1459d856d05022c7c7b286050c522ccc21883730de61cdc7b0858e870b2d2c7bf8b1b16d22c741c28aed04fe2c7c592c6251ec90e1627b8f75164a081c5538055005a2cdc28181b50ca23dac22c8b311722188c599842706e61bbc72d8385087a3bcc5964b6986860d0413d827516763d3c58f4b4b9f062d2c13e828304ee2da427b8b6d1eca2e1a5c8c345068e167426b81ff1717001c0098112970f00e47ba8b95170e2dcc7b58b8f040e2ac47bd8373082a16742b98b8a96db00e47ba86250c462e545c38b7317223dac5c7842706e63dec1038ab096d32e5c5898111030e060c5ec83d715d12d8e312859c96973dfc7ba8b7116c62dbc5a5803916d2390a5a5c34306822bc45a582291e9e2d6a5b4c4f70d621abc37a873106e63d742df859b0b3215cc3118b6908362db27c1cf7f050a0a441018b589f032c841428b5e9eff0d0c1a2834704da09ac26b801303fd2ed61a1834517523d445af4b6386860d145b18f5117693df61a9807307e614527bdc02b0a0601541a383410dee1bc4344873100e61454067855f04b13de61a183470a62027c1134b0189f22c027bbc0071cad2d960ff80071cb92c06580870e8dfb19f437e489d913a0b2c44f4b019eea0d0c32981b7068a0d1c1f58eb91cba001c004800b009201140ff84d509ae0f041398f7707922c04594828316c93dde55f8acb05062b0a7bac345068e3dce288806903fd) (q (ReplayFast.packedGroup 6 0x34622b1c56320891cee0838f4c8ac71cec2b1455d8aba40b269fcd3f045a313a62fc22f0452317a647cc8f1aca08ac6d24be584522f926a0cd491a7e10846a04cf19ac20f346b14c2d82aa2faa600c22d1801308e27c902c983f13c46c14bfb99d633e42108cf097ef2fdc21b84231bd12fde6ed84251ba928165028bf717f610845ff4a05940a10dc2118c2c940b308c2128c1e9347108c6be49159ade33042128d748aa7154c73e905a8aff0b2c48a40fd8afe03f24afc95f12ca26b41868a049337266c47e495f92be0c5c18189a292bf253c180895e93e30b344f848fb933623ec48340b9801a006c05c4d2583a20382411d05720b2292c2308a528f331e644114d0f9a4a108468750458cc208ea3ccc79905aa4112832c1df03ba083a759c1d10679158e33085629bff19842b1873b1351054e71281531d6523fe47f810713711d663ac83d1078e37c23accdff078a37da1d3c36b06d20e9a306c7590c19208e41187aaa0c73ee40ccc19905c9418602b81f69c6f128c71b4fe386120c2c4b64e9f89523a7a0b4c10502d1109e2138f34915f07140de88ae919b0b4c48d40fd81fa1042455c8ab119a0b4c44f48ab859e0b4445548c59fc6130a461c03b01092276462889d05aa0b3446148c5919a22ac16488c4a0bf0694260438b839a130a035c38b00d51e6682282cb0f31208e42582c910453fb607a8fec9bfb197c1a74df5991e37f41e68df4a0bb14241cd505b818a0f9a82cc46508c6291282bc9271252117c497455d89961572821cdd119d20a1c6d64b698cbe07145b4496385fe0c4c18a896282d30c4c8218ef702d11576266855ca073136481c50558122023c0dc505384ba1a42828c50b03fd413e003801101714136232865f05aa0c5c08384a11e99412e38b86e8a09304742d1902188ca0b4c8104b4b96961722823c465204141163cf82cd10352ca659483a4a0870704189834e8e5b195c2c3872c8e4312d423e85ef0e413d360de8f4d069d41060d384c09e9b1b9437486930d3e3d3281fc11b0b4a403281ec1a708ad40ee18982ff1295054e0a98222a073137c2ae4e9582820c2474a503788e63cf281ac1ad05f540ce1fc8f3aa063041c806502f8a4214e27eec1df03c60ae2295c52b1f253d367ee813a8e5b3d342f6830f0e9e182a390c7210e5940b6290853a8cf700ac33d8f2e9f3f155c7cf502b92ae0c6c4eb50298cae161c2e35027801e007405c502586422532735ce6b1f4d408e4df88ff08ca26e2810c1090b16403277ccef9069d049e22b8453024e0e5a4cfc36f06d6114a4cdc99b133d1e4e3c8879309cd1fb63f587ed09cd407e0b980b8a03b0a646c049019356240408588f2a037001c0ff5019829a104275cc0ab1d71405e2c3860aa02b03340dc412388b2048c2294097812e088a37cc6f914c11d663ac81628e8b195c18c81c50e8a4052352c6d90d49405618c82d506c53ff63a1873d0b123ff2809c2d105a623f2804c0ab0646041c8045011820e059a807c4ab1d3d3fce7f985c6a01b2d2c2e3500b85d20882804c4a502ce1d643085007814e253a802c01900260332801c46d1d41400609482be9aa718a47474ce5820a04244c549ab820a26aa664cce51992354c6c14fff80aa3d7c7c8cf9100e53ff630486350b8d354e143829b1aa53fee26081a5091910fe1fd843e9ff329742328a488cef19dc09e412382461042244c11b1f710546247848902a23aba0afc10502bd3fde34a8fa69feb168c2204ff38e7a1d02664cce51991057e0de815f02753fc6253848e9daf0d8c76b8f1e9fdf01547e68bd89fdb03e40dc47458e8a1b8a0a7c157029e10427f5c02b1e5e015433d4fe982520af27f3c46f0bc12f765ee86ac9fcb004c0424fe3834e11627f0c1a709853f7e0e0831b06c5059e0b3819302d13f760cc81629fb7055c17d4fd98a0a2d1c35ac6b50a293f5e23982de9fab109c2e44fd38b123cd2225c06708960e625abc04116ad3f462318ec49f8f00247e348fb859623ea7e7c189016d3f3675580729f97272c2c489c896af060c5ab810c935704244a949a193420c5417f89aa9343268418589b69f93024c05a4fc7802202127e2c58d0b1627627cac02d00a62d1c7ca80729c8300ec05a473986c21ce25b4c46316d12c760718b1c80cb01947204761839a1d827ccc4f71f31178e1a185e297f314145fc447d828a11f2797c02b18652c7e01c8b1e9d87073479745ff83823b0a10ec5ff04391bb61b086ec9f87078c0f08fc1865e3efe19b814b05f53ef623f83c29f77061c08a4f158b763c527dcc5a505453ede2548f0e9f6b073425e4fb380ce0e527d8c509072d3ebe03181b89f5b3eb4671827d198d3eb614a827f1aa13eae28281f499cb3eac6e3829b19c93eae14282831a653ea677482709f4f071409d47a983be0dac28880ba8f4f1e9c3d484e69f4b07040e381c511313e8e7d1810b020a247a7d1c8f50212259a60dcc09182609f460d4fa184ba0a727cfc55309cd3e7626081a50352123c32683e8897f074c33984be9f37027424283c29dc3072c1ae4eb983823b8239fc5011d711c4e79a87130e7d3e3e280804b1f1d3e6631285389f2f06140884f959ca21a0a7c9c09304452d8e27b8b629f231a243804f8f873a395a7c6c2cf02761a541a74f8b80320024087468180a61a027c4c2590406) (ReplayFast.packedGroup 6 0x2d845cf80eb08090ede0748297170a1c6c1ea8ba2811b036407484b5096212cc0b5851d09aa148c29085250a4e2e745a9808d076e1c0c37d870706fe2e6457e81cd1d523a7c29e867d2006302c547858715192bf625a80b7209e033c74983f70736157c23689bb8a7a1c7e3338f3c82d712d425884b30a7614fc3388ea9016e3cf47a4846d094e29b47b885511d25000e001816b16862b5a235c255016d05ae06c816b0a4a0f245ce416b82d614fc75484b101560f544ba84a7174505ae25889bb07920f545ce8ba30a4a129c29f4003953603a406c8b2316722ad40018f2f050a0a5c14d8b61170a2bf4078816b15ae08ac5a98ea305d215942b38fa880072c8c01580e909d61ab435886af1cb61a1c398837f173211ac5d08003173e110c6038b450a0a014c28a83f500e5000e35886870d5a1c2c25884b30ad60d9c202841d084a000c5d18afd00e603447cb8ad688d71abc39886b10e3e03a427584b30b8211ac28b81370a0a2ddc1018b44967303a45918291041a2dda58ac66709752bbe3358aeb8b5e176255ec09500f52a662598f5082e3044458840d989f203a406c817109f62c8c54c8abc95bb0e8478e4abd852e2e1254cc4fb0e362c8a3aec62903123f3c58a853c8e3718a414d8afd0522061c38d417181b22e8c07483d515ae13ec5918285052e0a6c5b08b8502e22bf238dcf8116ed1c6604a84e9808202d2200c09501690366074840101b213a427d83d1166a00e426684670e322f3a233c4b30856170423383728e3313a401c8419178e133c7ac829b1619133601c8bb10a060dfc72d873881b30f4c38c840101d213a43ae871b084210641b38025005a00dc38686fb06fe0f1427d84d309a2133454c8aa915de2c9c595805f030a025473f802301da036238dc7190eba133427d8b2f1ece0f1459544678e36119a3aec4fb15891c6620080e907a60f1427480390832133455e853d0e322b7405b818505361d7256ec4e90072106426784cd15ba2b6c7de847f0032104238cc55f09d200e420c84cf096a033c1fb87050e0e396c378837f06e610ac21b871915d6062458ac257066d2bae14b8f9715f12af61e2862915d62af42748039083213347b3829717192bae14b8b8895c310dc4e2c9c516052af614b8ad28ec718a429e475d96063d9c583471995ba2b0456c8f5915c11bce23f83c5177d100620080e88cfb12d425884b3148e299453e838708da0e92200c4e90cfa00e420c83d10801106621084188cfb13ec59c440187a60f14200441986e61d741b34401899a2b9c5eb8bbf1ece2f221b3c4b1096615ac1b340d9807639f41f08095090a03640dc40e98ec62c5425884b308322eac01b83d307a20f145758bdb178614947b38bcd01d2108c200867d0de60dcc27a8b43167911a612a80b488333b1c6338abd17be1d8c58a9089179a10645ea839d1ebe2edc38084f900aa1a2472e804515d6034483c4419896604cc20c846920fe1c2c38c508989f242245f08aeaa1130f241ea8bc317b614947de80091cb9421e2928fbca10b036c0595083811e02541f45081873a3b4a1bfc4b509660dfa83fc4b1096603a42004f5f89660e8c1ce8abd1ebe2eda83ec2d5201941ee33884ba8ec71d8c7ba8baa8ec70f145e183d307a22bac5ed8041030a1d8a83cc02700e51bde28280530dde1bdc7288f228eb715443ad86c0a0ef129c7475075868a16c432a4b5b813e2d6a838c06920e141ce2d785daa0db19c42a884c103520faa66fd06d05360a1466f50078152401a63acc59050a31d2838c511072d41be2db8458a0db33041438d4e8df31be42c68589149541ae2bd85770ca941a62d986550af6116a833c5050d6941662b8856f0ca9109e0e3865f084e08ea82bc5f705f540de18c83508ebf03043af45ad82c61a64371834a8b5716b42d584e6a01f19ac1d585ab0b22176a7fac5a308c617223a6c3870e9a3fc60d983ea9e7704742d1865f04761b9434987150e863e9c79d84250b8d3fa608e84631fe93a9612c80cb0ab63a9234ac69520890636314818c9fab006c1e145f38cca17cc32a85f51cf93d3656783d316e93cce00f8eae80f316bc22c407780f2000403b4f298cda11cc25d4eef8a1a1952280c5011cad3a9672f8ea5048d392e0e3835080c7018c1f249a59c960c4417f89a49c97392c4d74cf199e2389a76cc24704b1270676c89ad062a270276cc311063e287a3efc7df0fc2008a031c39900c60fa24d4cfd504751b66024837685cf0c5432d8ed91e65066e29683be8333148c29c41958dca1b8436a86d703320a8a0c9c301042619842a38193043606540cd8eee83271b1c36286d90dc20b9c0c989a89c7319b4261406581ea0192457c1c3115d38be2fa8ff089130b342444de98cda40da6edc5f5201d37562dd8fe89b530ca47944da59c3e32cc1e68e2e911b221c44683fb10fd35a629483be9a83017c7d847278e4e364c21684151a5134fe6b48c93045636a2637c3ef1471319e01f837a98cb04f434a834a98ab31946338d41045a31542108c5c98cf08bc1148c67084231ba646cc8d0842325269ac4251931314e1e28c52988f311c1168d3498cb319469f4cf19c72108c6994c65845208bc6324cc599e231324d1ccc51346332a662c421086e33120aac15117d6006475781549b0725bc1f789769afb041c6b7c3b307f6)))) (q (q (ReplayFast.packedGroup 6 0x12c40d48e390986199c2424569896a12c42b48a6489e312d425884f1147a03142fec3f511a913c62588a56896f10ac5d3416b82ae3b42012c38109e10006012800108e603641ba80030de5009625b80e9096212cc0128a8d0b1605aa1b3c4b509660d9a1c0c6670bf90096000802507021c145ce83d117791c161e283c717451bce5df83c5174d0e06000800301b21c12012c025096e000400180d901d20e0407586f30e0b2f8457383c9177d1bce0018ba6870303a41c0800109661c141ce86f28e0b0f9482d85510df7238c1fa8a7e8de7000c07486fb0de62e9a012c4b7096600941f184a7148a1c14074858709e11c162598a5289e312cc52a4025896e009400084f11e263e72278c4b70006036407484b5096613c22b4c4b5096215a22fec4a720be38ba25bc46d096e03641ba8001000603a45d380eb87a210841e983c5086e03aa2f9ca410b0e290a25bc46f08da000422e800301b212d42588705096e28e4523885310aa17cc25383410e120f9422483910caa17e62fc85fd09cd1c2606c87078aa240ba382c00308ba11b42378e8f0be51c0e2a883e88003000438145f3949618f40cb8633124e17cc50a4703800603645eb83d107aa2e9c75f8ae6877712c425984750cda130473081cd149e234c4b983bb014e12845718ecf16191c0625984b508e628ea278c4f114c51bf616a860d8c7a065c0cf8633169517ce16a89a88b9303141f544f197ae10c421a8ba71622012472b4419a0d6102a012c4b309623a3c519845d000603a40128a8d14fa12c4259863d033e18cc2c38a8f1d52250c4c7810705aa39ac2e44025896212cc2398a4e8003000c06c80e90be6009423f8000870312d42598473094e0d9e5318a6f0b0e29c2000c6fb096a12cc5d98bc90c1a0e8c5d384f1084210641b38001070118365e486fb176612d425983a91576183402a836707031bf41c046fb873a0e8455d8ba7179200b42788418804b17cc01280e9096212cc0b584730b162a322f9c025096212cc527847f004a03641ba85f28de323bc2c388ec8be7000c07484b317922e9c2108a4487c712c42598a4e804b000c06c8525004a0f8c1e1800908da395c5d343e3804a149425c83e3099b02741e143e3804a14941df83e3088613340db865307d513361f184470a4a06e404c8fbc890b291c52d858714b10f8e012800301d2133401bc4b108da291a012c525000603a423f84850be613c437883bb097212dc2548bc9006e000c5e48a9f06da036433e80250a8206e41f083e308b641a474c402581d213c40128418806f2c4401b84188de3000c29285f31cfe0f4c573467d801a007c087460d9d822f242128b108be7000c06c846d06ea2e9a2b4ca730b0e29d2266c4211791119e221847f1f7a1374205437f807e0eb20b5c4b1096629f2046ca6d08da28f2001c0e90006023439f8f0b1eea05aa046c00306fe1cfc046437f81b200fc72e408d80063dd4001808d06fe0f5405180d901d2397476380090792119c26680d1154a0a6c55444cd896613341c38eb311c5133625a88db17d637a45dd85c114d1119e1e4800908ce03442668beb177610bc58144cd880a028c1c384b109663acc74388cb11d612cc25484a7116e23bc31c819d032e18cc259831b114e11a6083860c88cf2ae42178aa4880b2c342178bce87ef10a421a8b0a876f1494273437f811a03641d68374811b0364074808d1cba1cfc7638f0b1eea3d54012839d02d60edc212843506fd05ae0b58ac086ff036472e80091eea3c2c39f837f01d10ede2598aa515fe03447ff437f880a0f2414d8b0d160e421c581408d81b203a40468e5d001200940228049007e012c763839d076e0d9c1fb837f0e021a24202829b15823d8c5524405958a2cbc59a83c9210e2caa1fbcbb115b22ebc1e4908717590ede38686fb06fe2bfc14d8b26811b036472e80e9008a0124025808d07aa05ae14d8ac4811b0f545604003800603a406c83d307a20f1420283b7177a05ac04683f708ce2e221fbc4b50c523f3c29e80cf0abe0fda046c4eb0e0a1c243838e5b0e161c74378837f08d20d9c54c8373006e0232234c42b086e1084046446789d615a45dc8ae109d615a45dc8469099a119c1b98bbb0dde396c207837f08862eb22b4c419099b00e401b8b2b1dca2c0a0b5ca9d0a7614fc33286170c522e240b585651dd211a61408b6682d714ec2b2853f0a76199454e84eb0caa05ac5dc8419005a00e455b820b165505ae29f84b506de11a40b5844f088a16dc1d2884f09cd05ae25a84b302d628ea234c36f096212cc1f283e90a1a113c0d784e71c5e22121dbc4eb06da14947b88e7f0a7614fc2a88665076e003401280430082106448c85f308d23d9c8358b3509ce14342664469894e2f1a202cadb152e2b8c292853b0a7e1994314861715a611a420285690af3159432a45698af20a0456644698cca2a5c2a786550a1a11a41f58099094e0f0a234c4a7077d10161b684e703ba078c562827d15990ede04a846881d72b6c5de89c51771023626e852517722eb45dd8f591605000e001808d15ae2a6c06c84b1096610143828e5b0e160dfc5cc836b076e2c8c0ee83c907aa2e745d185250a7614fc2b285670c2e195428680eb09cd101606c840501a22ad410583b71645101625a83f70abe0f2429d8525173903ae2b48ee920d6) (q (ReplayFast.packedGroup 6 0x11bc0da84a7098239840d28117088641b41b3ca5d07ea23620dac00301b23b0c000846d08de16043198979125e298480489be81b3000c25880d907ce0e1c2378a5908de117425881b512550366001846d01b106d616981b481b3000406c81230962216407441b58962296400085810c7a18e40cb819f0c6640342e381070e8225d439e81cd1d52130452d84930c0d048e2ab839107d50366001846d0c66067c0cb84b10c7a00042ba846f1256296482382c1059a39ec4fb40038002000c06c864f024615cc7f084568247193c4cf8123070e06d4075c0791f3d0366001800107d20fac06c839101d506d62588858824f13f41ba40eb86da000427b852502c103a61b684f7076d000e000800307d2036425d847f0342163a06cd0590ae615bc0da84568007000c03cc4f70001000e2a884bb094e40ba000c0e901b2000c000807907ee049a03cc07900020e3c26181ab0352069c0758f3d06ce03641de80f38f021dfc07983f90c9e3e7c203845687f317e432a83e90b660ee427343bd80f200041c784c3035203ac25d84a709260e2c1b38e8707ea0ef41fc817115123c3452643f9942a3c3451643bd92e23c344c54171833a18cc382407981d600041c784bb094e124c1c58f3d1d0e12d40ce863300f22884535897d0e0a236a03cc001071e130c0d380eb0976129c249838b1e7a0d9c743800301d212d41de8f1500f211a40b88a2914f6261c37e893882e312d40ce81970c66161c5138985126e27fc18d82c902e10ef61fc80e901b20004075838f09760ef426181ab034e06942538367096a0dac20485f31b2e10a42fc8491080e113c202442990de161c439440980022bbc1b344059c0619521fcc001071e03ac25d84a71e7a0d9c07484b515d611a41fa8562877b11fc1fc8ec108110e3e1b380eb0002000c06c80e9096a19143218671133e10a422984851f6a12f40d281a703a2123c2468d9708b20e3c2b483f9077a19f4202456994ce12de1fa88da890b000407584290cce19c474380030c7e12d40cb84a9096e28845358a67090a25f225bc4b501d219b4333842901d619c42b184a9096d158e53c858714ed12de21486670cda0004743800301d218fc25a8197096e28a453d856305aa24e225bc63f096a065c2c38a27130a121618d8dfe88d323842c388de88a70004214800301d212d422981271471114e00084290006036407484b51cae01242028a388873191c322874c81e7135c26d839101e510a606c86710cce2cfc06c800306ce191c1f2838706ea1bca1b3c0d9096a12cc1b384290c8e19b4338866714de2a441fa845311d910a60008e8701d618e425a819d032e18cc25984bb0716124c253842914c6288c538897f12620c6c234442981d6000425d84a709260e2c79e8e87033a18cc259842911c626245418705145510a600084c3035203ac25d84a70006036407483f707f21c1c1f443f79d8210121b3c0eb0002036407484b509660d9c21c8587085212ec26184a7035229c41fb83e8885303a421c858706ce03ac00080d9096a12cc338866714e210a474983f787ee0fe221cc4b50966298c07583670002036425984390ce2199c53f83f511c6114e59f8e92887312cc7438a2b033a065c31984bb1e7a0e2c24984a711c6262454180a712760c6c16a8ef886cf16fc075800101d212cc32384bb1e7a129c1b385510df610a62df85870de20fd4549440597a210bc58843f79cba01241fb840508fe1026204842f084a2f12204cb0b082e2c1a1bfc37f1cb90ef6204840708fe139c1de802300920fdc20243f987f210ac2148417174611fc5cf43f9974210842188bc508fe2f3a093c4b717a103de20385b3024d03ce7cf83e507d60ee40d9906f09cd03ae00084b1096603cc07580f7151d068671c85af207903ae079800101d603a40d0845708a6069c71c84b10ad20e1c24241a18002191425d838b01e612ba0b8c1651dee0d3a0b0cfd509cd03ce0008e8701d6000c0748ea90cce130c0d380f31cde1c3422b85af02c20e1c2fe4161896a12c45128a65130224cc4fe8a73020e0b24232860c81e7000c25884b314fa263c4a1810702e103ae00084b1096603ac0b08a8f1d52199c53e840d131e3cf4005801901e623ac4a180b3020e029c5604161800212cc25880eb01ef03a407b866d151a161c53e40f79d0e12cc2588a330716263c18d80f70d321b8c2ff40f7896212cc4a1819d032e38dc53e40eb800203dc743800301d212d4258819d032e1c341c3844f144a2994075856914ea38e43368f41039a12ec49982c11302124c083831b0b5903ae25884b501ee03a406c800300021c2c386838714ca219c7438a25089e0fe41b7819d032e06843198ea90cce02ec4c084bb1e7a130c24988dd0356195449980a71ad2041c0b080eb0d361a7434c87110d161b8c21c80d3026e08ea386ce87096a12c438681a70352073422c80790c9e0fac5328a2514e624cc4c086fd820e119437e470d9c72130c32286470cce11647f885688e17135c38584c30c8a102c1c681228e1712d425884b3034e06a46cb8a6d0e130e242ab83ea8e0b0c6c228c0a704c503de25880e900021c1407b84510966293c57785fd8962291c2c58a5888a317f452b40f79e7a074432386490cda199c25e80f70ad212bc20684111d260fac26e84511c9206e2382c00101d2) (ReplayFast.packedGroup 6 0x5561a488fa8247082c070404b8096140207bc6230c4a3242079c65b05a20d8c3728ffd0dc503665ee8e4280f30b1c12e85ed0cae162403c874f0c1102360e68ea080f31b4436b90628007125c23d400180f212cc2588003096a0234079800101b23aa42cc40d981b201e40018001032e199c2fa838109820db40d2848d0ae604440ce84f70c4a05545f5852508da111400d809509ce03dc1f181230a9e360c2508b0d02ba2b8a0cec57309fa3974093800b08da3aba0cbc0d901e6000427b856d0b2a19c42b885731ff503ce03c800308de1c0206cc079000600042c0863d0c7212d40ce8197033e18cc25984a9094e03cc06c846f147503de00184b5147103ce22e846d08e629c44bf8a63126229bc0da83b7144501e674380030002160431c84b5096206740cb8633096601e45368a25147a03cc2038a7501ee38e4801856d000103de49981cd13020edc53240f3896a000c2588e87144a00042c08639032e18cc7da84bb12662604336866714e603cc53a407980f20ee40018001096a12cc07b84d706ea069c0d0897f1b2e25ba0d0c3f91d0e000c00085810c7212d40ce81970c6606846cb8a391486284c1db892483430fe474380030002160431c84b5033a065c31984b307ed03de1dc83f91d0e000c0008639096a06740cb863309660e3c07b8a23034225fa1dcc4a91f6906865388a630b020ef207bc0010ade15cc1fc80030342115c07b81a7200615b21c7c3f91d0e000c00085810c7212d40ce81970c660dd40e6838f10e61f043d1883d076e21821c7c4b30c66065c0ce84b50c720004001838f06de0fe42fc83b909cd0fe633384a709750ee62598633032e067425a86390002000c1ba81ab1d0e16042ca866d0772148432a85af07ef298c5118a71077b0edc49843b98cda07340e881ab000612d4259897f116616bc1fa86550a9a260a1c7c375039a0694743858106fe16540d08a63144629c449883b712fd0dfe253811686eb130c25e8e390c3a16520b8c6250a7d048e5c98b8508662be2079c2d506363a6c6fe40eb841a0eba01bc1d10979000e001866d0cce0dd2012c4f70a6d000e01b80250926000c00085810c7a18e42588633096629f42538a8301d629fc1fa8607148a238c3aa8de91e7a1d0c49d8a8108ba171c16a8251145503ae000855109ee12cc0018037096229f401284a710ea291407990590356302c07540f38aa213dc2ca8473181606a41fb837e806f00dc237846d0002009400184b1148e129c09140378986069c0d48b7b07163a1c01b80250926000c2588971148e28542538171149900de00184b1006e130c79e81a7035206ac472807901e500de001803708de11b422e80250926000c00085810c7a18e43198ec3094e25c44688927149629341c782d504a228521c7c5c70e821cf430583231371048e27b80eb8e6e0002012c00309763984012846d11a213040d48025024612ec23681ab034a000c00084b1148e122c42983f5149213dc2a883f8804b000c25884b314fa398400180250966238a012c4c1034a122c00181ab0352000425983f510ea29fc522855120da13dc82c8ec907d1000e00084b10966000c012838f1d5203ac4c784a720ee39844b488b711ee0fd416a89910aa213dc20240eb800600941c783bd000216041dc864d0852130474781a50812122c24685731d5e007c07544098c7a12c40cb819f0c6612cc2049031128510a61c784078c4600021dcc38f004a000c000840705820ee425386271d2210221dcc407000600941c785bf000212ec2608e8f034a06a40d583e907d6416423a836d071201e420485f50772123479984e6881312c42598a3305aa250a203c00109ee00942df8001080a0d0482c859a880b0e3c0018001096212cc2028a33108a210c253838107c60ee4260856f09ce06a428683ea880b18f4012863300021604001838f077a171c3a486eb032e08ea1dec4b10966117423284bb094e250a1c7c0250b7e0dd20dac107036a403417e82c11d2105963758350804b000c00084b1032e18cc2598025071e130c74384bb07163cf40d481ab092605944a18a33131e23ac0538169859e05a20b2c493000600042c08639033a18cc25984a7080a0ef447b8921114e0c6c7888164877b000c00085810c7206740cb863309660ef41738968880b0004259888b11de0fd454985510ea241641fbc3e9071203a21dec581036a0c6c19189b0871f12c42598473151a251476189930942041c1c784a709822c340d28ef3022d0e3e2598993128a16043198a952012273a012c003071e3b0c01283bc87c717d42538655077706ac26040258002160431c819d032e18cc2598a5312e61754494810707c6009452a84a707750f8e0da82fd06363a4450b43bd9d8600042c08639033a065c31984b31d0e12ec2538a1712e624a452a83b7863606d21c7c3e3000712c400181a9071e0edc261846d08de29621bfc37f07490ede00181a909861174236838f0002160431e84b1032e18cc49582d30b8e1d24375823b09e2094c50c438f800606a4261846f0982036625383748007000c23780d906eb166400041b589463c4471b40d9836a000406c800308da3b0c22e85810c7a065c0cf8633094e41dc2608e61034a045c221906d071e0fd44bb892d06ea286a1c7c8b11142231c1bac10720f906d606c800308da))) (q (ReplayFast.packedGroup 6 0x2074268836d06de09f4141825d0e220dcc2f98d1b1a02348c23c86271a550dce40e825d0e2209f41428021001e0db41b783731c0a38c471a84791f7638ea1b9c81d04ba20a4271802104de0d7e271802109a2003c2ce8da902290a961d384e3004213441b6836f1856309c60482a5103a09bc60d8c13050a0974618871108f2189c61742a598121d3460b84f50e920e9c1528c13050a0a0c39342a5874e0dac1b78b3310ae0db46138c2b184a1d9c271802106be0a941388c0f05c2015c38883fd07f60dcc3778e5b0cea0ed41c1474d86de30ac1d384e300420dac13b8c1304de09c459982e110ae1c441fd88548e9300b401c8c088e8313440078e4e8e5b0b3c3d046278c4e1672393c2c106d60dbc59982db05ae215c42f819f16d21e82283c50720c1116e1b4836f1b26388c69684231c6904b627184d109be13641b5836f023204b422d87a68df70dac1b6905a833f1bec0cf884d0042003c1b5836d06de199c38d884710763cf4236884120b63aa43cf810f108a20fc6be87bc8df71bcc37d82588e03117439346fb8e3a1c0441f419f833e1cb4424836b06da1bea396c84907de20fa0cfc19f0f7a21043788847039a181427184d106da0dbc38e883f076620ec8018c0b108a212c2ca83fb0b0e38b237dd05b07ea1de20cfc7490ef2067c4258de91075067e302819f0e3a20fc3a0884106de0db40b588270de61fe42a584b5094a1bec39647498c0a067c38e83f1107d1d060ad860507e20fbc3bc8849095e3d2238ec36b06da19da38dc4a70e091bce12586f28e33123c242471186da0dbc414816b10b51c3e0e5832b1d611bce12486f28e1b1ee459987c68e172fa45f28be28e0f31d465b470586da0dbc79b470187e21de237ec4d109be14fa37dc36b06de16942d1881b16662112379c24d0ef20fb441f83f310911bc6254848a8da316bc237899e87db156c1b5836d01960fb2180c3011e1e1efc7a4876d0ce21e3c74784bb03861ef422e847308da1f343e382d51e75122e0a6848a8d47127c24a889086030c043e246778aa20f92180c677029620b43f283011d1e2102180c36906da0c043ac469d8492088a34cc81f166621da345c24d044519de010800f022607340c7463f8af6102a31ec58708ca40fa31cc47115dd09fe13f8297090909fe13f8ccb050232ea13fc27f05323552243c655090e12aa319c61f0c2e1952182c3051e9518762a88d4083e3337c0f8460d83a238e2303c5210a4619522ffc3d107aa326a2fed055202910be27a842e8be734b4663828519c5171e672810b11f116b6336838a8b2f35c46bd8423198d15d632786470bc110be01c8e8106e510b6784842b885a33ec2158d06885b10b42178dfa8ae306846578421196915a63988f84818b14342d7839a8187031406183c08ac70f141e98ca6880b101448f454f88c6047433b8fe88a9b154482e45378b7640020f8c1f11ae9147e2828f5c8a03014c7b644ff8a22080c73d81fe89fb401c45e44f1813e14c411144aba0d6104224bce5b1681123e142829705363372242c48505060a546da44859a0e09f4673447b9c0e10dc6fb446982361a8c244445992c63f8c4ae418d88b22c2423480a3031a2e3c23d8b6b13b60a645e9447b88d2028c22c847b031b0d0c0d581b106820cb40c6832e88f71164584827f171d1166023845888d311645a18ade88b31164592846888b32cc422c8b6b04fa2e3a234cbd3166211641428b6a88b30d0c1a289db17a60a6c78b8b0884e73ba4139445389423a52131c0ab04c510a672a8112882b07240c744098cb6050c24e8262880f11cc74342e58c6a0b92185c4ed03d101e61858078880b094412988a507ea24f21fcc14d1bb612ac0c7871903210fde2d885e087c72fdc5fd43bd81fa2cca1dcc3a31e0d0ede0e28f04871f16ec23a437587920f4c6b643658a4a0f0a1b1cb1d15850a7627084d30a7d098612f8c7b078a31f212fc3d30792374a0aac155133507c60f28cdf1b720a0c68941b589da307a0d0c415085632c20cfc4df09a214da0cecf47032f3aa429e41478b120a72073c147031500160028b2101ce067c57d40e7800a2c840ce80310e1e039c0cb820703b20d0c1a28f1716be09743eb826104ee2dd41068ba51566014c33c8b3a833b065c002834306822b540718919162e2d7c5a882e3158e2e0a073c6490356039c0ce8b8315aa2bcc2604197800a065c57d8b21033f0a0c2cb4197832e0014590820703b20d0c1a28347033e26543ed81f103421c3c0188f1716be097c33a86ad166e390a0d0c00516422b540718b5f034209f45c141a186860d04563419f86860d04073819d17062b1c56a419786860d144cc819d01c6065c5af419d800a2c840518af11ec1065e1a283431332039c5c1800516420a145928ba881cf0014590822915e22d42002c005032e2d7c1048b7509fe09ec5d44005840e2e94282819716be08245ba82a104162acc02981f70d7206740ec834515aa3d3c38780e7033e00141b287d71736084c7bc8b50833f065c1308b5e81cf2b54387820b1e9e081c5d28505032e2d7c1048b7505422acc02981f70d7207641a18649068a194440b800501ce2bec0f68ba90bb6170c4f64197832e08245ba419d8412081c5ba819716be0a84105804715662dd41a2834715f604c4485419793b6147c5d4829315f5) (q (ReplayFast.packedGroup 6 0x12cc22881a30d96008400b801d001e0ca411c4451828a050442d86f10f7d113600183dd049e0b04271802104e2079a1eec2c510390ca610987de861f11cc152424f859e093a180c66d08e61782127c19f0582093c26f84d104c7094c29c4257864a3b82127c003033e19bc379801d09be17dc193835d034a088c17c416384aa2172096c5e90bce132207bc85707f61c42001c0030df902ce1e9824e8007000c0b184e306da0dbc059812d07a603dc652858f049f108465640f781ee000a096c36d06d202cc1b78e0d1d52000c0b184e30042003c2c78e15084a043c68440b39d52000c0b184e300420da4007836f078a0f2407b8c990b1e3284212810f1875000e0018627003a0da4007836d1c223aa47a480b319520f1464e40f7895a409a001c62702c6000c2498495094203dc180870510660ca43e440f781ee127c09687ce82cb379464041638c4e1f9418781630cbe0594441836f06da000c416816b10f2007426f824f0f8a1a2c35e424f8286126c18b826282c7067c12b87810e3a058a0b2c6050df904b6249848b0d4503de25284a11105000e37e871b000503060e29044800703dc333836b06da3aa400184c11cc206a41f3812d1d1e03043c0816387e2218a060c19f0606126c18783d709c6134426f84d90dde03043d385970f49030632f82d50e75000e23c869909263aa407b85ef09620cec187836b06da0dbc06083ed0de60d2432f80030f9621b437783b308fa221c44686df0b4638a41ee872a800703041f6847909263aa407b84e3049e18a42c78003025b1f0c1f8876c80070c3c379865f03820c0c00186e906a1030634c8493003a0b840108ea902b203dc060880d0f6a1c74400847d0e4a1a84096819f1d721f4a096c44d1d0d030634c8493003a0b840108ea902b203dc19d830f01821f2c22a871d0f86152c39083f10cbe1db40cf844d1e8d030623c86990926007417080211d52056407b81450962199c19d830f0b4a067c32f81c10606114438e86ef02ca219423e854b01821c9439086a70d421bac2d08163025a37f20b2c65f0e46059439246ef833e0c0c0e0830f0cbe05141b5836f16661e641a786e90d3e1b7c0b1847d020e1e92228c19f0606197c0a2833b06d60db42288f3d20b621b42a587210b462174236888688a3067c22887868b4b134426f8e870a7611363148e9103a60d042718017003a136438e82570aca033431981b9055a11342de44798d32124c75480f70bde12c419d830f10fe1f142d2871d10c611f439286df0d421bbc402854b0e560fc432f84790f011bbe3798eb90fc91696187836b06de169234cc55f0c4d000e18185ef06d20dbc34f86df1d76000c0808425141103de07b862789a2137c29d40f790f20c3c3f4871d10d20dac1b68ea90f920c3481384a1015603dc2c58ca28be7317c62345a58b46169434c44b586d60db41b78d1907b63452187c5f30e3a21c444084e309a20db41b786ef1e923d1c313885f08da222418786f11d52223c2ca83b307f638b41e98437194a061468c430f8be61bbc7a3888110be11b444487ab0e3a21c4010800f06da0dbc3e6810f020e0c3c38d8d6f111d0c3e2f9885f0f561f340de86ef1e920db41b78897095e05ac41b830f028212d2313c627111e1c3638d86fc896b17cc38e8871049e2044060833f1e8e12d4440846d0f5622247668e368c4f17cc3778f470e3a21c4440836906da0dbc1d98e0d10be0fec31346ef8be61c7443883f10f15189e23688888be722541b5836d0be6416c1f788708be722541fa878a8b2f0db41b78e2a8ac70cec19f87f48a8f3cd47348fb8833b0c940ce447984ae067a22dc2d51fbd11561b5836f0b4616943864409863610221ebc3d708aa1e84230885488ab117415243d787ae1174152885687fb0f3470043d788ba267c322836b06de3f8422a43a79abe368c1158c84870717ac32d860a86e715c464d41e78b620ae20cec14b05e5045608a81e7033a003c00e80b483cf0da41b685631c1e0f2464d411587060144010801d001e045422d88550f8a079c04180b283cf3a1c0f34331852e0a5469641e786d20db40f3836f033e0c4c1b98629066205ac257438389c60da41b68383140e079a1c1c051003a003c842437386d20db46fa41e79b4a079c70783cf19350d7e0d484c2854b0da41b583a483cf0f2c1eb8ca680a30e9c0108017003a0da4007836b0e8201447058c211ae200ac15287df03ce0d7c6eb8373059e0b447568e2086bf0dac1b78b3310ae0b6c16b885f033e1e8432f81c520922152152c36909c6008440e826f1b6e0a14141825d1c4634341af882880a30e9c3a084e300420da41b6836f00a235dc6bd82a5103a09bc6a8825d0e2220a423c8d7f070635941fe859710a90ff6010800f1f750e0e6a882811f5a0d7c6c042a5874e0144152872d06e70e9c379819f04a609441fe877a854b0dbc3a08d7b054a108442a42a58e82356c1b78d7b07061c9a0f4c183016101461d3805104aa1dec38e83f110a101461d3885d00a20fb4125885107e61dea028c3a710ba1d04152836b06de0dcc59988570fc213d43fe854707fa1dec128819f0f420c4433081c5023a0b3c1a58f8d0dc2042436281e900a6014411e43fd819e0ed6743825886e7138c010800f04de0dcc089836f1b7e338c1c1c42310a90dce271802104de) (ReplayFast.packedGroup 6 0x2d74234419f86de02e209fc2e5019e078c0f0829d1c4a007c0ee801b001a02c43ec80a518e6313408682831871046e00182e5019e078c0f0829d1c4a1394269801b09c2136c006813f08ee02c408d87d9014a0584645837b02870f14643411b827e0fe41728233028612c405c81bf017e078c0f0829d1c4a0cfc08d867f0346067c37086cb0dba1f54725834b1cf218c415083fe8237078c0ef811b0faa14dc1fd413f87f20b94067801b001a04fc058836d04660ca43ea811b82361e421b6c29d03c6078471288310fb2129c0528c91094220aa194c3f90466050409f80b905ca06fc05f80cf067e078c00d81df001a02c43ea80a718e6318456982a106d904fe1fc82e5037e078c0f0829d1c4a02e40ef8537027e0ca40cf84b3169e20bc10987e686530ca411983fb8fce04743c84233837e02e405f80a504650ca614e81e303c23894417811d0f3504fe14e81e303c23894272801f027d067e05c80bf067e078c0ef867f03461b843658e4b069618c432f82c10436079c1948834827f04fc0a0819f10610fe606781e303c20a7471288250172006c00680b10fba0dbe109836e87db13040d382be85cb0a740f181e11c4a0b921eec0b907af08dc12c437f8506335a1b7c1e303c20c346cd8c63014a1ddc187825d0ee50db658d834a86d7205441a836983c6077c16d81e685b3078c0ef82d880f31fac03c87d886b7134c27085388653084c3f5430f83c6077c16b82b9056e19140d3835c860b072c77a42d985b2079a181c7bb014a1dd2172c2e50fb20c743dd42e5860e0c243d741d5860a30340ea42a38eee1dd4181876a8433071c82241f385be083a0cfceaf06fd02e605c824d033d07563c180210ee9067e27084d30a75057e1f783f50ef902e600181f30172067c0af81d504b21d84323864303a2062425e80d51016139400f84d309c2136c1f787ff0ff60fa423681611d5e167a0f9c15f03aa096440583ef0ffe1fec0418eb283ab067c14e86290cca1f440af87f71d5212ec3d987950ff611cc401904d101d067e13180b90fa2098c3d9819f05c20a8c3b880a502be096464984ef03be318428281e318e60784631855f0eca13840ea829d02a614543f9872f043239440f986a885c3134c27082a584aa14ea131cea90539067e3e8815f06221fda0cec5f50c55057e3e882a502be1fc43ca82e1101e0b34131819f033a1fcc12e80790912204c369832b0d9a1ecc0828fa0854b057c3f8879505c2203c1668263033a1fcc0f181dd03c2097403c8dad1a9a366c40982a504562024639835b04a2006c00683f901610b860af87f104c6078c00d81df001a19bc16e82510ee20b8477087b3016202946308c79054231ca170c15f0fe21e54162825103ba094c16e815f0fe206743f981e304ba0b846a5415f85ae1e540f181df0a6e201c08e8263033a1fcc00f81dd03c200340f382b9056e203c2d0864f0366118c17288130e1e1ecc08687d1028204141698cbd02be08ac66a42e5901e098c0cf819d0fe617b432b825310160b943ca84b3033a1fcc19d87550e9e1c543558fe90a8a0df41f587fe85cb196430442e18fa2067c0f184d3003613840f0800d0a723e643878d9d016208ac63b419f833e098e0ce87f3060e1f420cfc19f09a61384131419f833e1ecc2c0866906561c3c6688809054b06743f982dd05ae203c3ca87f104ba3c6436d84888547056c0ee801b001a1dc405880a51899067e3ca819f101e056c00f81dd001a0b4c082810d049e0a8c1aa8cbe8547078c1aa848e849f078c0ee8cdb050a32f20cfc803033a1fcc3ca819f037a114a0cfc6970dae1a6c36a819d0fe605040ad801f001a1e54086819f05820b643f8811b04ba0b94151419f83c6077c0f387f1058a09740828cda833b078c0f0819d0f661394269819f1c4a0bcc40981a5035e0c8412782a50b3a078c0ee84851ad50a961a0800d1ccd093e3d9832103c6007c0ee800d0f2a0434082848f197d067e0f181e1033a1ecc010880902860bf41938813093a17ac3ca8f210d3e1d5c40988030b1a183a010c1570041064e2aa8246825f1844316860e822b110c60340f785ee0bcc2978f9280a3172c2e886548043078c0f0860105f500760e081bf0eed005e1fa83ef1145003e0e286951f4d000e00183d7002e003c00e80510c1a0a94042401d803a000c010847307ea1dea010c36b06da416c0018021001e1b4423988570f42214442a81130e1a0424097885a803b067c00e84df044600840c98017001e1f7c3fe8115103a2174271826f00061b4438e88570f4221440898855021212d41fd80f710b60b8412e8213060e1c6c37883351b35067e0c9824d10b904be1fd84b4822b000c16d811504aa04bc00e8369001e0db405a8260822b0454001847310b904561eb8114825f04bc3d08193861e000a0b1c6230a7d04be0978193000637a40b14193825e000c128819f05921bec6f4866d049e008400b801d001e157c414881d049640e43fe90750bca064c3ef42398cd6176a09cc5b1060104be097836906d60e940978473000504be09783ed0ef6214412683f310b904be1eb824f06d60dbc2b183dd166604bc414877b0ffa215c22881c3017e12cc08e867f0d1e04e40848854825f04bc3fe41358c9a18aa097c44d03de04bc09a836b06de0f74599824f0ac620a43bd8857017e))))) (q (q (q (ReplayFast.packedGroup 6 0x22c226ccdc9078a372a269c62b0c96144c05d421f9b0e33341438d9081ef181c319853e8127024c07b821e813b02745f544d183de081c77482b10c0e0ca2264c091203d131632586430bb512fe0bf817303710c6625f8319062e263225fca310646259a0b1c4f702c512c66e8829b19d10fe622a83f8894b0a6c64a449d80a614147b24495852635aa21ed055016910c65fe85df09ee115220ecc5b0b86317220dc0dd01aa06e2085c41b0212042c44c441b914a041445a4413917622e416588c087bb289c16489fe874f149c805436b852e0a6c1428cfd05d633821b4c29b1c090d6e774826e86b33efc17a434f83923cc21a4c0d118390cae38c84b1197d0c0e11f84f085b3037c0dc426384c60b6469484311a150b6620d841d1a25098e6878d3084bb17dc193862a849f195c80b42318cda11bc5754075805601d20f0c6f70dd9077621e868483ab002400c8112832b16a4161825d032a0d3a09fc6a51da9046626e84cf0a75043e0038bb481730d0c33385f702c102c62538e60804317cc6c28c61045634da00fc5670af1007632d84a5014e04fa00dc21b0c6e3b5200ac263023600541298337065a138400d801d004207840f19057035e1544087401582360f7400a832b06b5005608d8355003e00540ea81dd00360034058835b064e046405c87d90606093c625411983c607740f08db1074e1f5412e87d881730d2405c81e303ba084c3ea825d0cfa36c46a580798536336a00fc29f002a007c0ea80b9046e046c27281e309a613840ef84db03c209641b483550fda0d2415c82b70426192c0d682fb06d5005600f84e503c6134c27081df09b607841608079053e079c15c82b71126192c0d682fb06d600543f64079803e046c26984e100f20b141678819023212541b5411980f20b143ea8015104101e60ea80790172078c0ee81e10f221e5c12e821302320a4469c4015802a075408d82fd0172084c74681190d8e0a4411841e98b5e177203cc0b9046e096408d84d309c207a429c401f802a046c05c81e303ba078400f82c105a20b1c169879d06b21e4424e8589052209ec1498d391976084c03c82d90826312405287b6893b007c16082d30f22075405c811904260b6416382d30f2d0b660f181df03c20ae415b864b206a1e6a0f4c3270f3504660f181dd03c2367413b8d48803f02e411b811b0782007a03cc11b003600340f4401f803e162c24e87e2803f075424e8015017208dc0f181dd1b62357c1418cf904b2007c006810d0b7e046c0f181df065601e43f78537056e1e443f382d90cae04640e18463201912760ea80b9046e046c0f181dd00360784006825906aa12746d88d5f074e0a0c058818319f1127605c81d5023608dc12c83550692084c1ac81dd09a6006c270800d0b12093c20980b118960c0c24ac3270a71104e08d8257065620e2127c1d50692046c0f1801b001a08ac142829b18e207a4127434983c607740f08d991a760a146d14015893a00543c480b9046e1da41698495097d005624e83690ee60054010877504ba02e40f181e10ed20b146cc82130edd005624e84c506d21dcc0ea84e5003e077426981df001a1da4162801508e2083c209877f02263d541f14015893a00540ee81df001a0d22262c1d50bbd12fe3b581d5003e00343b4810d020a093c67c449d823602e411b83c080f3046c195832500f10f061aa82588693021410741d5823613945b1415f8cda0fa41f281a9098611cc2378398821f0f0c1f4401d803a043c0af83f1109d057e270801b078213940f1801f03ba134c00683f1107a3a1c2398e5d03aa044c2cd886f03e2162c1e281e303ba34846de82831af1043e00e815f021e0fc4435410f84c6043a0eac3f110c1043e0f081e30692046c19b832d20ae0694332811b0c52130200ec01d02be094c3c2401d803a1ddc087878d02be1e140ea81c50ed107560ea84931e1d07563bb865b02360bf41a886e30e7a075200ec777021e1e3408d82fd0ed6007419980210f061274606410f8efe1df408d801f0036138400683c11d520e043b5810f0f061da408384a1076618a468e43d78abe0f5a16cc4e509a6138426d85a30b521fb416c87d480f31fbc03c87d4897b094c19b44b580ce3eba258cd6b050e3532256c0c90045126e32d83191dad125629e870f04b1025604a8045016a123e27c85250549122e32786470bb5121608482cf08c204747fb834a88fb01247ab44798a36131428c41618a123bba001c00302c111de00185f881cf000c07344698006403a22ac0030b5511460018f9e889b000c2ac43ab80060eaa1fdc0031c050fe60018e8886ff000c6d740bb800602ea1b7c00313e90db600185408047000c01143298006139a187c4a9097d0b960e28c6485c306c432a42a3838e08ea13fc2fd04fd0a7603484fe84673f0c08d41b589ea06d20cfc0390e7105a62a985c8827f07140b4406b819201aa08dc2630236078c0f0829d1c4a1eec172867d033e04fc05c419f83c607740f08d9b06fe34f209fc2130f5d046e08d81e303c20a7471280b90036003409f82e10ede0a8c3ba80b1042602ac631413f8692094408d81e303c20a7471280b9003600343b7877501620dba08dc0b9067e13940f184d30036138426d800d019e02fc0df82e502360d24748813f028202c40cf830f05ba1f543f6879304ba) (ReplayFast.packedGroup 6 0x11b41d480a71d522c0410784fb0a7e078429281cd057a0fa41cd80071c9d0af60d78ee50315078602186588133083c27d80a71d5214fc292852308060ebc787858f16020ea4236856504a6000c33882550e4213f40db80e307d20264574827b1595029e129800304aa005405389110b560cda053c565041e13ec12980030ce2095400a8911014e14cc2d285410c2e410415e40a78ce2000c12983af08da24442b28255016e078405380a91155029e3a480a70e7623cc16a895883c3083c27d83450b2a1aac72781e10016171a0f0c60503c113f644e80a902a9026612a83af08da0ea4087839a8007095427e82610c1e14947cd800304a6083c12684fb09e214fc754862901563a9c4af8c7880070984292860f1f363d343388255002a0ebc23683a9097212d42a6820f09f614fc07b84a70c2e14342a083650006006404c850889fb2d0c10740ab815613f2164ca03059228ba243c445090d0c3618689a08d6b1ad448d82c513dd05f605b80b5002205f23a6c8f305922522347c74d05a21a3a3a6c8cd14390ae604c83c281430ae415b85410366149405041e183c232346434659816a004432c47499176230416a889a8e8302640dc473b929a029c45d41e1990e324c63081e117d112ae72e800b09551ce6333862909751cb60c280b6872741c41c9472b9fda09ba394c42f1b911c9e2a082bc872737541c98fb30a1a0af2313c6c10c4d1c96751902d048d1c8e2ad80cb048d1c8632a81610b7903be2a082b881db00d47c580ef01da106c767454b8a96321238ec0d50e511c6e27b81190b351c662288e928e2316bc5fe44b18962355a382cfed04e11bc63788a1f06422592378c315062625ea2ebc3c51959165e47188a508c623a225bc9a31229117e1f784b6882f105c2cb845f08c610122cbc92308c228ba20bca3512421194515428198720f2467e427d85020a5c13e8db8850335d41408d4e8657105c64c427f84fe0caa18dc3d30bad0c6618c89cb135e0c6c4a9454f94fe24f42a78a868aab37c41e48c868937186c30985a4886b2d6c72f41ad835a126a20fc6f10a7902ee2aa80ba84c7165c1318435083d183633686670b310fde33683f682cb37940b28705079631f229cc4f70c0e184c29c45198a320efa07ac0f901ea1834136470f8a320f0a294c6630bb514662948518881b11fc206470d8c4615b237dc6fb09e11c166f28c7a8dfb198c26d45a5868a169237dcf2b1cc91bde48289cd08c2271a379c64b0c861762352c6630d491bc627b861b0c0e14ea24dc1a70315126624c849a859b195c16640e78236039a36dc1c50db51bbe188903a8d43181435046a38afa1a8a090c1211d950976334825c8163199c05846df80723ce236ec08100fa020c00a80228c7b14d42998255002a0ca2285c1ef0a1502ce1e280b2859b0b3431e46db88be3cea369cdd7078a378a368cc7f0792378a366c295052e33e2365c1411e41179e15d8fdd06dd10ce1ea83d1190d0f1e1e385e6883f107c2198e1c8d8f0b4c51746bd85a20b3c49f468f859e24ba307c60f0d1e0f5463d46b585860b3c489468f8c1e37620b3cef702cd17fe2ff8cb307a6387a2cbc96b0b2e386413145e78d1e38442f346aba026241c16789b4875714d433283ab01763baa353c3fb0ca907f633281ef040e077c0fe45598ab21952350c6a1204a26da079c31501e51a9622a85eb0c261952351c2ed04d906c60a681b0869f0cdc1a7832e8a370df47f441b183620b840a5851a8d430c54189895a886f10dc2128df2869b197c1a644c9808a132234dc5410a251a667a1840f0bc1142e103850a890b0714242469589d61272347ce1119391a2e1158c108cff31641168d448cfb08bc1148c6a8cdf373c6ad822f18fd02860d680a106dd1966841839a8c6f31e46ab822b1b3d18c629a85330ace115426d8613003d18b66d38c910456359a313cc8f0c4e31a41148c568c4f08b41178d428c2300645f5437586ea184462745d7878a32aa19ecbef1d060cf42eb43c787aa0f1c1e88c968c431d6c36080110735165682c85948b6f16dc28945558b6e1552308c37518a5183e1e883d3190116ae1a285670aca14cc2d5460d868606e2304c5050d6a2cea22cc4ef09390c8e277802b1fdd0c3622c831706460c3450541fd83fa18022f9c5f3125e244c165891a8c0b0c4418e831f12d918062998535017616922fcc6190a4614fa2f9cb9105920b544fd45f1889e19522f7c57905f5158e73b85628bd711542ec45e98cca16cc32a45e7878a32a2297cebd0bb616c40ff42ef8a5e0bba2f0c6011fb5146e303860282fb05f428d45dda0b23c9227ac01109e9175e25a839a8b6705841cc85b30755174e7b98e7b180d0bbe17782208b8f41ac75745b999ca171c49e45b58a6619942d5c5350c3216962a086548b43192c17682ba850f357c6a58287197910ce21982628b2f098c21b896a8af3148c2b1c5fb0651156677585b7065115561c6851284d309a417d86010815108e21184371961154e61d8c45084230fa2a5cc7f0b82320a2a2c161072d15062dc85b5065114b62248e1682f305e43a9451b979602d409590548a3314b432a450983723bac09544ff8b9a174c32a44f5803204aa273c629066d139630c86210ca9138e16f84e18b9e175c32a44df8a7e17c419444db88aa176a055c0ab0152)) (q (ReplayFast.packedGroup 6 0x13ec751853b0c2217ba0cdc0990a7902e613e84da813300541298565075e0ea404c80b908e20e341ee82de8173026429a85330ace159410482030abe005405c8271053e0d1424d85410b4a18cc0da847b1e1e04440f040b9813214d429983a90ace1594129801504e20d1424d83dd0b6a15042d2863301720e240ce819b134a1d62138c3af04a63f5a079c32f0969026604c840316020ea41d7824d04a63c94236862101e6124c7878337016e134421940f3960209341d483af08da18842018f250412094c0798f0f066e02dc14583cc81e70b0412985650ace0ebc22e83a906fa16dc23680f31fae100c7928209040615347ac811103aa044c6ca8fb706ca09c40e28427062202ca138c35b07fa276413880b287fb162c58c85a313a20c441fe435b8b1a0c541fe40f38a9e0d6c188834b0dca1c5433e80f31db624fc54086351e8919f654589411fd22a0a2dbc20908063c9458083a9075e0934129846d0c4219f42db8f0f066e02dc2688433051516de160825307520df41d7846d0b6e19f4580824d0c423f5c2018f250ace159410482030a9a3d6408881d5022636547db836518aa02ca2a6c345053e11b40da855f03c2133420784a9066e09fa0f0cccf03c2419c2a645b7945e28c451584050cae16242db467d935e26c447e88bb136a26dc2d1811d0386195c81044279212241c44d89030b0e109a2a7c1c5038e22921adc9cb139203cc4d7417f8a9e0d6a0b6c0b7008205fa086c16d021918b604780cc8c0341ac39045d18bc20aa46f745b39f4a23d22bfc57f123901765b2805c8a17142c0ff44f39b920f4c63c431b863613ca211c205075d00962b680250ba2172c30343cd822213441e6842289a304440a74417824a3dec71f43dd868a105a183c30707b909a6207826889630b5436d428d851a2682205c5570815029e33680a6892b196c81b44358c8a16ca20bc6650c010bfe0f184d0832b0bfc0ca426981f609a21ddc3bb1929097676e825d1efd0eee6d5822b1ad50cc60928e531c7d0c1e16a89f085170a2c33f862c856f3004601428d86220c1c18f8a0a84e30c4418f8a3681cf073407341538a4e054c76e426d886a1c8a0cbc23509ea0d9207ec0fd032e0442112c5271dba025c395815281f309bc13680f91d4d03f607e822504123a42112c0fd023214f413f812505ae09bc136801901f23a9c293869c81fb03f427d853b1c9e002c751819702320a3410484fb1c9e002c75181190a7a080412c82250e4a3b8c138428d92220b7c13790431cc625844d286ef0b161b0a112c1f9056e06cc39240fd81fa13e472e800b0a76046429e827f024a09bc3338610833b199c253819c81fb14f433380fd0982065c13f812505be03f429e82a7068a129c11a80b70d1a0eec14a837481fb049416f827f0a7a199c7238119035203f409a862b0bee09c400c82251db103f60fd827f0972129c19880fd074a0ebc3808e6f06fa01b420b4235846a1d041b2411380822f2c089428b8cfa18b2092c12503f71cec0fd8495197d07ee146828b1995049625886cd1abe0a6465e406b80fa07ec092806a8e531ca46ab474989f20eba2bcc57905f11cee14782890522341a02ec05d03fd1c4e003837a8d873e8c67c468d8502196414b8cc3079230d232ccd2106d30f24622426b9fda09aa198c36906624074663465388e616b2123ce851c2e091a31fc1b70ca60fa2318c3890aae0f92308c3450552181a1a4c34919290da668083691ac90f9e1f483e70aae0e62302ce5d0a16406a2fec8b112ee0fcc4b745f18be20fd41f88a768be323c41f788de8b6f118c2d1811d0e26110223bc00b1fc906d623b81b51aea13ac6b9459785520bb432a455599f60a6c6fd43bb87761552059c0b30aa9153e1a1826a829314340a44417882e165c0e383f50a9d16ae3338e608afb117c47383f114cd02ee05d8558887b41ac21e43fd87fa37ea256c66d0bd505ee0bd874a8633301c7378f7285e3110c207414f86320c340a78262831706bc0d4818a85c30a9c15482f105c206e2063c0c7095915ee1f580c706c904d6323813484e73fb41394553985a3a2a205c3910b6d05462058eaf0c220542059c3d3078a02ca1ddc3fd07760a6c66243fd87fa32522a6ca0503c22cec6674509852a0a5c689443d9d6e12042f8843c89e7384c1e48c9e816702cc65240d98a0a036226dcd611b660a146fd407f9e2e01fc2be8ef085e306e41788704899b110c20c44b584da09fa23dc5f50c7d11de0da84f309de389a05dc64d017510f68358eb4885f412c7f444239ace10bc6fb42f59ce2167a0a7ce4d01fa0bd4179857b029d0f3623d8d02877730e41e68cfc857b35d414c8cc0846b149426640f581ea09ba0bfc177087905ce0bf81730bf907866788e1b1a4e108468840f188ee1242069c553084634d4650404781e23ea2001c671008e026400180d304a605d42ed85b10d6905d620189f281a719c412a80150a6614d426d863102c60eea053c5af1fcd026623983ae808f011c129868f0005011e2b2820f09f60794129800304aa0ebc23683a9014e07347db8ea91e1e2c04201853f0b1e102c2928099068a078415e82fd008e05d425a839b07d202f435588ab015208d4361868d01a613f42a9842305263282069c1c301a604c461e83c5187513f649f82d108090af612a8565075e) (q (ReplayFast.packedGroup 6 0x1adc08f82c70a8d01260e48db9030600fc024806683932dc40ed806707a631dc1e881c91b89076e06d83d318ed060e03b818300ce0e7c10682511b621a3c0f386b480cf08646aa8ce716e20a3c0338db08307060c0bc8dc3073a0dda0c1c39f0db105e606780771b12371c10c8d5509de2dc460a802b00a601cc34487350a3e02b46d84137841a08646aa8db11c7e0a3c5ab8ce6810f1b9c6ce40779b8e01dc11f8d9d046e08646aa84ef040a30541018db10492092c0fc818318ee021c1158f7d0d5a1abc35d873103b6131c28b85bf02f101de03b8ce704323554101828f1b6101de0c18c770432355403b822b1b3a07546144077840a30541018db1030631dc09b82191aaa371c79786b10d0e3fac03b4137830631dc10280d1182901de6dd821d1b8604dc03b421d87a60a74603839d1b71060e10c8183040638fa10dc5b10a51060e1018db104323554044828f19cd02260c18b7101d9021e04480871b7a0c0c6ce421984322d0c63b42198e7e078e1e98db882b3082c104815883471cfc001417981a2104a086cdb10026001c5b88e3f1aaa0a3c673874b021a05e20cac0d705b103d632a80511e060dfa072c4fd0d7a1b1a060c243041d02c621081b8813302c41b9408b856609ca038c2e101e901be1198294801f23cc4a7806f001e078c2038673068241642c78e8e80df253c4a68195052e255400785810272256406088ad08e601bc10c82a312ae196c83d862312b501be14b8955001e16044a6813912b211cc154806f032a071408e86e50d261c54762844100da0df41d6406f832a02644a3829712aa003c2c0813912b2030445680bf038a0cfc08e84b30f621eb4317863b0b4e16a415186e50dd21b8434981a30d8a0ffc10d808b054e071408e8fa71d8a039403780710cf23c8a0cac29712aa003c2c0813912b20b043a685b10602253a09cc1c508c6168c16a8b18801f04e445681c3052e2554007895912a612c44a6825304d6255a09cc00f12b2254c14b8234818337a44a7400f8182003c0608953052e25540f187af05ba253424286a10dde14cc29a84550bc5003e160829712aa254c230811d12ae0b744a689ab001d03064a784730bbd026614b89550492253404c84b112a5026609c894f049609244a6829712aa1ebc4ac866d08e60adc16d8949041a09344ab80c10dca1b54348825b032a414c2ec894b01320bf415e4099843a115427c8098857b12144a941958492253c4ac824d129a255c330829712aa0adc16d8949038a0d1c0f1858109fe17940ca894b0bee256c17384931e510ade4a7895908e604e414b895512a626ac088846119e504e64a78249129a0b0416a874d02722562154c29712aa0a9e2308952852f0a9c4ab8671129e11b479e88ad03c60a5414b42a783c6253c14a83ef12a10a56236838708720d7c1f541e383c6253a078c0f1095d078e32388f3052a254c0f188ad1e7a11b411ac23512a9078e0f1829787e2254214ac1e312a225646f483f11159078e11988f30aa2255c4aa81e312b20a544568953046b12c411a4295838609aa0f1c5510ab6078a119c387046509ae32e904912a508d6128894c8467191c327846d1189078e6f4840704b107260c2871c827f0cec05f813e834312a479f416987ca0fac0d9823482b3080400140c7835e031a06ec40b075503565248a3907e62342058c1a106563282057c70b056e08bc34540ad84aa14f4754811100cd024e61c84a51899019e033847b1e02092c12882090126095438f85ab1d663f5c2ae8633055209fa049cf0100ce092c12882550e3e16ac75986170aba18cc270838f05bd019e0588ea90162072410482510406092c06a8067015a0b6c13f826b01ea052c2fd809305f102b608d80d5015a02bc0e482df06de12fc79880dd057e1afc382826309ba269420a40dd857e39cc382406781aa092c12880b1015a02bc0e48255069e06240ac82db046603740f18de71fda0bd41b6826300ce05a41d483cc81bb056406e82ef0a56138c2d6423381aa02bc0e4823301ba39cc07a42339ed63e4a06ec32f01ba0d620acc0d5069e02b405782df06de08cc06ec6430ec102c6780829505b6092c582904f01ba035433182550e3e02c41188de90b9e04ac20d905502b21c3c2fb83e7084d0a5623d8f010412094406a80dd05be09fc7f682a70552106c82a85ab0162199c264870f02b20dac15e83c5052a35e414c8cc2852b0a5c14a8d20857b142415e436b89360f146b1836b1c01126e2aa8d6088f73c0431485aa857f0afc3228e6088e30e5c236839a888f093c219c6352051019e033812a884f15742704425a05626ca20ac4151c921d62210c44717e10ff67e68516865715c419543ed82c20e621e6cc6f14910ef66768de1084a37721c6c3bd1cf5024e7c9809309ba03d21adcdcd1ba210846e442e9823615e2145c4fb1d4509f613e894f062626b213ec311063a2592138c64b0c8614e207fc4f91d45031e0d980ff018d066e106809881d714d4299869b07b9026604c82db05ba3f5c1d7409981d6066c04c856d0c361c3427b8e8f0b363c9c7eb856f04060fb20f0c7390a79066e0758099002a11b407e83551fae066c75486670c3218a419684c1034a0ea40f0820304b2044419686290c32046405b83c702a21c8c17481f107a60f44383415182a2154a0f0c34502c2) (ReplayFast.packedGroup 6 0x54e8278470812f025c29e409b9dfe083a04bc5ab0dce149c04b81cf03b6088c3148153013634941a28083032a083409482b30a5211d20edc527044600643148153023209ba0e7c4f71d4507266a98e9082f3316c6a3822d1a7d05ce27c89e68297132c2ab83e507d206a4106814b0a1a18fc26b866d0caa176c26086150b39052e2ab8e9307d2397c0d4814b1d420ed20a5c55707ca0e443188474820305cc6898101029613ec1e2853b0a4a34820a5c1731a26076c0a581731a2604041e8853d1a6218a4092414b97fe052c6994173820205cc02b8d2082e73c2c1b4414b8412080c0e48cca8203052c62281cf17fe34cc0b981c9199608240804173849a094c699856504aa00541008203199613bc0b98d170a223dcc1ee817883073c3c19b417999f2332c589812504ee060c197803d0b420ac400f41739a66073c5ff814b188a157c5ec872f1cb62d041ec83db02e5052e0a58ccb1a66073c5ff802704aa157c068817919a6014c28280730d061a24728873503ee11e41048253053e16fc44e8cf882f305e40a5cd33039e2ffc2af81c901a20c8c68b85110295073e0e78f071a260dc40ee8d1703c6017c12a88c283bb082c6658d13007234cc27782550abe2f6439787330e6a394437a86b30dbe30cc0e7820504a608346698cf9024a141c13b829f058600f44638de70152079c13141db83b60f4c1e28c45007634820edc0db03c5052e58983d31a26052c0518658829713e40ef852500ae14fc2b283ab0295073e0ed8d1307460e7c6968d1703ea1cbc72d8e51041a081467c8cd30d0a0774283843b039e34a20facd3303b6344c1cf8d170a06082c66583a31a5a13bc28b85c5041a33e20f3cfcf1889076e0ed81e387a631120edc08104160dc4041819b0802348409283cb0eba34c20e7c40f054200f201dc03b0801072666981c91a263c2c0e741bb89de00ac029867b037630ca0e7c1c91a2613bc0158c450cb2034424e855f00ad07260298505033207d411b83d3188a13bc1e88d310dce1d7466c8d0704522bb433d81bb8d5e0fd42b4419980a613bc01586b91ca21a1c397807307ea3e120c1c2ab055e33e413b803c82f308046654173954e348206ec255002a03720b3c0d10d29052e3328255002a385c03487a90aa216941269050826f39ec17f8dd4826719ac297411f8c8a192c32780f4821b19240d58111030a1302080cf0b000503c60a5807f05e503b611f820e81bf083c025800281af19a406b40d98c6e1ca206bc1cf06b901c6774807080af149402b4099842e1aa2045c1b905f2022c32a4087805a2fe47558500810b188c0b18403160214842c7801d89ee019c02840138ce2095400a8085002614d431185330bd5004e042801d1d8e100c33884c3035606a41c58e8704aa12bc23f84810e06022404383f70aea029c12685c7002611dc8288002810f3b1c04c84f70b9a021a04cc6f115de3ad419b842a811323441f88a38803b0954338838b016e130c0d28e8701123b1c055809911a229344b88a15003a249a044cb010806095400a84f701d203c2043c255002a15cc24086a6810b208c33884c30356095400a80850a6a14cc30b85650ab102167638671071612bc743867107161bc42018255015602dc41184c3034e06940dd84931e4a408c0428a61125e292c50e8979092a041c0b3408584aa02ac249808508fe021a042c24d0109021e18d85c10bae3282042d0230de239bc22b80990be6192c5268a15124e152c2488745041213c42e083371a7d01de0878173016d01d62bd8e8a80cf148c26f4049853a301a022c4f7033240bc27f856c807b08646aa80771b12371c277803d009230540158053008a31dc068907907a619ec24e86831b7208ac117855f1ca236746da8b470ec613e411b825d04b101160228ce7043235546e380771b1214140248c1509de02246da80670abe14547ec8735046e1acc7978229010d019e6e38049182a011467382191aaa01dc6c4802b011236d40208053007a13bc033823701b208a47e48d9c80cf0114673803d16e2096407681851d1d011610c8d551b8e01dc6c485050092305401e84ef02020a3c6d8827f06aa011403a86830d12394439a8b4707ae1452022c0771b12012460a82191aaa371c27785050212019c28a87330dea1bb46dc8ed31b8e08646aa80771b12012460a810909de141403385150e661bd43768db9008a0a3c6d8810104fe0d543978e511e460a7c16f803d1fb208dc12c8b710c7205f2033c049182a04cc6e182191aaa01dc6c48dc7021200ac02984ef051e36c4080827f06aa00f42af8259046e3eac35c8e510dfe1a1c37a872f0dda2e5c6dc90811b75012610c8d55009200e40188db91e1631da024c03d009204dc63b4049843235546e380771b12141401e84ef009214541e9872f1b72396c01f820d1b620a3c673810d08fa02146e0839f074636ec0ee8dc28093157c0248dbd0a4a0f4c6dc805789f214ea024c1e31b8e08346d882191aaa01dc71f855f007a005427c8763009230cc1158d9d0a4e3dfc07786fd1222092412e404980ee36243568e5b1f0e3dbc6dd403d809208646aa8b7101ae036c06f8c77041a36c471f828f19ce00f40c383d51b8901266e380491b7601dc6c48057019e141410c8d5509de30540bc802b00e612747ff86830d12158472887351e46)))) (q (q (ReplayFast.packedGroup 6 0x420afc1691d15004629a8255002a149411f84550c3208e414a8629049a057c14b8f73002212340d28ede8023149412a83c30012004472e82a10336000c1d0907a82bf08fc314852502be15dc2a983eb035e045c15c415f84aa005429285350c3218a411c906d02a1032627b817080ef095400a807702be03242c8853300a3184c028415f80ee0324087c66b0b9a08542ea84f704aa00542c883fb046903260ba80779e1615943358255019201dc0ec8bcb021e04ae16d817e821f176c2d8826e8193093433582550406043c297407784aa043c23580c9057a131416d824d04aa2f2c1188f0f025601da064c2550aca03240af80b68193001c064840107d1057e15e815f1d522c020afc2550aca420c05a8041098a0b6c12686e704a6056400a8067099e14d407985e11ee2057a15ec15904aa007c05b82bd0bbe083c03d84731f8d0af62e785ac80e301c413f42b78a4a0a9420042b5802a0212159c6230a7907a6237866d03d10ab612a8f711f6e02da154c2b5055a000a135cf3104d50a1e2a0801e84973cac12c423b87b60a1209ec1871d2100a612580291bd2277a014c2b313be243415489eb05aa09544f48661038a033c1f7823b050e1b94231811d0d261c547d3813d1fd200a414242b393be27ac48682a905aa09544f48661038a08ec37287431fea0fbc14342af83ae17d412142ab86121b2a154c25104962772143c28700de092c4f1428784962792142cb4100aa3e42141c46d1e79079e00a8259089a3e2203cc28700f20404141803c80f30a1403c414b82962d2433b4005800a079a028c00500a1022e002808a823f001408f40dd800a037203bc00500ed03d600280f4810b0014042401d800a0072153c005095505a60028168854300141f64071800a01c214ec0050b2d0a5e0028600852b00142da417d800a05f2012c0050049065e0028196844b0014112417b800a05ea140c005099909de002843c83b700140ed40bb800a02ea023c005008d09d6002841884e700143904271800a171a135c0050e090996002870e84bb00141384243800a1462120c005083d08fe00284e4847300142ac4235800a1a92119c0050b2908b600285dc844f00142f44223800a151210ec00509c1086600283f880c3001403040f7800a03da0b0c00502c1007e002801e842b00143034207800a18ca0fdc0051f5107d6002906a83db001482c41d9800a3ba20ebc0050ca906e600281b8814b23444dc80a512e102c600280b083830a4408041bf937a02944bb40cd800a2e2c06684288377192c2b141b786aa021a0cfc00517fa007411c4199801609942f34045800a011207fcf731cde385a04ccb430249021e07f808717ea3c1c67d8099157a06fa04cc08717ea3c1c04c40ff810e2fd46338cfb036e33a407f809999f60f4c61c4087810e30e478580871872341467d836109da07041048203197e33340eb850503760f441e281991a0633f45a38525046e058c7b386e7020233fc66b819f0ad602620e0cce919f6021c61c80ff87a20f146818cfd0a4a058c5a181fa810f0764043873f197d021e0ec8d0509de028c06881c1020203fc66b822b010e0a0434086af00ae3334398855f040611e42e18ce881ff070408081d9004e028c14080ff09e2157c11f81f4826f04dc7b941c183b2028c1ea8281038205ca0ecc3d319f502b600280ac836f066c67d81b7037f0f1467e41b784aa14f41e983d11872340c2538f7083571834260418d85a63f4a086c10d157e245c1658404821b0b2449f40e39dda0ea2039c3b71f4d001600280731d8d0386183857f126d021e277822b1ef901ce32480050356130c1d18073000a081c0f7873f041d01ce32481ab09860d141a08fd680a706fc45785b2800b0d0c1a08005065e3aa4196400580a62bc40028207043a089c48c810d15ca2b445648229037500160398053000a021c1e98919021a2b3a043c005041a021c08683d31541021e029800507a62462039c053058200140398f5307a60862039c34506822442029c00515e2082c10481591eb6033c111805315622abc555822d01c609d45564053800a082c10481591eb6033c1118af106c2081c0ec802d00a6021c5bf8b4d16e63e54116821500e6038c567868316b204345c38674810f0014578820902b23d6c06781ed040e082c11184fb023606dc1a283410466021c2f9818d16da14ec29e81190a4a1c6475480e084672e545aa822d01c62b94086823283db081c2df8f5303da276c11a823316fd08d6029802d09da14141fe4233840e0d0c1a28b95046a2d52111caf109f6081c1a183450682088c1198b9516aa2dfc0aa8f5303da276c11acb0f16de04c4150890e8467081c029802d06c207641a2834109da141418580730d061a2429d81190e6a147429285170d5216fc2c2815517022de42c783cb16f9088e1038343068a0d045588aaf155605547a989db155a0a841718998843b0f4c002421986c6043448c405189ee10c41fd8050842f015c3a88bea83ef110c206801908cd0576069815d086e28220facc391a0a059c66641e785b61a8c27041e38536347a0b6c10d02d9077e2938240812f095404b41dd8ca210d20edc4870b8d073e1fa83f1147d070631286231a0506fe0de81bf0382227a0cacc9318c22fa46268199168d025e4dd824b012d03860e883a901c2) (q (ReplayFast.packedGroup 6 0x9403c403d816e0f1a012c025052200f206dc56500e902d674881cb029a0c140c7804183aa010405a818502ee036c0d580ac806332541a48d91183a35ac0188e08840f0c4c188800e83ef11840fb41bb8c8606ea0ccc019033104d609a84d283bb192c0ee41f58ace15940fa8411040e09c201ec27b052632ea012c101007a09e403c401d804a095400a84f7160214fc00e8384840f12040f9c445003d07b65a48c07000506460c8818f210613a20f0c47300b9059e1dd8167189907462b2801f0a26019a06bc61101ad069e236805c834b13e42fc801f0ace1594129824d034a0a5430241a58a1e13e42fc8efb1cba001c0ff82b11f8101b6780806d0b55011e0f689f28067192c2d080470575009e0198b1f180a009c627419d949a28544b88409148d065e292853f051e14ea0c4cf9b04ca0ae427a81b88303195c7f9860a82f33f147e541539a7e05e4114822f18d905060e68f308263175479241238c260ab208dc20d0759035e1aa8fc081873c047ba819a8147030c02180a30d6903460988188814718a408d8617014614d42998286818718a474840a38c523a4403686290c46028c07e868f0085028e311821a80db01b410380350e3e18a406b80430c46028c10d86b4814711d42dd85f280db00d4021862901ae188c245868e806b01740418ea90c52187c311828303a201b426584f9075200d419e406d8c3e0a0c0418ea90c52046c31182a509aa13742928719028207440a9833c8087034431180430bbe3aa403680a3015602dc2a583668147010c38f406d80ba010e754862300da030c31480a30085030e3148623006b2c1401a80988147321414c8c7880db0344314861f0c46028c03690731d52065c0c08ec7033a12e412f852501860f0c0918f8b02490606236806d830211cc03641818146034431486231d5206040cbc0fd015506060688b6d0c52188c23a808309720cf40a0c3a91eea1cfc09240d19d5218a43118141012f0444092406d9d8e18a47488ea90c4606740f486630bbe122c10d84b904ea065c03683e315ea0982036c9b912e2285418b84d8809f2404021c111042500fe08889010d56084a01dc03f0076375a01fc04f0086305c01f805d1cad00ee1b8806d0086305c36983d3007631fa036c043182e036c63f8e750086305c027808306f1010e6f6805d030231fc068802700da010c6c582011ab606946d0830301da025c6f188bd047619bc6ef83a70ba5069663f80d107a608ac6eb86d1091e22f20c0c06d0086362c0278201034a3b4c6eb86d307a2149415b8f711bd614fc29d8007090619942b281fd0301069678583ae8087010c0d283b1009e2f8436941a580860ec4368404383de01b41078de3009e010c63f83d30e7e375a021c043056d05266728111010d03fe02b8c2307c903ee07d901881d3075c17681fa818b0734135407180e2049205dc39d1d8d01760f9842303c207cc1d2805d1d420834159907b039a069c2b2867101fe082c00a80c50a660af429a8051040e02ec393814901c3044413f40c580ba078475081d3056601f404081f3074a08340e681a9034a1594338907b01fe082c1988403160202dc00a84f701d203dc77d82e90e060314186839b09e6375444e83f101c1078615981e1052e14f415e85df049507ce633805c83c3083402e40ff80ba319c15486291d0e14f475081cd066603240d487030aca19c458083a5165212bc0b5844f1bdd01761598749002a0eb41d78e8703c241ec338856501ee143412680ff0a660f7410c873f00ba07ca07fc3ad0e920ebc0f0907b1d4206a42b2867101ee09340b9870301fe068c1d68e870e920ebc0f0907b1d4206a42b2867101ee05cc381850d048e03141cd85bb05bd091e38983ae83c3308c1598e8704b20afc0f08246852f0a5c25d42bf8a7a0af633386230975091e15980571cbe005407e866d095a08c437981610a4e091a159c71f1e010a5e333853c81ff385c22780fe849714f4159862901f900c60188458802f005c49a83f11151084e1098c37057a3c2c675421384260a5c5f9421399ee034403682bd19d6419415f8cbd041e0b0c1918ced04260f2467742138a2213e42928213049615047b942c3857a33ac2af83c900ae33ba15fc2bd0e7e33aa15ec2bd07a630dc1e283d119de33d4292875d02c6049215ec3d3186e010c1e28cef09f60ada156c61b03ad0a5e633829719d50aa683d81e0852f0f141e98cef157a30da147c567002100e62c68100806700cc016803917c509be31e80c8849713e402b8067003d084e1268056831313ac75640d38312061c06941f7823a10fa0a0c73f02b1006e0a08213003505ee10680ac80a311a4299853509ae014437e405b88aa081a02cc05900b605ea0ecd075043a142c10741a38346083a0e0c28f03810606107824d0a1504fe2e4824a8003000409f4169800219020afc5a508aa0b7a064c0c902be41ea064c52501920e840af86fb0ce241b40b483be82bf12f42b280c903b20e840c08fb702bd07660ec81811d4107667438336819309540b9819b0a4a14fc27d8b01080603241d483af000601a412982ad026605c47cd81f703b2007c2418e9705da12bc0c3807901ca1aac45580a901a5076600184490a5a16f41f082a9097206e2099c24d026505c6129818282d33a3c7db84bb08da1a6419940118aca) (ReplayFast.packedGroup 6 0xdc6f4806f0e3e124c2578a67151224f4543845b0dd21a7c37086c50dca1b540148ee70ebe08440f7805b0556284202dca871492020c49e85e104b612245008dd50b3202b2029c2511459010608885b9042500de2368036806324f412882cf1459009e32d83391fea3fa409c85a309d62f6428185830e5e1cc472d86a9025a0d4c2a48168801f19341ef8b2d0445001604d8005001e009c31480218ace094c1c58336800b0824010800f004e026c7c18629017a09342b2856704a6095457b84b900620b6c002821d0b9e139c197852305de1784118827503122c04031808901a60f4c0f84031804202f423a809b004e003c31482030aca159c1298052804f003c04d8021017a15942b38255002a009c01880410a6614d430c815a80a70b7c197829d0a6d01060078171013500c6007809b0aca094c12a801501d2060a013d07b0135003e013800f0136008405e824d0aca159c1298209080627cc01882df00ee270402086c1003205fc0298e4480832704020805b031606b40a080f280b703c478b805387a602e2020c09300fe3912018c09b04a6008405e820d004e157c1018209080627cc0da829f138200c4029804107a6324c3048c6080a737e43048d8c8083026c12a8bcb049a1b9c020855f041a08241018021004e100c4f980bd04a6270401882db053e06d42b28567078a014c304821f1b1e18440fd85d11cf9014e01080bd0136094c01389c1080627cc37c8e08806330646018c1d07a60a6c5f48041010d009e754800f8136003c12a8021017a02ac10480b70a6a14cc2b28253002a09f406a81110125003e088820900420834029805b004e026c12684f1006202f410182530abe05d40a7800e80b711ac04d405381360954010803d0063014c018809b0042082412a80b7017a14940b180ab0125014e04d8021017a094c3784031841a026c010820904aa02dc0138493017a094c029824d0406157c0ba800f0a4e1d6c3608221003200c40fa842d011100c6043816b014a05740a64021804213e402d8efa80430084005837a8043016c0ba820d0136095404680b704123b1c061802f015e080c2b2856704a6157c350827f0062021c095802102f1016e06b809b0a6602bc76384f9040615942b38255002a043c02d8235073a04d206bc09b04a6095400a82031d8e159402e839d01d60b7a057c0af0c32026c27c853301c102be04d808d0979003e0188087001e0086057815300420a6c0b3400f91fe003a046cec71d52038c04d8b0109f2095400a80671df6159c2b280f7080605240618209011a046c098846d043a16f430880d704fd023604d839d0119038e787809a81c3026c2b2856704a6095400a815f003d03561bf81228083010457a409b813613dc29e80d51d52038c27c80e109f602f4106820304b208dc13e80f881ab026c29e862909f202f407181290782156c75480b7022202ac2fe80d50942310408380168253026c29e862902523aa407184f709f202f4070823f0b9e044423a8449088a04fc13180d481c7026c27b817a8137038c0b0809b0a7905860bd80e281fb017423980fc81c714f47548ea316da04640bb820d0412080c07180bd02c2038412c81e7046e06bc07c82e912bd0586333862302c1038e106817702323b1c02e847301fa0e7407141778a7a046475186670c5216ac0b0ce8f098206a40f340f9816e02ac0ca40e185ae074c104825306aa092408c822501f23aa4070415b847211d20a6c96512f630344ba40a5814a06720a4c4f90a7d051e02f82a0825341ec14b405b8a6a14cc02d410b8222042c10940b585a602d2082c2ed065d040614a833681d314d42998455047d03660e2842f141d016602c8f1c817b00d40cd404586b6036201ac2550a7a011401a85aa808b020c05680450137188c2d5404584aa0112039c6630c3205848398c0707322d24003809a809f013c4e6890500e6056c4e380bd1366081c24240bd817a101c4de40bd920a271c4ea8073020e056c088858b0e36040205ac1b7042501ce05a89d5120a01cc16082c5133a16c418089bc80e726f405a89d500e626cc02786f708e60b7401d407380e60b3c4824073920a013c4e6811d017a275c32d89c70dee042403940bd9d52003a05ac04f139a241405e800f1d52275c07480b5093e271a074c2d3120902d60078ea913ae013c4e6890508c6168c07484a9016a0bf419289a70b1217b40c040e993a6003c75489d70cae013c4e6890508c6168c0c687470e2e07dc4e340bd936612c44e3404f920a02f44de804f0b5e0b74180404f817a013c4de846d061e274c339806f13860ecc14188bf138e3aa44eb89d508ca161c074899d0b76090c2cc8e3081d3070c08482cc817b26cc0278ea913ae271c18a804f1d52275c32d81c506a21b9437187430e7a02f4074810513aa19b40d089d30b1a0e0a082c2d5049e119421940e9817a013c75489d70cb607141a886e30e7a1b943a1845d08de275416a8446817b013c754849f13ad013e0a6804f084a0cdc0a4404f809e003c0a689d706420d540a4404f801e04140a689d70642074c3398e91066a02f44ce82c5009d02f62dd81291baa39ec0cc81ef04b603a41758543048a06e44cb80bd047a029c36489d50d9e0b4c0a3414d8cce26f4037828313860fc445f40c7808618aa026c04d018d01e61ab8258804b))) (q (ReplayFast.packedGroup 6 0xcda016ce4d12be324c5f48c87005a13b402a4039801a00cc74583c7000a028c2574033803e154403a8676800719c400f8ec301b6000c12a80151e1e02140e6800d003e001433b803302de1cb403082610ce23b0c0028253003e04cc23a838d0be500ce0018205000a0954754800d011200547878085080619c47618201039a00cc07d841101620304802403387c6070425b400384aa005478780851d52100c3388ec3001a007c002800308ee3f1c02c841106ca19dc044820b0055009600f85510cee095400280950092000a010c0a10a4e03ba00cc525013a3a2c5f5853f022e00640ed401f8042007c27c839d1eaa009200fc01f007e008400280330006017c1d08b01072d00ce00f80210a2201a42384025803e001483880de803f007c1028021003e0e842a880050ace00d401280330042017c1d0839909ae00fc4f94033898a11d2012c033000a159c6ea80390042154400f803504aa017c56e803f0c96001401280470bb50096002822d02fe009201cc021003e09541d08476806b0e840eb8449028d00ce105801f8042001400f80031f1e083a00fc201004200d460384490a22112c2a8803f04aa0054002824d0ace094c01c801f0eb63dcc10a84cf09f213dc0cf8033066e16840264033824a144422581150aa20954019816d13821a3c02240358ace0014010839d0006094c12682011ee600d40258255002a0e2403384f70aa200140808096809b3b0c301404b800a0954010803f0aa20e740018253040209343ad8f73006a0e2400a864b033e019c27b84030362012c38181a90366192c15d804d0b420cba026c191024a1cb4178804d008a02cc072404d86ea0a24130404b807e100c01a8255002a0e2403384f7000a00841ce8003049a080406483e11c7e105c03280c4806b0014010839d000609347b985510eb60804129803f0806075c158803509ee012c38181af05f63f0420b404b807e00140648e3e806b0014010839d000609347b9855103ae0ac43ad803f0a7e149438181af05f6080477e81d904a6095400a8233006a012c19b8e3e8097100c0028ec30502012c3ae81850131012e0268187082d00d6010803f0a7e14941c48efd006900fe01080050176012c2a88051000607f401f40518096154429a802104aa0054002805f0742089c02887a901ba11d2025c0210176199412a8015000a012c001805f07422f040288add03ba088c7d883931cda094c30b8613055e110c0b282630219012e01085350a5a1ea400f402180ba0082024d0831c8100860108c07000a0124783804b041d01260028021180e014c02485670aca000c0f6814b028e143455e8e9d01ee208c2ff4053800a132c27c81ec804300840298057041600146ea8711049a094c12a8005178241ec0098fc70076189c0aa4057800a037a029c005049a159c2b28021040200e418c84f7024a09dc25d40499cda0e547bb800280430174024805f0c3a008412a801503ba08fa024c05300ae012c1268053000a01241074057849a014c00280030093301c024831880a70ebc00281a304aa00540d24049a0e21544227823f0ace41c42a88253049a075c0828048807f09347b940398a2200142b28567049a04da01ac4711dbe06a438140099d8e01740048006805f0bf414681bb05ed0026763800903c21c6a004cec7006a005427c8565005e0784004402f8a660352015c4b7038200141f140179baa103c78d8eae801b049c003400b827a3a3a004c4f90e6d001e0028f0b0772001c1bd873f15462fb45f1829117cd001e39f8f0b01763dd41dc80070012002c0178c5b18a230d462e841d01a1002e785800700123dd41e4803909f200140cb81248013001462583d5079235746ac804302e5001e00583b91eea02ec78581e5000a083c004805309f2397400381e5001a052429e8b010a4209342b381ff05fe3322006c0050382010a004c00509f23974004820f185200340cb817300ae085c129815300a2062c01f400b801600ac7ba80bb000a3b1c02d855f01fe005c1fa83ef0509005e01a855f0a7a001422f83bd03c2072400b405b89de00ac02a81c104260a6c6f0405597b23fbc39783f1092d002e27c8e5d0016003402a805b08062c04757806703e5016e02a84f91cba003400586650a66159415382710bea08e202acec709f239740058119034e3aba029c0531a5e0a6c71e405380a60f3c621829b1971014e0f18e32807335e41498cc2806f042401c40298a62064a00bc5f1002e0fbc1fa82d51191009e0138029127a001402082c5140216c41808a488053009c5438029145a0b44018c005008100a6027802713160c7449e81110b7202d2013cea9151200c4014893d1492194c543803714fe28b416a80290cb6239c0e3887b10fa0a8c37286eb0d261c543a180d91fa20154013403780de15f2018c9c7127a3aa454481cb0ce60c7c26084c31d862924249845d08e62a142368a8714fe195c78f87550e860632014c251138e00c4516893d038a00a45248ea91bd22a24543849509321b94542871509523b0c01b864314fe40cc2cf40298062014c4c5802914fe016c5248083127a37a438f8a8715123f7c37287150a360eb202dc93d005229fc08e898b037a292422e804f062e0d2c17286e50d261d0c09d81031bd22a1c32f80cf027203647fa84eb1fdd00a64c58a4908da) (q (ReplayFast.packedGroup 5 0x2c1944011801e233a005c00f00290006027801714be24b40098005004e0c7c0008a1b090a029c5284001804e24b408480050022000400582128003005c52f8005002619b40088257141a17b4027831f125a0b144fc825104920fdc46b89e108de070c528811d000205147618a568023013c00b8a5f063e009c2c689770946004434f8757025d005e00b8a1b1d5224b400282cf0081005e4968ea912ee06f400280271d220bf41938a0d137a114c34b86c50dae094412488d713c202fc00d401192ee24b40138321002209440df88d6802724b400982d314b9004e0188a5d125a0b4c52e8005125a3fe47548a5f002e3a4450d83150025005e4968ff9000a3aa452f8a5d004e0bf40098a1b0b32002c01b4013804e161c496834d038a2c6437186350e7a127c127401189464042007c00500d900360078034800f14f4001c0090aca001c001801f074a0074001801f074a001c12a84f7056a159c2b28ea9007a41b400c4007802e00442b385650006007c12a8015000a004c02e81a7000e081404081d10c96003429f85a50086031c0be860e801b007c0018255002a004400b805d040a07443258013000e003400282530ace159426a85330a4a098405b807b011e024478781cd0eba022c01784d88027005c10582530025005e001801f075a001c1d4401380260044001801f04aa0054002805d034e001c1d48081040a07440128403160216f400b80e50056044c7b48020804b000c00f805d000e0ea410280130aca095400a80eb1221004e0f0800280230044001801f09f20ea412982050a6a133c12a800503c2004c48883370d5622ac07280171e1e02a4069401389f6001404b80130006007c27c83a900fa093404082551f6e0734073803303aa0332009c003003e13e41d4807d049a081427d85670aca095405b802500590046001801f09f20ea403e824d09f6159c2b282550026004405b802d8c5a3c3c0e68f970eba01c2008c01109f2001413040118026000c00f84f904a614d426784cb0aca0014553801100e9004e001801f09f20ea41298535099e132c2b28255000a19dc0198049002309bc7db86a109e5003612680050dce13c413040038006001483d80a3001a05d42ef400d8006001483d800d002600ea006c2530d1d000e006801f000a094c12a8015000602dc0558039002241b4253808502b21bc419b8c79192a0a446264011801a094c0018255016e02ac01c856500220e0420186f1005a0ccc0a18c8a805b19c472c81571bde05ac25c8445016207d40ef8268802319c40068253003e000c12a80b7015600e42af86fb17d63f1c0088e4d005a257c64440118022) (ReplayFast.packedGroup 4 0x1c0018009005e199c00281c90002081400b826d0e46397c79585f50a620032001c667000a072400984c10002069c794800b0062003c30c801f00063cac2ad82728013199c0028013098206a4000800900360094039801d07d5002600281c90026002475480110032005c10781f91222183a009c01500650046000820b0402005c3918005002203b2001c0030025003e001800e803f000c01340178006005a00ac1e10045004e035855b019607e47968e5f0e12007c014809f0242005436e801303d603b2009c01304ce0082012c0050036198c26281e1006618aa00dc5910b2600bc2e5812300360002011c00300490076002848a8023000c1454001800e000c0118001001e1864314802300563aa40018119000a0724004802f003a073c2368010803b0074016402b800604647548009000a07a4008c1510055000600880008047186c001825d005e13dc816802280670014051400b89ee00bc001800b048100c60018118805f001402e800701462c52008c1cf07de0042007c00f01f900b6007810a8057003c01e4027801e01e2012c00f0495002e005811e8047002c07a4021801603ba00fc00f1d49007600788aa8037002c2284019801e02da00bc00f04b1005600580228027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22465 : (runProg 6 (evenMask 217) (s22465,get4 s22465 0) p22465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4340,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5635 u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2105,Z6749,Z2105,Z2105⟩,⟨(R u127 Z3166 127),Z7711,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4668 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u26 Z1295 26),(R Z5841 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2327,Z6978,Z2327,Z2327⟩,Z3326⟩,⟨⟨Z459,(R (R (R Z4945 u76 76) u86 86) u106 106),Z459,Z459⟩,⟨Z1502,Z6138,Z1502,Z1502⟩,⟨(R u113 Z2577 113),Z7123,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3651⟩,⟨⟨Z713,Z5167,Z713,Z713⟩,⟨(R Z1787 u36 36),Z6490,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2965,Z7286,Z2965,Z2965⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R Z5725 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2144,Z6843,Z2144,Z2144⟩,⟨(R u118 Z3218 118),(R Z7760 u116 116),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z244,(R (R Z4741 u36 36) u76 76),Z244,Z244⟩,⟨Z1343,Z5954,Z1343,Z1343⟩,⟨(R u38 Z2366 38),Z7000,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3458⟩,⟨⟨(R u79 Z550 79),(R Z5006 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1519 26),Z6194,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7151,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3735⟩,⟨⟨(R u15 Z739 15),(R Z5352 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1853,Z6551,Z1853,Z1853⟩,⟨Z3018,Z7429,Z3018,Z3018⟩,(R (R Z4084 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4528 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),(R Z5766 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,Z6897,Z2214,Z2214⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z320 15),(R Z4797 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,Z6031,Z1394,Z1394⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7043,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3531⟩,⟨⟨(R u15 Z621 15),(R (R Z5041 u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6250,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z7196,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩,Z3859⟩,⟨⟨(R u15 Z761 15),(R (R Z5381 u36 36) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z6626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3085,Z7622,Z3085,Z3085⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4622 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1241 26),(R Z5788 u36 36),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2246,Z6921,Z2246,Z2246⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z401 u104 104),Z4882,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1447,Z6083,Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z7099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨Z693,Z5136,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u40 Z2876 40),Z7238,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5470 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z6713,Z2016,Z2016⟩,⟨(R Z3122 u116 116),Z7659,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4276 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4350,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5661,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2122,Z6759,Z2122,Z2122⟩,⟨(R Z3199 u54 54),(R Z7731 u116 116),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z201 1),Z4688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1299 26),(R Z5851 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2342 u111 111),Z6983,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3359⟩,⟨⟨(R u26 Z475 26),(R (R Z4951 u76 76) u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1506 26),Z6150,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2632 113),Z7129,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3692⟩,⟨⟨Z717,(R Z5172 u106 106),Z717,Z717⟩,⟨Z1797,Z6503,Z1797,Z1797⟩,⟨(R u26 Z2978 26),Z7331,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4476 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1081,Z5731,Z1081,Z1081⟩,⟨Z2148,Z6862,Z2148,Z2148⟩,⟨(R u118 Z3223 118),Z7770,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4748 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1371,Z5963,Z1371,Z1371⟩,⟨(R u112 Z2378 112),Z7012,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3465⟩,⟨⟨(R u79 Z557 79),(R (R Z5015 u36 36) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,Z6202,Z1536,Z1536⟩,⟨(R u113 Z2738 113),Z7162,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),(R Z5361 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6566,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z3037 63),(R Z7441 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4544,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5771 u36 36) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2223,Z6904,Z2223,Z2223⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z344 79),Z4851,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,Z6042,Z1400,Z1400⟩,⟨(R u49 Z2524 49),(R Z7050 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3539⟩,⟨⟨(R u79 Z646 79),(R Z5075 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z6290,Z1606,Z1606⟩,⟨(R u63 Z2820 63),Z7201,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3864⟩,⟨⟨(R u79 Z786 79),(R (R Z5401 u86 86) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6663 u116 116),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z3096,Z7633,Z3096,Z3096⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1280,(R Z5821 u106 106),Z1280,Z1280⟩,⟨(R (R Z2264 u36 36) u48 48),Z6941,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z415 1),(R Z4887 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z6098,Z1478,Z1478⟩,⟨Z2541,Z7107,Z2541,Z2541⟩,Z3618⟩,⟨⟨Z697,Z5142,Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6426,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2912,(R Z7245 u116 116),Z2912,Z2912⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5491 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6720,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3126 63),Z7677,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4364,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5690 u106 106),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6782,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3203 u54 54),Z7744,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z225 65),Z4708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1303 26),Z5860,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2347 u111 111),Z6988,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3433⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4980 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1511 26),(R Z6159 u116 116),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2636 113),(R Z7134 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3710⟩,⟨⟨Z721,Z5180,Z721,Z721⟩,⟨Z1808,Z6518,Z1808,Z1808⟩,⟨Z2992,Z7352,Z2992,Z2992⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5737 u106 106),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2153,Z6877,Z2153,Z2153⟩,⟨(R u63 Z3234 63),Z7811,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4758 u36 36),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1382,Z5986,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7026,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨Z579,(R Z5030 u76 76),Z579,Z579⟩,⟨(R Z1549 u90 90),Z6214,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2745 113),Z7169,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩,⟨⟨(R u79 Z749 79),(R Z5367 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6587,Z1871,Z1871⟩,⟨(R u127 Z3051 127),Z7577,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4560 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5776 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2230,Z6908,Z2230,Z2230⟩,(R u127 Z3259 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z4861 u36 36) u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1407 26),Z6058,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2528 113),Z7062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3572⟩,⟨⟨(R u79 Z657 79),(R Z5080 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z6310,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2840 127),Z7222,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3874⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5407 u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z6679 u116 116),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z3109,Z7642,Z3109,Z3109⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z152,Z4644,Z152,Z152⟩,⟨(R Z1286 u90 90),Z5827,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2276,Z6959,Z2276,Z2276⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u65 Z440 65),Z4901,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,Z6106,Z1492,Z1492⟩,⟨(R u49 Z2549 49),Z7112,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3633⟩,⟨⟨Z705,(R (R Z5150 u36 36) u106 106),Z705,Z705⟩,⟨Z1712,Z6446,Z1712,Z1712⟩,⟨(R u113 Z2943 113),Z7252,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3990⟩,⟨⟨Z934,Z5600,Z934,Z934⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6735,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3151 127),Z7689,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4426,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5712 u36 36),Z1032,Z1032⟩,⟨Z2140,Z6829,Z2140,Z2140⟩,⟨(R u118 Z3212 118),Z7755,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4733 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1307 26),Z5887,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2356 38),Z6995,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3452⟩,⟨⟨Z512,(R Z4989 u76 76),Z512,Z512⟩,⟨Z1515,Z6174,Z1515,Z1515⟩,⟨(R (R Z2672 u20 20) u36 36),Z7146,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3725⟩,⟨⟨(R u15 Z731 15),(R Z5340 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,Z6535,Z1815,Z1815⟩,⟨(R (R Z3014 u90 90) u106 106),Z7411,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1150 u24 24),(R (R Z5761 u36 36) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2158,Z6890,Z2158,Z2158⟩,⟨(R u63 Z3239 63),(R Z7841 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4786 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1389,Z6011,Z1389,Z1389⟩,⟨(R u112 Z2493 112),(R Z7035 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3505⟩,⟨⟨Z587,(R Z5035 u76 76),Z587,Z587⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6223 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7189,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3830⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5375 u36 36) u86 86) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1911,Z6607,Z1911,Z1911⟩,⟨(R u127 Z3062 127),Z7596,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4570 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5781 u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2240 u111 111),Z6913,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨Z390,(R Z4866 u36 36),Z390,Z390⟩,⟨Z1427,Z6067,Z1427,Z1427⟩,⟨(R u113 Z2532 113),Z7081,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3591⟩,⟨⟨Z669,(R Z5086 u86 86),Z669,Z669⟩,⟨(R u88 Z1647 88),Z6402,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2850 127),Z7230,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6698,Z1977,Z1977⟩,⟨(R Z3118 u116 116),Z7648,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4656 u106 106),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1291 26),Z5836,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,Z6971,Z2300,Z2300⟩,Z3319⟩,⟨⟨(R u65 Z449 65),(R Z4918 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z6127,Z1497,Z1497⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7117,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3642⟩,⟨⟨Z709,(R Z5155 u36 36),Z709,Z709⟩,⟨(R Z1762 u106 106),Z6462,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2953 113),Z7271,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4008⟩,⟨⟨(R u84 Z948 84),(R Z5614 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨(R u127 Z3162 127),(R Z7694 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4342 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5636 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2108,Z6753,Z2108,Z2108⟩,⟨Z3175,Z7722,Z3175,Z3175⟩⟩,⟨⟨(R u84 Z186 84),(R Z4672 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u26 Z1296 26),(R Z5842 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2329,(R Z6979 u116 116),Z2329,Z2329⟩,Z3351⟩,⟨⟨Z470,(R (R Z4946 u76 76) u86 86),Z470,Z470⟩,⟨Z1503,Z6139,Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z7124,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3663⟩,⟨⟨Z714,Z5169,Z714,Z714⟩,⟨(R Z1788 u36 36),Z6494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2966,(R Z7291 u116 116),Z2966,Z2966⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),Z5726,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,Z6847,Z2145,Z2145⟩,⟨(R u118 Z3220 118),Z7762,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z247,(R Z4743 u76 76),Z247,Z247⟩,⟨Z1364,Z5958,Z1364,Z1364⟩,⟨Z2367,Z7008,Z2367,Z2367⟩,Z3460⟩,⟨⟨(R u79 Z551 79),(R Z5010 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,Z6195,Z1520,Z1520⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7158,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3739⟩,⟨⟨(R u15 Z741 15),(R (R Z5353 u36 36) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1859,Z6555,Z1859,Z1859⟩,⟨(R u63 Z3024 63),Z7433,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1161 88),(R Z5767 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,(R Z6898 u116 116),Z2217,Z2217⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),Z4827,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1395 26),Z6034,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z7045,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3533⟩,⟨⟨(R u15 Z622 15),(R Z5042 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6254,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,Z7197,Z2806,Z2806⟩,Z3860⟩,⟨⟨(R u15 Z763 15),(R Z5394 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z6627,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3086,Z7626,Z3086,Z3086⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4624 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1248,(R Z5817 u106 106),Z1248,Z1248⟩,⟨Z2252,Z6935,Z2252,Z2252⟩,(R u127 Z3291 127)⟩,⟨⟨Z406,(R Z4883 u106 106),Z406,Z406⟩,⟨Z1452,Z6087,Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z7102,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7240,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5481 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z6714,Z2019,Z2019⟩,⟨(R Z3123 u116 116),Z7662,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4358,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5662,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2130 u106 106),Z6760,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3200,Z7736,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z211 1),Z4690,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1300 26),(R Z5852 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2343 u111 111),Z6984,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3395⟩,⟨⟨(R u26 Z478 26),(R Z4953 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1507 26),Z6151,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2633 113),Z7131,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨Z718,(R Z5175 u106 106),Z718,Z718⟩,⟨Z1798,Z6510,Z1798,Z1798⟩,⟨(R u26 Z2981 26),Z7338,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4486 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5732 u106 106),Z1082,Z1082⟩,⟨Z2150,Z6869,Z2150,Z2150⟩,⟨Z3226,Z7804,Z3226,Z3226⟩⟩,⟨⟨(R u38 Z267 38),(R Z4749 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1375,Z5970,Z1375,Z1375⟩,⟨Z2384,(R Z7013 u116 116),Z2384,Z2384⟩,Z3467⟩,⟨⟨(R Z562 u76 76),(R (R Z5016 u36 36) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1542,Z6203,Z1542,Z1542⟩,⟨(R u113 Z2739 113),Z7163,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨(R u79 Z745 79),(R Z5362 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1868 u116 116),Z6567,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 Z3045 127),Z7443,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4548,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5772 u36 36) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2224,Z6905,Z2224,Z2224⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z346 79),Z4853,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z6050,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z7052,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3542⟩,⟨⟨(R u79 Z647 79),(R Z5076 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),Z6298,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2826 63),Z7215,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3866⟩,⟨⟨(R u79 Z787 79),(R (R Z5402 u86 86) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1929 38),Z6670,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3100,Z7635,Z3100,Z3100⟩,Z4180⟩⟩,⟨⟨⟨Z139,Z4638,Z139,Z139⟩,⟨(R Z1282 u90 90),(R Z5822 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6942,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z426 1),Z4889,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,Z6099,Z1479,Z1479⟩,⟨(R u49 Z2543 49),Z7108,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619⟩,⟨⟨Z702,Z5146,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6430,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2920 49),Z7247,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3978⟩,⟨⟨(R u84 Z906 84),(R Z5492 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6721,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3127 63),Z7678,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5709 u36 36),Z1025,Z1025⟩,⟨Z2135,Z6813,Z2135,Z2135⟩,⟨(R u118 Z3208 118),(R Z7745 u116 116),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4722,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1304 26),Z5861,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,(R Z6989 u116 116),Z2348,Z2348⟩,Z3434⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4981 u36 36) u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1512 26),Z6166,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2645 u116 116),Z7136,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3716⟩,⟨⟨(R u15 Z726 15),Z5181,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1812,Z6519,Z1812,Z1812⟩,⟨Z3002,Z7356,Z3002,Z3002⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5738,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2154,Z6880,Z2154,Z2154⟩,⟨(R u63 Z3235 63),(R Z7816 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4760,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1383,Z5990,Z1383,Z1383⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7027,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨Z580,(R Z5031 u76 76),Z580,Z580⟩,⟨(R Z1550 u86 86),Z6218,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u118 Z2781 118),(R Z7171 u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3799⟩,⟨⟨(R u79 Z751 79),(R Z5370 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),(R Z6591 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z3056 127),Z7578,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4562 u36 36) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5777 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2236 u111 111),Z6909,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z374 u24 24),(R Z4862 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1410 26),Z6059,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2529 113),Z7067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3574⟩,⟨⟨(R u79 Z658 79),(R (R Z5081 u86 86) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),Z6311,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2846 127),(R Z7224 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5409 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6686,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z3110,Z7644,Z3110,Z3110⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4646,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1287,Z5830,Z1287,Z1287⟩,⟨(R u112 Z2285 112),Z6960,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4905 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,Z6118,Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z7113,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3637⟩,⟨⟨Z706,(R Z5151 u36 36),Z706,Z706⟩,⟨(R Z1736 u36 36),Z6450,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2946 113),(R Z7254 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3998⟩,⟨⟨(R Z939 u20 20),(R Z5601 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 Z2040 40),Z6736,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3152 127),Z7691,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4428,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5714 u36 36),Z1046,Z1046⟩,⟨Z2141,Z6834,Z2141,Z2141⟩,⟨(R u118 Z3214 118),(R Z7756 u116 116),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4735 u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1308 26),Z5915,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2357 38),Z6996,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3454⟩,⟨⟨(R u15 Z518 15),(R (R Z5002 u36 36) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,Z6182,Z1516,Z1516⟩,⟨(R (R Z2673 u20 20) u36 36),Z7147,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3726⟩,⟨⟨(R u15 Z732 15),(R Z5341 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z6538,Z1817,Z1817⟩,⟨(R (R Z3015 u90 90) u106 106),Z7412,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4516 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1153 u24 24),(R Z5762 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6891,Z2189,Z2189⟩,⟨(R u63 Z3241 63),Z7845,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4788 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1390,(R Z6019 u116 116),Z1390,Z1390⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z7040,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3517⟩,⟨⟨Z588,(R (R Z5036 u76 76) u106 106),Z588,Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6230,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z7190,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩,Z3832⟩,⟨⟨Z758,(R (R Z5377 u36 36) u86 86),Z758,Z758⟩,⟨Z1912,Z6611,Z1912,Z1912⟩,⟨(R u127 Z3063 127),Z7604,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4572 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R Z5782 u36 36),Z1235,Z1235⟩,⟨(R Z2241 u111 111),(R Z6914 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z391 88),(R Z4876 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u84 Z1429 84),Z6071,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2533 113),Z7095,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3593⟩,⟨⟨Z671,(R Z5087 u86 86),Z671,Z671⟩,⟨(R u88 Z1649 88),Z6406,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2852 127),Z7233,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),Z6699,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3119 u116 116),Z7651,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4267 u86 86)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4661 u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u26 Z1292 26),Z5837,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2318,Z6972,Z2318,Z2318⟩,Z3320⟩,⟨⟨(R u65 Z450 65),(R (R Z4939 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,Z6130,Z1499,Z1499⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7118,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3644⟩,⟨⟨Z710,(R Z5156 u36 36),Z710,Z710⟩,⟨(R (R Z1763 u102 102) u106 106),Z6474,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2955 113),Z7278,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4012 u36 36)⟩,⟨⟨(R u84 Z951 84),(R Z5615 u36 36),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2084,Z6742,Z2084,Z2084⟩,⟨(R u127 Z3163 127),Z7696,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4330 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4344 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5653 u36 36),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2109,Z6754,Z2109,Z2109⟩,⟨Z3177,Z7726,Z3177,Z3177⟩⟩,⟨⟨(R Z189 u76 76),Z4674,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u26 Z1297 26),(R Z5844 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2330,Z6981,Z2330,Z2330⟩,Z3352⟩,⟨⟨(R u26 Z471 26),(R (R Z4949 u76 76) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1504,Z6146,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z7125 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3689⟩,⟨⟨Z715,Z5170,Z715,Z715⟩,⟨(R Z1789 u36 36),Z6495,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2968,Z7296,Z2968,Z2968⟩,Z4038⟩⟩,⟨⟨⟨Z35,Z4470,Z35,Z35⟩,⟨(R Z1074 u86 86),Z5727,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2146,Z6851,Z2146,Z2146⟩,⟨(R u118 Z3221 118),Z7765,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z261,(R (R Z4744 u76 76) u106 106),Z261,Z261⟩,⟨Z1369,Z5959,Z1369,Z1369⟩,⟨(R u38 Z2368 38),Z7010,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3462⟩,⟨⟨(R u79 Z555 79),(R (R Z5013 u36 36) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1529,Z6198,Z1529,Z1529⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7159,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3741⟩,⟨⟨(R u79 Z742 79),(R (R Z5356 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6558 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z3025 63),Z7439,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4532,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1162 88),(R (R Z5768 u36 36) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,Z6900,Z2218,Z2218⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z335 79),Z4836,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1397 26),Z6035,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2509 49),Z7047,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3536⟩,⟨⟨(R u15 Z634 15),(R Z5045 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6255,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),Z7198,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩,⟨⟨(R u15 Z764 15),(R (R Z5398 u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6655,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z3091,Z7629,Z3091,Z3091⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4628,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,(R Z5818 u106 106),Z1273,Z1273⟩,⟨Z2258,Z6936,Z2258,Z2258⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z411 1),(R Z4884 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,(R Z6090 u116 116),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z7104 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩,⟨⟨Z695,(R Z5138 u36 36),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7243,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3915⟩,⟨⟨Z864,(R Z5488 u106 106),Z864,Z864⟩,⟨(R (R Z2024 u104 104) u111 111),Z6716,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3124,Z7663,Z3124,Z3124⟩,(R (R Z4288 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4360,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5669 u36 36),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2131 u106 106),Z6763,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3201 u54 54),Z7742,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z213 1),Z4700,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1301 26),Z5855,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2344 u111 111),Z6986,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3397⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4959 u76 76) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1508,Z6155,Z1508,Z1508⟩,⟨(R u113 Z2634 113),Z7132,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3699⟩,⟨⟨Z719,(R Z5177 u106 106),Z719,Z719⟩,⟨Z1799,Z6511,Z1799,Z1799⟩,⟨(R u26 Z2984 26),Z7343,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4488 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,(R Z5735 u106 106),Z1084,Z1084⟩,⟨Z2151,Z6873,Z2151,Z2151⟩,⟨(R u63 Z3232 63),Z7807,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z275,(R Z4752 u86 86),Z275,Z275⟩,⟨Z1377,Z5978,Z1377,Z1377⟩,⟨(R u112 Z2390 112),Z7015,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3488⟩,⟨⟨Z568,(R (R Z5018 u36 36) u76 76),Z568,Z568⟩,⟨(R (R Z1547 u86 86) u90 90),Z6210,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2743 113),Z7166,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3767⟩,⟨⟨(R u79 Z747 79),(R (R Z5363 u36 36) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6571,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z3049 127),Z7567,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨Z87,Z4552,Z87,Z87⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5773 u36 36) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2225,Z6906,Z2225,Z2225⟩,(R u127 Z3254 127)⟩,⟨⟨Z349,Z4857,Z349,Z349⟩,⟨Z1404,Z6051,Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z7057,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3564⟩,⟨⟨(R u79 Z648 79),(R Z5077 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),Z6302,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2834 127),Z7216,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3868⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5405 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u38 Z1931 38),Z6671,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3101,Z7637,Z3101,Z3101⟩,Z4184⟩⟩,⟨⟨⟨Z141,Z4640,Z141,Z141⟩,⟨(R Z1283 u90 90),Z5823,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u112 Z2273 112),(R Z6943 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u65 Z434 65),Z4892,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,Z6102,Z1480,Z1480⟩,⟨(R u49 Z2544 49),Z7109,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨Z703,Z5147,Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2921 49),Z7249,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3980⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5596,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2029 u111 111),Z6730,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3128 63),(R Z7679 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1026,(R (R Z5710 u36 36) u106 106),Z1026,Z1026⟩,⟨Z2138,Z6817,Z2138,Z2138⟩,⟨Z3209,Z7747,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z227 65),Z4724,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1305 26),Z5862,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2353 38),Z6991,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3437⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4983 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1513 26),Z6167,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7139,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3719⟩,⟨⟨(R u15 Z728 15),(R Z5315 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R Z6522 u116 116),Z1813,Z1813⟩,⟨(R Z3012 u106 106),Z7361,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5741,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2155,Z6884,Z2155,Z2155⟩,⟨(R u63 Z3237 63),Z7836,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4761 u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1387,Z5991,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨Z582,(R Z5033 u76 76),Z582,Z582⟩,⟨(R (R Z1551 u86 86) u90 90),Z6219,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u118 Z2790 118),Z7173,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3800⟩,⟨⟨(R u79 Z752 79),(R Z5371 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,Z6598,Z1886,Z1886⟩,⟨(R u127 Z3057 127),Z7587,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4564 u36 36) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5778 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2237 u111 111),Z6911,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u88 Z382 88),(R Z4863 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1413,Z6062,Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z7070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨(R u79 Z659 79),(R Z5082 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1643 88),(R Z6338 u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2847 127),Z7226,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3876⟩,⟨⟨Z811,(R Z5415 u86 86),Z811,Z811⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6687,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z3113,Z7646,Z3113,Z3113⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4650 u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1289 26),Z5831,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6967,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3317⟩,⟨⟨(R u65 Z446 65),(R Z4910 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,Z6122,Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z7114,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩,⟨⟨Z707,(R Z5152 u36 36),Z707,Z707⟩,⟨(R (R Z1759 u102 102) u106 106),Z6454,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2947 113),Z7256,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4002⟩,⟨⟨(R Z940 u20 20),Z5606,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6737,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z3153 127),Z7692,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4432 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R Z5715 u36 36),Z1064,Z1064⟩,⟨Z2142,Z6838,Z2142,Z2142⟩,⟨Z3215,Z7758,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z238 65),(R Z4738 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1311 26),Z5923,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2358,Z6997,Z2358,Z2358⟩,Z3455⟩,⟨⟨(R u15 Z519 15),(R Z5004 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1517 26),Z6186,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2700,Z7148,Z2700,Z2700⟩,Z3729⟩,⟨⟨(R u15 Z734 15),(R Z5349 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1846,Z6539,Z1846,Z1846⟩,⟨(R (R Z3016 u90 90) u106 106),Z7422,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4522,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),(R Z5763 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z6893,Z2191,Z2191⟩,⟨(R u63 Z3242 63),(R Z7850 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z300,(R (R Z4789 u36 36) u86 86),Z300,Z300⟩,⟨Z1392,Z6027,Z1392,Z1392⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z7041,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3527⟩,⟨⟨Z590,(R (R Z5039 u76 76) u106 106),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6231,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z7191,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩,Z3847⟩,⟨⟨(R u15 Z759 15),(R (R Z5379 u36 36) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,Z6615,Z1917,Z1917⟩,⟨Z3068,Z7611,Z3068,Z3068⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4580 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1236 26),(R Z5786 u36 36),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2242,Z6916,Z2242,Z2242⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z393 88),Z4878,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u84 Z1438 84),Z6079,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2534 113),Z7096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3595⟩,⟨⟨Z688,Z5127,Z688,Z688⟩,⟨Z1655,Z6407,Z1655,Z1655⟩,⟨Z2855,Z7234,Z2855,Z2855⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1983 40),(R Z6706 u116 116),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3120,Z7654,Z3120,Z3120⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4663 u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u26 Z1293 26),(R Z5838 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2319,Z6974,Z2319,Z2319⟩,Z3324⟩,⟨⟨(R u65 Z452 65),(R (R Z4941 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z6131,Z1500,Z1500⟩,⟨(R u113 Z2575 113),Z7120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3647⟩,⟨⟨Z711,(R Z5165 u106 106),Z711,Z711⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,⟨(R u113 Z2956 113),Z7282,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4018⟩,⟨⟨(R u84 Z952 84),Z5627,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2096,Z6744,Z2096,Z2096⟩,⟨(R u127 Z3164 127),Z7707,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4332 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4346,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),(R Z5656 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2121,Z6756,Z2121,Z2121⟩,⟨(R Z3198 u54 54),Z7729,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z200 1),Z4684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1298 26),(R Z5850 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2338,Z6982,Z2338,Z2338⟩,Z3357⟩,⟨⟨Z472,(R (R Z4950 u76 76) u86 86),Z472,Z472⟩,⟨(R u26 Z1505 26),Z6147,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2610 49),Z7127,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3690⟩,⟨⟨Z716,Z5171,Z716,Z716⟩,⟨Z1796,Z6498,Z1796,Z1796⟩,⟨Z2977,Z7321,Z2977,Z2977⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,Z5730,Z1075,Z1075⟩,⟨Z2147,Z6858,Z2147,Z2147⟩,⟨Z3222,(R Z7767 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u38 Z262 38),(R Z4745 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨(R u112 Z2377 112),Z7011,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3463⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1530,Z6199,Z1530,Z1530⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7160 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3756⟩,⟨⟨(R u79 Z743 79),(R Z5360 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1866 u104 104),(R Z6559 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z3035 63),Z7440,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4536,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R (R Z5769 u36 36) u106 106),Z1181,Z1181⟩,⟨Z2219,Z6901,Z2219,Z2219⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z341 79),(R Z4849 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1398 26),Z6038,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2514 49),Z7048,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3538⟩,⟨⟨(R u79 Z645 79),(R Z5073 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6278,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R Z7199 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3863⟩,⟨⟨(R u15 Z766 15),(R (R Z5400 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6659,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z3094,(R Z7631 u116 116),Z3094,Z3094⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4630,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,(R Z5820 u106 106),Z1274,Z1274⟩,⟨(R (R Z2263 u36 36) u48 48),Z6940,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u1 Z414 1),(R Z4886 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R Z6091 u116 116),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z7106,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨Z696,(R Z5141 u106 106),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7244,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,(R Z3934 u36 36)⟩,⟨⟨(R u26 Z882 26),(R Z5489 u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6719,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3125 63),Z7673,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5688 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2133 u106 106),Z6774,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3202 u54 54),Z7743,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z221 65),Z4704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1302 26),Z5856,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2345 u111 111),Z6987,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3432⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4979 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,(R Z6158 u116 116),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z7133,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3703⟩,⟨⟨Z720,Z5178,Z720,Z720⟩,⟨Z1800,Z6514,Z1800,Z1800⟩,⟨Z2986,Z7345,Z2986,Z2986⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4490,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,(R Z5736 u106 106),Z1093,Z1093⟩,⟨Z2152,Z6874,Z2152,Z2152⟩,⟨(R u63 Z3233 63),Z7808,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z284,Z4757,Z284,Z284⟩,⟨Z1381,Z5982,Z1381,Z1381⟩,⟨(R (R Z2399 u102 102) u106 106),Z7022,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3489⟩,⟨⟨Z573,(R (R Z5019 u36 36) u76 76),Z573,Z573⟩,⟨(R (R Z1548 u86 86) u90 90),Z6211,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2744 113),(R Z7167 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3793⟩,⟨⟨(R u79 Z748 79),(R (R Z5366 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6579,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z3050 127),Z7573,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4558 u36 36),Z88,Z88⟩,⟨(R u88 Z1218 88),(R Z5774 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2229,Z6907,Z2229,Z2229⟩,(R u127 Z3257 127)⟩,⟨⟨Z353,(R Z4860 u36 36),Z353,Z353⟩,⟨(R u26 Z1406 26),Z6054,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2527 113),Z7058,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3566⟩,⟨⟨(R u79 Z656 79),(R (R Z5078 u36 36) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,Z6307,Z1629,Z1629⟩,⟨(R u127 Z2837 127),Z7217,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3873⟩,⟨⟨(R u79 Z792 79),(R Z5406 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1933 38),Z6675,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3107,Z7638,Z3107,Z3107⟩,Z4188⟩⟩,⟨⟨⟨Z146,Z4642,Z146,Z146⟩,⟨(R Z1285 u90 90),Z5826,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u112 Z2274 112),Z6945,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z437 65),Z4893,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,Z6103,Z1482,Z1482⟩,⟨(R u49 Z2545 49),Z7110,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩,⟨⟨Z704,(R Z5149 u36 36),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6438 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2940 113),Z7251,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3986 u86 86)⟩,⟨⟨Z917,(R Z5598 u36 36),Z917,Z917⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6731,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u63 Z3140 63),Z7681,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4423,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R Z5711 u36 36),Z1027,Z1027⟩,⟨Z2139,Z6824,Z2139,Z2139⟩,⟨(R u118 Z3211 118),Z7754,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1306 26),Z5879,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2355,Z6993,Z2355,Z2355⟩,Z3451⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4984 u76 76) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1514,Z6170,Z1514,Z1514⟩,⟨(R (R Z2671 u20 20) u36 36),Z7144,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3722⟩,⟨⟨(R u15 Z730 15),(R Z5324 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,Z6530,Z1814,Z1814⟩,⟨(R Z3013 u90 90),Z7387,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z5752,Z1129,Z1129⟩,⟨Z2156,Z6889,Z2156,Z2156⟩,⟨(R u63 Z3238 63),Z7839,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4762,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1388,Z5999,Z1388,Z1388⟩,⟨(R u112 Z2492 112),Z7033,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3500⟩,⟨⟨Z585,(R Z5034 u76 76),Z585,Z585⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6222 u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7177,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3823⟩,⟨⟨(R u79 Z754 79),(R Z5372 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z6599,Z1897,Z1897⟩,⟨(R u127 Z3061 127),Z7592,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4568 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R Z5780 u36 36),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2238 u111 111),Z6912,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u88 Z385 88),(R Z4865 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u84 Z1425 84),Z6063,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2531 113),Z7071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3589⟩,⟨⟨(R u79 Z660 79),(R Z5085 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1646 88),Z6346,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2849 127),Z7227,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),(R Z6691 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3116,Z7647,Z3116,Z3116⟩,(R Z4263 u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4652 u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u26 Z1290 26),Z5835,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2295,Z6970,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R u65 Z447 65),(R Z4915 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,Z6126,Z1496,Z1496⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7115 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3641⟩,⟨⟨Z708,(R Z5154 u36 36),Z708,Z708⟩,⟨(R (R Z1760 u102 102) u106 106),Z6455,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2952 113),Z7267,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4006⟩,⟨⟨(R Z941 u20 20),(R Z5612 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6738,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u127 Z3154 127),Z7693,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4444 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z5716 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2143,Z6842,Z2143,Z2143⟩,⟨(R u118 Z3217 118),Z7759,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4740 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5943 u116 116),Z1341,Z1341⟩,⟨(R u38 Z2365 38),(R Z6998 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3456⟩,⟨⟨(R u15 Z531 15),(R (R Z5005 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1518 26),Z6190,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2719 49),(R Z7149 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3730⟩,⟨⟨(R u15 Z737 15),(R Z5350 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1848,Z6547,Z1848,Z1848⟩,⟨(R (R Z3017 u90 90) u106 106),Z7423,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),(R Z5765 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,Z6895,Z2212,Z2212⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z308 15),(R Z4796 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,Z6030,Z1393,Z1393⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7042,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3528⟩,⟨⟨Z618,(R (R Z5040 u76 76) u106 106),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6242,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7192,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩,Z3858⟩,⟨⟨(R u15 Z760 15),(R (R Z5380 u36 36) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R Z6619 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3071,Z7618,Z3071,Z3071⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4584 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1238 26),(R Z5787 u36 36),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2245,Z6917,Z2245,Z2245⟩,(R u63 Z3271 63)⟩,⟨⟨(R u88 Z396 88),Z4881,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6082,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2535 113),Z7097,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨Z692,(R Z5128 u36 36),Z692,Z692⟩,⟨Z1659,Z6410,Z1659,Z1659⟩,⟨Z2859,Z7237,Z2859,Z2859⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5466 u36 36) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z6707 u116 116),Z2015,Z2015⟩,⟨(R Z3121 u116 116),Z7655,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4274 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4664 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u26 Z1294 26),(R Z5840 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2326,Z6977,Z2326,Z2326⟩,Z3325⟩,⟨⟨Z455,(R (R (R Z4942 u36 36) u76 76) u86 86),Z455,Z455⟩,⟨(R u26 Z1501 26),Z6135,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2576 113),Z7122,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3649⟩,⟨⟨Z712,Z5166,Z712,Z712⟩,⟨(R Z1786 u36 36),(R Z6482 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2958 113),Z7283,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4022 u106 106)⟩,⟨⟨Z969,Z5630,Z969,Z969⟩,⟨Z2104,Z6747,Z2104,Z2104⟩,⟨(R u127 Z3165 127),Z7708,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22465 ok22465)
