import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s34983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 1098959680724140052) (lf 90117)) (node (lf 1466531) (lf 1135014320964337722) (lf 134153572876356) (lf 1466531)) (node (lf 1441222253529727008) (lf 7895981175048344272936) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892519) (lf 14966390792) (lf 1892519) (lf 1892519))) (node (node (lf 756683911430455428) (lf 3375481) (lf 129753378816036) (lf 756683911430455428)) (node (lf 102816082665643) (lf 756683905725431824) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315480645) (lf 954857684640104492) (lf 7315480645) (lf 7315480645)) (node (lf 16846315699) (lf 105015306240048) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 119859854393368) (lf 111062083518506) (lf 14161191059)) (node (lf 102816619585683) (lf 1008892084880637976) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 8043708253324154880046) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 14966898758) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 981891932693938220) (lf 134152364916786) (lf 10478164998020239958042)) (node (lf 31339638497305) (lf 7822176177757792567324) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218715) (lf 8265096218100487585864) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105597) (lf 7305757404690416893960) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7453250307880231714852) (lf 1597579)) (node (lf 56628540153895) (lf 963883583041880142) (lf 120959835799626) (lf 56628540153895)) (node (lf 954873085387358340) (lf 900812289283096616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742795) (lf 105013293219860) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3408255) (lf 6936804525309719674918) (lf 13624369291)) (node (lf 59926403964965) (lf 9150359758868735950864) (lf 59926403964965) (lf 59926403964965)) (node (lf 999912930287337614) (lf 8264979109117012951084) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028053) (lf 860288695843356722) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 83418980840616371656237060) (lf 837759151358033948) (lf 945857082320945200) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 837764092583575576) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248573974) (lf 900822184887795764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067049149) (lf 14093639762) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 954870335063883822) (lf 111063023042616) (lf 270363)) (node (lf 11585104750433446215706) (lf 7379481341585722294300) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 794719) (lf 8265105228598277226574) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 6936714443421567451156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1613957) (lf 3408215) (lf 801730898994544676) (lf 1613957)) (node (lf 8486322024707295297670) (lf 1008923975214694486) (lf 129757136912476) (lf 8486322024707295297670)) (node (lf 118211393151111) (lf 8043681228427855724584) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389500973) (lf 860290893927120932) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 11140726822) (lf 3154255887)) (node (lf 15906218149) (lf 7379517363785671557136) (lf 15906218149) (lf 15906218149)) (node (lf 63227757764691) (lf 9298113870836938735660) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 105015709139000) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 878296496611885096) (lf 990899676335603760) (lf 12282159239)) (node (lf 31339772796967) (lf 100059182432280) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1117010363385823284) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 666607517010395144) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 113262784528436) (lf 9002893916859104002108) (lf 1269903)) (node (lf 8389107771) (lf 9150422815860589019164) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 9298167936022699835476) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 107763145932836) (lf 13356032135)) (node (lf 12416524455) (lf 79168327057424) (lf 12416524455) (lf 12416524455)) (node (lf 110514207752328) (lf 9298275998224501112872) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 14966636582) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035244966473436872712) (lf 107213658325016) (lf 6936804527508742930474) (lf 10035244966473436872712)) (node (lf 3288719405) (lf 8043708236831480463376) (lf 3288719405) (lf 3288719405)) (node (lf 8929206032956583854226) (lf 1116988373152989230) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114361) (lf 909834889686761540) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361555) (lf 94568939159596) (lf 16375513136) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 963883575726948376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 9298059835337991585850) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 846751500763267080) (lf 2056383) (lf 2056383))) (node (node (lf 6509830169) (lf 981884785264377910) (lf 134153036005436) (lf 6509830169)) (node (lf 139100906021037) (lf 8265096193911231774748) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925315) (lf 134153237332063) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 8117414150532183326740) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 963880284506996808) (lf 111063962566726) (lf 88253503491431971867082756)) (node (lf 565315) (lf 783718697629237288) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 105013292957716) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294115631238) (lf 3506553) (lf 93469628776486) (lf 900812294115631238)) (node (lf 129205167055019) (lf 7822176171160722800656) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315628113) (lf 1135001672419278892) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867109) (lf 122608163455024) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 136352529055768) (lf 129753781469226) (lf 14161240211)) (node (lf 837769598262853778) (lf 92362466721816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206597) (lf 8043735274921919152174) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366077) (lf 14966931530) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 1116999921515298860) (lf 103366441533496) (lf 103914386186389)) (node (lf 8120639513) (lf 9297915703657241051164) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 8265105225299742343240) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105569) (lf 107761266884616) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 828752495148138532) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 1008919579315667022) (lf 9003002010946742485066) (lf 88859811120685952419553314)) (node (lf 47834058006599) (lf 1008898681950601256) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 9932890132) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611119755) (lf 107212047581200) (lf 8707691956389057855526) (lf 11611119755)) (node (lf 59927477755949) (lf 7600842263873569800208) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465225) (lf 7822320301741961707564) (lf 5436465225) (lf 5436465225)) (node (lf 138554908754132) (lf 882810542271004722) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 954848892909928580) (lf 927831143905607708) (lf 1098979471933243440) (lf 954848892909928580)) (node (lf 33538930286613) (lf 963864884028997656) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 1135009369000722484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 14765514844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 221207) (lf 1008913530592428078) (lf 1098979471933440056) (lf 221207)) (node (lf 138001394393259) (lf 8264925057125391384604) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 9150566958536455831630) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 9002749779680795328532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3391835) (lf 828752496758816804) (lf 1105927)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 8265069178910537269288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 909832139095752740) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 129753513033766) (lf 9731956875)) (node (lf 26941189349415) (lf 9150404794865009737744) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 9298122878036193493036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 14966784056) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 819747502097350696) (lf 111056043720752) (lf 31337759301653)) (node (lf 11437233557518980268054) (lf 117653515960344) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 120410684874907) (lf 1135030259721961524) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 90169080578056) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 119857706909748) (lf 7748542341442337062972) (lf 1564823)) (node (lf 4094074925) (lf 7896107269240841109532) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 9150593984532266614870) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 9002812830075578630164) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 108862657576996) (lf 22541666230281)) (node (lf 11342749833) (lf 981863889643962384) (lf 11342749833) (lf 11342749833)) (node (lf 58829979607051) (lf 7379481350381815316524) (lf 58829979607051) (lf 58829979607051)) (node (lf 17181819116) (lf 105014769352746) (lf 17181819116) (lf 17181819116))) (node (node (lf 10035389090458612408328) (lf 10939170840) (lf 101166478721066) (lf 10035389090458612408328)) (node (lf 3288719377) (lf 7896161305839299887120) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 8264961095818015064110) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 945863680263340100) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 878301994438541356) (lf 828760193340211250) (lf 12550627475)) (node (lf 3825655861) (lf 1135020364117164056) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605853) (lf 9298113878533520130106) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 945830694041813000) (lf 1958111) (lf 1958111))) (node (node (lf 10805813393) (lf 1116992774085738550) (lf 9002902928456405270596) (lf 10805813393)) (node (lf 138551150198956) (lf 9150548916650155622428) (lf 138551150198956) (lf 138551150198956)) (node (lf 1597603) (lf 105012487651336) (lf 1597603) (lf 1597603)) (node (lf 3506479) (lf 107762072190996) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 6936723459416915230756) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1008916280780783688) (lf 129755660517446) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 7600842277067709333544) (lf 1630403) (lf 1630403)) (node (lf 1892521) (lf 860290892853379092) (lf 1892521) (lf 1892521))) (node (node (lf 5033517067) (lf 3375485) (lf 882796790993518630) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 9297915697060171284496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 8043600165833586163756) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 14965932080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 774708756574732316) (lf 846774590507466800) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 954855485616750616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364932) (lf 9298167915131978907694) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658288700) (lf 1062972121162809418) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638229) (lf 107214061076526) (lf 7748515317645549535288) (lf 103914654638229)) (node (lf 16644513974) (lf 6862963500321660567580) (lf 16644513974) (lf 16644513974)) (node (lf 139103053717661) (lf 9298140907827865796680) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 1062924286098538504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 90165322580004) (lf 4630683653)) (node (lf 96218610196615) (lf 1135020368882270286) (lf 15838576720) (lf 96218610196615)) (node (lf 98530627489893313900199942) (lf 7600878305864728363048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 1062930883168428052) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611119749) (lf 783715955024183312) (lf 7453331373773036159014) (lf 11611119749)) (node (lf 11068532865974057410596) (lf 8264925050528321617936) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535523123217) (lf 9298059827641410191404) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147495) (lf 14966734898) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 981874339434151964) (lf 103359462211632) (lf 116558702747780)) (node (lf 64325255864341) (lf 1135001672419213336) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1135017065582231604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 15838576735) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778263) (lf 1135014320159031342) (lf 129754720993336) (lf 778263)) (node (lf 9224227824150620029098) (lf 837755296490618908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 9298276019115222040654) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 7453250299084138692628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 7231970443788607258660) (lf 9597689991)) (node (lf 31339370061861) (lf 1117015865977405536) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 9298113868637915480104) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 990896932388569124) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 882798990016774186) (lf 11745222795)) (node (lf 11142328842871013425166) (lf 7822320286348798918672) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 133605361361107) (lf 9298167914032467279916) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 882810542942093372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 954870334661230632) (lf 655408) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 900819985864507416) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 9150485880549023481910) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 7231871349203642138632) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 136350381572148) (lf 945859281344397372) (lf 8191210140627507527822)) (node (lf 8389107757) (lf 9298059818845317169180) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 828743700665794580) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 8707773020082839044132) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 6346382602065745772560) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398212802) (lf 8043564137036567134252) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 882798991828877354) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 107214866432024) (lf 7305757423382114566186) (lf 1204243)) (node (lf 11215841098488869093392) (lf 8265105194513416765456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135158293) (lf 7600959373956556062766) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 14966882372) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 900827139401121836) (lf 9002857882564526833714) (lf 14698373275)) (node (lf 3825655849) (lf 1008923970718318616) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 7822347338732888768584) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 1098953083654111240) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 927843788759089210) (lf 9002920942854914785348) (lf 1335331)) (node (lf 138551150084252) (lf 9298167905236374257692) (lf 138551150084252) (lf 138551150084252)) (node (lf 7315693605) (lf 882780300131205128) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 7748542319452104507412) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 765702099828031524) (lf 1335431)) (node (lf 1368103) (lf 1135017070347386952) (lf 1062960569982255178) (lf 1368103)) (node (lf 5704851525) (lf 9150368779262130241576) (lf 5704851525) (lf 5704851525)) (node (lf 1646761) (lf 1004410478975811604) (lf 1646761) (lf 1646761))) (node (node (lf 1663115) (lf 3506557) (lf 1062940778772693030) (lf 1663115)) (node (lf 26941055131685) (lf 7379472327789397770256) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 7379535393577343860780) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187076642734132) (lf 1826864) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83417800140907063963435012) (lf 89620667072540) (lf 882806686598234160) (lf 83417800140907063963435012)) (node (lf 64325255864371) (lf 1134999473395925016) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 981884780365135924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245789) (lf 1826896) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345237) (lf 900827139535339566) (lf 9002893914660080746552) (lf 14832345237)) (node (lf 33539064487979) (lf 8264916049926136627228) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 8043735292514105196622) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 134149546344456) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3293523) (lf 1098968476816900132) (lf 11074084997)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 1099008059235991632) (lf 127005875364007)) (node (lf 113812943986823) (lf 7379535391378320605224) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 105014366699556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94568470151306) (lf 819744752043212816) (lf 9002857875967457067046) (lf 94568470151306)) (node (lf 130304812884139) (lf 900799095143563280) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223377) (lf 9298086849239174463532) (lf 6510223377) (lf 6510223377)) (node (lf 16712130803) (lf 1099000916571226162) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 1098981670956531760) (lf 5838675991)) (node (lf 64324987297813) (lf 927837185984806936) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 1008922871206674484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 16376389748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319055) (lf 107214866432052) (lf 7453367414664683094076) (lf 1319055)) (node (lf 1548349) (lf 1116978477548339228) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 9298122900026426048596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391773) (lf 846758097833033748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8117414159328276348964) (lf 11208351879)) (node (lf 10920724719606218129416) (lf 702640708586242064) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512069) (lf 9150566937645734903848) (lf 13490512069) (lf 13490512069)) (node (lf 1958063) (lf 1004400584578973734) (lf 1958063) (lf 1958063))) (node (node (lf 13892968591) (lf 1135014318145765392) (lf 990885382684278826) (lf 13892968591)) (node (lf 1071961176664260774) (lf 9150485859658302554128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 900815587817979950) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130805) (lf 990895278490615868) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946378259) (lf 1116999921246863400) (lf 14093533232) (lf 1946378259)) (node (lf 135801968418983) (lf 963880277192015896) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 8043735279319965663286) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 765686706665242632) (lf 2105535) (lf 2105535))) (node (node (lf 270365) (lf 138551552344116) (lf 1098981670956695612) (lf 270365)) (node (lf 68723570810909) (lf 8265069172313467502620) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 105015977697340) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 7453331363877431509012) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 1062939679261327396) (lf 110510650499207)) (node (lf 32438747488267) (lf 9150287701274697891856) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436432453) (lf 819749693805723692) (lf 5436432453) (lf 5436432453)) (node (lf 16443662515) (lf 990896932791222314) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 113262784528408) (lf 103365502009386) (lf 5570453523)) (node (lf 63225878470707) (lf 9298275985030361579536) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 8265042160611307880494) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1098986074036666436) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 954870334929666092) (lf 108863597101106) (lf 51131384569877)) (node (lf 66524279136281) (lf 1135030259721961496) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820701) (lf 9150512912042392404040) (lf 6241820701) (lf 6241820701)) (node (lf 8658034785) (lf 7231952413996934955016) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 1008908582051905594) (lf 115461874925636) (lf 417827)) (node (lf 4094107697) (lf 6862963506918730334248) (lf 4094107697) (lf 4094107697)) (node (lf 6912794663) (lf 105012487913480) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 945837291111841812) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 115458653700116) (lf 155653)) (node (lf 1351717) (lf 927851487487967304) (lf 8707854102468317904964) (lf 1351717)) (node (lf 1441222253529661472) (lf 8264916056523206393896) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911047) (lf 860277698713649172) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3408249) (lf 134151425392676) (lf 900799099506311300)) (node (lf 96218878664843) (lf 6862945479326081286160) (lf 96218878664843) (lf 96218878664843)) (node (lf 7315628107) (lf 981879282806980652) (lf 7315628107) (lf 7315628107)) (node (lf 16309182643) (lf 105015708942384) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 123156241842200) (lf 11409162282) (lf 12013723795)) (node (lf 133603213631667) (lf 1116978477548142616) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319301) (lf 8265069182209072152622) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727731888189) (lf 122609103142986) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 7231970454783723536440) (lf 10478164998020038606868)) (node (lf 66524279119897) (lf 8043537106642709839900) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890977949) (lf 9150539933640156676168) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 846751502105542664) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3162439) (lf 765702101975515172) (lf 1335443)) (node (lf 30239724199943) (lf 981897979403911246) (lf 129755928952906) (lf 30239724199943)) (node (lf 109964384813188) (lf 927833887449972776) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742763) (lf 945860935041040404) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3539327) (lf 7231952430489609371686) (lf 13624500363)) (node (lf 59927477723179) (lf 9297933711458680799248) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998050958) (lf 9150422824656682041388) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863572) (lf 1004403883919212594) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117108525670547) (lf 878304192388087836) (lf 12348489776) (lf 117108525670547)) (node (lf 64324987412517) (lf 900814488306286616) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 954865381221548084) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 14966997074) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 981880387217866798) (lf 12348686392) (lf 270359)) (node (lf 103916399648939) (lf 7600842270470639566876) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 9150548944137946316878) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 7231862348601457147924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 97867541135396) (lf 11074183301)) (node (lf 1384489) (lf 1008923977362178134) (lf 134155183489116) (lf 1384489)) (node (lf 8486466157489772093634) (lf 8265042157312772997160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 1004406082002976804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 1098969576328790054) (lf 5301739535)) (node (lf 15906349229) (lf 7822239221555506102288) (lf 15906349229) (lf 15906349229)) (node (lf 63228026216531) (lf 8043744281021662281772) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 945860937456959544) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 783718705078321192) (lf 1062957271447273520) (lf 14429642887)) (node (lf 30239992635415) (lf 109955995041816) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 1008926169741606964) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 81372987424776) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 116561319460916) (lf 891816085681651772) (lf 1564827)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 8265123247394833252438) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 6936777493816350752788) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 8117450188125295378468) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 819734300642705424) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 783720896652492844) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 990883183862710310) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728584) (lf 94568939094040) (lf 7231952432688632627242) (lf 10035389081661512728584)) (node (lf 26941189365777) (lf 8265069165716397735952) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929206034056095482002) (lf 1135002771930906670) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 909834883244310596) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361547) (lf 94562496708652) (lf 1062970465587003440) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 981897974504865816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 8265069188806141919290) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 882780298319101960) (lf 2023663) (lf 2023663))) (node (node (lf 270353) (lf 981891933365026870) (lf 8707854098070271393852) (lf 270353)) (node (lf 139100906021021) (lf 9298113862040845713436) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 860268901815189512) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 9002857866071852417044) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9003001981259928535060) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 981894680869027912) (lf 13288210502) (lf 88255274414894044227608610)) (node (lf 581699) (lf 6715398561528040243240) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 860285395295158292) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812294115631236) (lf 3539321) (lf 801731996492890150) (lf 900812294115631236)) (node (lf 129205167022219) (lf 7895963147455695224848) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315628101) (lf 7379517379178834346028) (lf 7315628101) (lf 7315628101)) (node (lf 68727597867093) (lf 107764957872176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 138549404860440) (lf 134151828045866) (lf 14161436819)) (node (lf 1089973376620322978) (lf 819747494782369816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330671253) (lf 8265096203806836424750) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329235005) (lf 990902975072010314) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684861595) (lf 1135001675037114412) (lf 9002857885863061717048) (lf 12684861595)) (node (lf 136901614297257) (lf 6420241642551826022428) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218709) (lf 9298122893429356281928) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 108860778528776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 846766893926055972) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1117005968225271886) (lf 14093533264) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 1116985074618105896) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726091) (lf 14966489108) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537279621) (lf 756694357259911184) (lf 9002839861568947552294) (lf 10537279621)) (node (lf 59927477723173) (lf 7822203192758487072784) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223439) (lf 7896107278036934131756) (lf 6510223439) (lf 6510223439)) (node (lf 138555110105300) (lf 1004410480989077554) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 116558702747794) (lf 927848736091652124) (lf 882808885621522480) (lf 116558702747794)) (node (lf 64325524332597) (lf 981879282806915096) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 954873077803057204) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 14764728412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 1116988376039227438) (lf 115461069619256) (lf 221199)) (node (lf 102816351084699) (lf 9150368772665060474908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 9298140911126400680014) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 6936723450620822208532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 101166076067876) (lf 2617319431)) (node (lf 31339370061863) (lf 1117012567442522202) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466157489704943750) (lf 9150512894450206359592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371817644) (lf 945860936114782244) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 134151559610406) (lf 9731956871)) (node (lf 25841409253391) (lf 9297978747454954586128) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 8265123224305089069100) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 1062954527768805432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 837761900606865448) (lf 13556596784) (lf 31337759285257)) (node (lf 11437512781245968695334) (lf 119852807651352) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956933029675210) (lf 1135043453861691444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 8117306057544056471560) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 119859854393396) (lf 111063291478076) (lf 1826967)) (node (lf 4094074909) (lf 8043681221830785957916) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 9298167937122211463254) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 6936804515414115024916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 909817290051633188) (lf 40133852274697)) (node (lf 12416524425) (lf 1008885487810838544) (lf 12416524425) (lf 12416524425)) (node (lf 129207314800843) (lf 7600842279266732589100) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 860285396771553322) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 13086654488) (lf 8707691958588081111082) (lf 9731956873)) (node (lf 3288703017) (lf 8043735258429244735504) (lf 3288703017) (lf 3288703017)) (node (lf 51132995624981) (lf 9150404811357684154414) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 1004418178778546244) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 837764099630121004) (lf 9002839868166017318962) (lf 14698111123)) (node (lf 31339772813353) (lf 963886874261880856) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 8265105217603160948794) (lf 6510321749) (lf 6510321749)) (node (lf 1958079) (lf 9127198728) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 1135007172595253302) (lf 909834882237677636) (lf 15100813469)) (node (lf 138551150198940) (lf 8265123215508996046876) (lf 138551150198940) (lf 138551150198940)) (node (lf 1089999768120737954) (lf 860285394489851912) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3211569) (lf 9002893894868871446548) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 747687703466000420) (lf 1597573)) (node (lf 774711505958748292) (lf 1117002669690388552) (lf 134153707094086) (lf 774711505958748292)) (node (lf 1663171) (lf 7822203205952626606120) (lf 1663171) (lf 1663171)) (node (lf 16711999689) (lf 1004406080929234964) (lf 16711999689) (lf 16711999689))) (node (node (lf 1171595) (lf 3391869) (lf 909818389160394790) (lf 1171595)) (node (lf 8633913990596238000266) (lf 6420241635954756255760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 8264961094718503436332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389300) (lf 115461539381296) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46731190542357) (lf 878296495806578716) (lf 97861903990832) (lf 46731190542357)) (node (lf 33538930286643) (lf 981877083783626776) (lf 33538930286643) (lf 33538930286643)) (node (lf 990909030104334484) (lf 9298276001523035996206) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672121417788) (lf 115461539381328) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684894365) (lf 837765199141748782) (lf 107764488110136) (lf 12684894365)) (node (lf 136351858475176) (lf 7379472334386467536924) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520916) (lf 9150593976835685220424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326211) (lf 1098953083654373384) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 11006246948) (lf 4630814725)) (node (lf 100616656707719) (lf 963886881576763476) (lf 16375513168) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 7822239234749645635624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 1098983322371915796) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479498884) (lf 878297594512916496) (lf 846767994779959334) (lf 774704907479498884)) (node (lf 103915460059301) (lf 9150368766067990708240) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 7822347323339725979692) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 990896933328093234) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 12616958000) (lf 1237015)) (node (lf 33538661720085) (lf 95661001654296) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 981897974504865844) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 15839518828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960966120767406094) (lf 100066497314868) (lf 134152767569976) (lf 10551960966120767406094)) (node (lf 9224227824150620029082) (lf 900805692213329948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 8043744303011894837332) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490073) (lf 93468420816916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 7453331372673524531236) (lf 10134560903)) (node (lf 26940786647049) (lf 1135030262339436640) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 8043744278822639026216) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958123) (lf 1062954526426628132) (lf 1958123) (lf 1958123))) (node (node (lf 13892706443) (lf 1116982327450206224) (lf 909820588183650346) (lf 13892706443)) (node (lf 96218744414351) (lf 7896107262643771342864) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 9298276000423524368428) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693419988264583224) (lf 945860937725395004) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330428900450345598984) (lf 981877088682983464) (lf 120952453726256) (lf 10330428900450345598984)) (node (lf 101717107957911) (lf 954863182198259736) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 8043708257722201391158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 747672310303211528) (lf 2105591) (lf 2105591))) (node (node (lf 1318945) (lf 136352529055796) (lf 12617121852) (lf 1318945)) (node (lf 8389107741) (lf 7822347314543632957468) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 105013293342740) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 7748461254658811691028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 945846087204864036) (lf 79791760605864921497911300)) (node (lf 58827026571307) (lf 6420169578360718196752) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 8264925065921484406828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 945860936517435434) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 109962102112280) (lf 7453331375972059414570) (lf 3422724115)) (node (lf 1466419) (lf 8265123208911926280208) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 7822320302841473335342) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 990899676537126980) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 927836092177694764) (lf 7453367409167124955186) (lf 1286173)) (node (lf 3825655833) (lf 1117010363385823256) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 7896134315027861192776) (lf 6510321693) (lf 6510321693)) (node (lf 8658067577) (lf 801715505831755784) (lf 8658067577) (lf 8658067577))) (node (node (lf 303139) (lf 927848738104918074) (lf 13153992772) (lf 303139)) (node (lf 1564859) (lf 6420241649148895789096) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1004410478170505224) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 111060607123476) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 6789167521225479897124) (lf 1597575)) (node (lf 30239724216359) (lf 954876381639639118) (lf 115462277578826) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 9297942731852075089960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711753897) (lf 891817739512496148) (lf 16711753897) (lf 16711753897))) (node (node (lf 11476787339) (lf 3539325) (lf 1098969576328527910) (lf 11476787339)) (node (lf 33538393350187) (lf 7600833256674315042832) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405532717199) (lf 7600896322462261133356) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 120952655151152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371656237074) (lf 107212853116956) (lf 891813885987192880) (lf 83418980840616371656237074)) (node (lf 33538661834789) (lf 783720896249823256) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653250196) (lf 1008906378532012084) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067245757) (lf 129757338239056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730837) (lf 927837191689322542) (lf 891813886658396216) (lf 121508719730837)) (node (lf 32439015923739) (lf 9150359765465805717532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763703452) (lf 8265096221399022469198) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375377) (lf 738671705970737172) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 6789203550022498926628) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 1117009268907638868) (lf 120960372670546) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 8264979106917989695528) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1004400584444756004) (lf 1941613) (lf 1941613))) (node (node (lf 94568470102148) (lf 837759150552727568) (lf 7453367402570055188518) (lf 94568470102148)) (node (lf 15906218155) (lf 954842291477315600) (lf 15906218155) (lf 15906218155)) (node (lf 53331750363153) (lf 8043735273822407524396) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 860290895269298232) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1134996726765027356) (lf 909834881834975280) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 963865983540641816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 1117009263874179124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9335178535360133824700) (lf 1062970465587028060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564833) (lf 109962102112308) (lf 882808886426894396) (lf 1564833)) (node (lf 4094124085) (lf 1134992876326256668) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450596896) (lf 8265123246295321624660) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440925) (lf 81369229557780) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 8707709969688055742500) (lf 13355835527)) (node (lf 92919941079177) (lf 756683904919994384) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 9298140890235679752232) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 1004406082137194534) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 89620666875928) (lf 1062942977795948586) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 9298059812248247402512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 954858784151732270) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775554745) (lf 1062954528037240892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 1134999476013858856) (lf 1098993765584617520) (lf 3959660571)) (node (lf 135801968320663) (lf 981894675969933336) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 8265105215404137693238) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 93467615510536) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 900827140072210486) (lf 115461338054716) (lf 6509830173)) (node (lf 68723570745373) (lf 9150512887853136592924) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 107764958093380) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 846758099175309332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454789) (lf 3309941) (lf 1098968476817162276) (lf 92918464454789)) (node (lf 58827831894059) (lf 9297861653864642740240) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241787979) (lf 837764092583641132) (lf 6241787979) (lf 6241787979)) (node (lf 16577880275) (lf 990885382885965866) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 116561319460888) (lf 8707709972986590625834) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 756690501989793816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 9150485876150976970798) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846250203) (lf 1099000917779185732) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020867438799962132) (lf 963864889196724268) (lf 11946033202) (lf 10478020867438799962132)) (node (lf 3825639465) (lf 6346436651858344083484) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 9298086864632337252424) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056889) (lf 828737103596027912) (lf 1056889) (lf 1056889))) (node (node (lf 1351843) (lf 1008913531397734458) (lf 9002956971651933814852) (lf 1351843)) (node (lf 8657510449) (lf 7379472340983537303592) (lf 8657510449) (lf 8657510449)) (node (lf 1958119) (lf 945860934235734024) (lf 1958119) (lf 1958119)) (node (lf 3359031) (lf 9932767252) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 120956211920916) (lf 286725)) (node (lf 29140078370853) (lf 954873085252239432) (lf 9003002007648207601732) (lf 29140078370853)) (node (lf 1441222253261226016) (lf 9150359772062875484200) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 8707854084876131860516) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 7379454313390888255504) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241787973) (lf 1008900880973856812) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 105015977410608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 123158389325848) (lf 1062942977796210730) (lf 14161207443)) (node (lf 133602945163411) (lf 774711497837576216) (lf 133602945163411) (lf 133602945163411)) (node (lf 117112149942421) (lf 9150512897748741242926) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926889558125) (lf 945866978798223434) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164998020239958036) (lf 1008913530458210348) (lf 7305757431078695960632) (lf 10478164998020239958036)) (node (lf 3825541145) (lf 8264898035527627112476) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 9298113886230101524552) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105593) (lf 103363220307976) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597587) (lf 3260743) (lf 93469494558756) (lf 1597587)) (node (lf 56628540203047) (lf 981897981551394894) (lf 134153975529546) (lf 56628540203047)) (node (lf 116561454579844) (lf 963862685005807656) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181262891) (lf 945837291984273428) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279627) (lf 10939293748) (lf 828753596270444582) (lf 10537279627)) (node (lf 33538393350181) (lf 783705503489703952) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978770998018190) (lf 9297996777246626889772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138555110105330) (lf 860290894866645042) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 117108525670533) (lf 900809546141335580) (lf 990893079265738800) (lf 117108525670533)) (node (lf 64324987412501) (lf 927836086473162776) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1008908577555300404) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 1098993770618060882) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270351) (lf 981891932828155950) (lf 990893079265935416) (lf 270351)) (node (lf 138001394393267) (lf 7822203199355556839452) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 9298122896727891165262) (lf 778327) (lf 778327)) (node (lf 3195157) (lf 738671708118220820) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 9002812838871671652388) (lf 13221666949)) (node (lf 26940786663461) (lf 1135024766928781398) (lf 134156257230956) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 9298059825442386935848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484331) (lf 882810541331480612) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154239499) (lf 954852740864573456) (lf 115459861659686) (lf 3154239499)) (node (lf 1062952877763674276) (lf 7896026197850478526480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438020456222141603906) (lf 8265105209906579554348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 12819300408) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 92369915904040) (lf 1098986069003108400) (lf 14429905047)) (node (lf 65424633258023) (lf 113254932578328) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 1117012562409111604) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 738665108900970504) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 117658683621428) (lf 108864268189756) (lf 1826971)) (node (lf 68723570860085) (lf 7600959364060951412764) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 9150566962934502342742) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3260771) (lf 8707745998485074772004) (lf 1122313)) (node (lf 101716168319113) (lf 900799095143333904) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107553867) (lf 6715398563727063498796) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1062940778773078054) (lf 1958125) (lf 1958125))) (node (node (lf 10035389090458612408334) (lf 107213926793240) (lf 7453313361573549899818) (lf 10035389090458612408334)) (node (lf 3288719401) (lf 9150512881256066826256) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 6863008546213539004462) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 107764957970500) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550643867) (lf 107213926858796) (lf 1099008059235991600) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 1008919572671741976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 9150512904345811009594) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 909801896485978120) (lf 2023647) (lf 2023647))) (node (node (lf 6509830161) (lf 1008906383028650038) (lf 9003002003250161090620) (lf 6509830161)) (node (lf 139100905906333) (lf 8043744272225569259548) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 1004384089891045384) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 747687701318516772) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 981894683016511560) (lf 115462009143366) (lf 88255274378863047984037892)) (node (lf 680003) (lf 6862972514117985091624) (lf 680003) (lf 680003)) (node (lf 2040039) (lf 860288693830090772) (lf 2040039) (lf 2040039))) (node (node (lf 1138699) (lf 3187075) (lf 828753594659766310) (lf 1138699)) (node (lf 6862972516324592599178) (lf 8264898028930557345808) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495254456089575498) (lf 7600878308063751618604) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 68727597867061) (lf 107758515421232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 138551552344088) (lf 8707854088174666743850) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 900812289282998296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 8265123225404600696878) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658419804) (lf 1062960575552520266) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345243) (lf 1135014320024813612) (lf 7305793459875714990136) (lf 14832345243)) (node (lf 12416630952) (lf 774704901304713244) (lf 12416630952) (lf 12416630952)) (node (lf 123709890928797) (lf 8265123239698251857992) (lf 123709890928797) (lf 123709890928797)) (node (lf 3187075) (lf 111059801817096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 882795691481890852) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1117005970372755534) (lf 1098993765584617552) (lf 88859811120682653817520134)) (node (lf 47833655336967) (lf 1134999473396023336) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726059) (lf 990896931314827284) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611021445) (lf 878294295977984016) (lf 7231970444888118886438) (lf 11611021445)) (node (lf 11068316686594672508964) (lf 7895990169053459496976) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465169) (lf 8265042159511796252716) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 909832140035276850) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 954870333855924252) (lf 891816085010481200) (lf 116558232961156)) (node (lf 31339638464533) (lf 1008900880973791256) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1008916274136809524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 14967079004) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778267) (lf 1116999921649516590) (lf 9002956965054864048184) (lf 778267)) (node (lf 138001260109995) (lf 9297942725255005323292) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 9150593980134220103758) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 91269397528596) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 8707691955289546227748) (lf 4764803079)) (node (lf 26940786663433) (lf 1135026965952036954) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 12819136548) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 828755793683021866) (lf 11745239183)) (node (lf 61026049810471) (lf 7379535378184181071888) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092925651) (lf 9150566939844758159404) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 1098983324787834936) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 900812295390167080) (lf 990902974870536240) (lf 10330320810210796666888)) (node (lf 11437512781245968695318) (lf 123151745187864) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8191345281055680184474) (lf 7822257256844736544822) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 747672308155727880) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 123156241842228) (lf 8117477222917199183932) (lf 1564815)) (node (lf 8389107765) (lf 8265042150715703230492) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 9298276023513268551766) (lf 827427) (lf 827427)) (node (lf 3260709) (lf 7231952420594004721684) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 111061680865316) (lf 40134926016521)) (node (lf 828755251310133384) (lf 1116971880478343184) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410416439435) (lf 7822203208151649861676) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 860290894329774122) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 100066497314840) (lf 9002839863767970807850) (lf 10805715081)) (node (lf 3288702993) (lf 8265096187314162008080) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 7822257252446690033710) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 13154902084) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 878304193461829676) (lf 846774591849726002) (lf 12550627467)) (node (lf 31339772813337) (lf 981901273039798296) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057749) (lf 9150593969139103825978) (lf 68725987057749) (lf 68725987057749)) (node (lf 1827007) (lf 990866690986606600) (lf 1827007) (lf 1827007))) (node (node (lf 15100813457) (lf 1135014320695902262) (lf 111063828348996) (lf 15100813457)) (node (lf 1135011022429847708) (lf 9298140883638609985564) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852630117) (lf 860288693024784392) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 108861583835156) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 91270471270436) (lf 1138823)) (node (lf 92370051022980) (lf 1117002671837872200) (lf 13556645962) (lf 92370051022980)) (node (lf 1728707) (lf 7895990182247599030312) (lf 1728707) (lf 1728707)) (node (lf 2040009) (lf 882810540257738772) (lf 2040009) (lf 2040009))) (node (node (lf 1269899) (lf 3416479) (lf 91264834207782) (lf 1269899)) (node (lf 8633913991695749628042) (lf 774698304234946576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 9150404810258172526636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 1564720) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 783715955829489692) (lf 11945787440) (lf 46732801155093)) (node (lf 31339638579237) (lf 1008898681950502936) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 837769590141796404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852565098911132447113276) (lf 1564752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832378013) (lf 878304193596047406) (lf 8117450199120411656248) (lf 14832378013)) (node (lf 16644513960) (lf 7822194192156302082076) (lf 16644513960) (lf 16644513960)) (node (lf 1008927827197329564) (lf 9298167929425630068808) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178761) (lf 120955406614536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122437) (lf 3162451) (lf 990882084149395492) (lf 1122437)) (node (lf 127005875314855) (lf 981901280086278228) (lf 1062970465587003472) (lf 127005875314855)) (node (lf 118211393167559) (lf 8264961092519480180776) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 1099000914557960212) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571773572) (lf 89619861766160) (lf 7748479278952925855782) (lf 85771571773572)) (node (lf 11611234469) (lf 9297942718657935556624) (lf 11611234469) (lf 11611234469)) (node (lf 6510223433) (lf 8265069181109560524844) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 1062954527366152242) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 1008913529384468508) (lf 990895278289027120) (lf 1677910035)) (node (lf 64325524299813) (lf 819750793317302296) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 1008919572671742004) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 16376127604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319067) (lf 107214597963828) (lf 8707854095871248138296) (lf 1319067)) (node (lf 9224227824150619963546) (lf 954848888547082268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 8265105231896812109908) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522841) (lf 801722100888240148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 846766895268331556) (lf 11208302727)) (node (lf 31338833158153) (lf 1135030264486920288) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 8265105207707556298792) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 1098983323445657636) (lf 1958119) (lf 1958119))) (node (node (lf 11745222791) (lf 1116999919636250640) (lf 93463857463338) (lf 11745222791)) (node (lf 131403384971431) (lf 8043681215233716191248) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 819750793317351470) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623416) (lf 12819333180) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10330428900450345582600) (lf 1008898686447255592) (lf 129749620490288) (lf 10330428900450345582600)) (node (lf 135802102669491) (lf 1116992771199516696) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 8265069186607118663734) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 91268592222216) (lf 2105583) (lf 2105583))) (node (node (lf 2214830105) (lf 138549404860468) (lf 990895278289190972) (lf 2214830105)) (node (lf 33538661785629) (lf 7896134290838605381660) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 12818571312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 101165002326036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 11006509092) (lf 79791760605869319544422404)) (node (lf 32438613270539) (lf 702640710196887568) (lf 32438613270539) (lf 32438613270539)) (node (lf 1053955576127045770) (lf 9150368781461153497132) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 12819185706) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 109964249595928) (lf 846770193803214890) (lf 5570207763)) (node (lf 32439284441139) (lf 9150566924451595370512) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 7896107279136445759534) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 1062957277017636932) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 927848737165393964) (lf 107764085456946) (lf 33537051025429)) (node (lf 8120639543) (lf 1008926169741606936) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 8043708267617806041160) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 97865662087176) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 954870335869190202) (lf 1062957271447371844) (lf 319523)) (node (lf 1564855) (lf 774711498374479912) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 891817738707189768) (lf 7852564517) (lf 7852564517)) (node (lf 3326259) (lf 8117477200926966628372) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 6936741473815424745508) (lf 1204363)) (node (lf 56628003282983) (lf 954876383787122766) (lf 8117513259410799607882) (lf 56628003282983)) (node (lf 117111478853765) (lf 819747494782468136) (lf 117111478853765) (lf 117111478853765)) (node (lf 136354878521512) (lf 909832138022010900) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 13624270987) (lf 3359103) (lf 6789203551122010554406) (lf 13624270987)) (node (lf 59926672416811) (lf 7822194185559232315408) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532684431) (lf 7822257251347178405932) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 129755190755376) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840614172431630340) (lf 819744752848519196) (lf 909828284765110320) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 94561490010136) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672326) (lf 1116992771199516724) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067180253) (lf 134153237332048) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832607389) (lf 927848737299611694) (lf 108863999754296) (lf 14832607389)) (node (lf 11585104750433446281258) (lf 9297933718055750565916) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1135030266232471708) (lf 9298113889528636407886) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408145) (lf 6567779561946705330196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1220741) (lf 3424597) (lf 6936777502612443775012) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 129756465823826) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 9297996775047603634216) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478765) (lf 860288694903832612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 94568470151300) (lf 900809545336029200) (lf 107763280150566) (lf 94568470151300)) (node (lf 12684992677) (lf 1116971880478572560) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 8265096202707324796972) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1004406083345154104) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 107757508788272) (lf 12282159251)) (node (lf 93091568025198314593222676) (lf 1008901980485435416) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825607806998102042) (lf 1135023662652096564) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872510601273245884) (lf 1098999268176199772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826977) (lf 109964249595956) (lf 107764756545596) (lf 1826977)) (node (lf 4094124077) (lf 7379535384781250838556) (lf 4094124077) (lf 4094124077)) (node (lf 140752589668572) (lf 9150566961834990714964) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 9932505108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 9002857874867945439268) (lf 11208417415)) (node (lf 11342766245) (lf 774698303697911824) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 9150593959243499175976) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 882796792805621798) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 107212852920344) (lf 6789203553321033809962) (lf 1187857)) (node (lf 1071961176664227982) (lf 7822347307946563190800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 981880382318608430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 1098983325056270396) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107144219) (lf 783720904101576748) (lf 14764703792) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 1008916274136809496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 8265123229802647207990) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 801715503818473480) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 927848737836482614) (lf 120958896275516) (lf 2214797329)) (node (lf 95509714816837451367415836) (lf 9298086840443081441308) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892515) (lf 1564767) (lf 1892515) (lf 1892515)) (node (lf 3195179) (lf 7748479269057321205780) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110510650499205) (lf 3342709) (lf 115459727441956) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 6346436645261274316816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529803) (lf 900814488306352172) (lf 7315529803) (lf 7315529803)) (node (lf 16577880243) (lf 1062954526829281322) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 117658683621400) (lf 9002857878166480322602) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 774704900767711256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785989) (lf 9298059828740921819182) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250171) (lf 13289119814) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 963877534184423468) (lf 1098976173398556722) (lf 10478164982626875818004)) (node (lf 3825639449) (lf 756690502795198492) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 7896161336625625464904) (lf 8389369885) (lf 8389369885)) (node (lf 1056865) (lf 101164197019656) (lf 1056865) (lf 1056865))) (node (node (lf 1368227) (lf 1116999922454822970) (lf 120959433146436) (lf 1368227)) (node (lf 1441184869865881632) (lf 7600833269868454576168) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 2023655) (lf 12818907144) (lf 2023655) (lf 2023655)) (node (lf 3424567) (lf 990873288056635412) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 129752305074196) (lf 155655)) (node (lf 55528357437477) (lf 963880282359513160) (lf 9003074065242245660740) (lf 55528357437477)) (node (lf 1597507) (lf 9297933724652820332584) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 860280997248581652) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812293645844612) (lf 3449251) (lf 765703199339659302) (lf 900812293645844612)) (node (lf 129205167038635) (lf 7600815242275805528080) (lf 129205167038635) (lf 129205167038635)) (node (lf 7315529797) (lf 1116987273641361452) (lf 7315529797) (lf 7315529797)) (node (lf 2007157) (lf 103360468844592) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 136350381572120) (lf 120957688315946) (lf 12013756563)) (node (lf 133603213598867) (lf 783718697226534936) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 9298086850338686091310) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329366109) (lf 13557555274) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361557) (lf 1116987276527599660) (lf 846777890384609336) (lf 10537361557)) (node (lf 8120639529) (lf 9150341751067296202780) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 8043744296414825070664) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018081) (lf 7453367386077380771848) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 801730896981262372) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1008919577168183374) (lf 8707854105766852788298) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 981877083783725096) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 12819005460) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611021451) (lf 89619861536784) (lf 101166210285606) (lf 11611021451)) (node (lf 59926672416805) (lf 7379481334988652527632) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092016033906830) (lf 7600959372857044434988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498580) (lf 1004406082942500914) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 85771907383428) (lf 900827138327379996) (lf 1062950674377408560) (lf 85771907383428)) (node (lf 33538930286629) (lf 954857684640038936) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1116994970222805044) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653533) (lf 1099000918718709842) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778273) (lf 1008901984982138926) (lf 1062950674377605176) (lf 778273)) (node (lf 103916399583387) (lf 8043564128240474112028) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 8265123242996786741326) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 90169885884436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 6936804524210208047140) (lf 13221798021)) (node (lf 31338833174565) (lf 1008926174237950042) (lf 9003074078436385194076) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 7822347321140702724136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726061) (lf 891817740586237988) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 120957419880486) (lf 5301985295)) (node (lf 1433647) (lf 8043600150440423374864) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 9150548925446248644652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 12348809272) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 107213658423336) (lf 13288128560) (lf 963870385950048390)) (node (lf 65424633258007) (lf 116553870114840) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 1117015860944044084) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 738665111048454152) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 117660831105076) (lf 909830484191166524) (lf 1237135)) (node (lf 68723570860061) (lf 7822320292945868685340) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 9298140915524447191126) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 97866467393556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3309923) (lf 9002893903664964468772) (lf 40133852209159)) (node (lf 12416524453) (lf 963849490866044944) (lf 12416524453) (lf 12416524453)) (node (lf 50033081278475) (lf 6862972516317008347180) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105581) (lf 1099000915765919782) (lf 2105581) (lf 2105581))) (node (node (lf 82209907429036952849072136) (lf 95668450738200) (lf 828755795293700138) (lf 82209907429036952849072136)) (node (lf 26941189333009) (lf 9298086833846011674640) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995625029) (lf 7822239238048180518958) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 945863686705791044) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 819749701120606252) (lf 6936804531906789441586) (lf 14698127515)) (node (lf 1515577) (lf 1117005965339246616) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 8043735281518988918842) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 74772159791112) (lf 2023615) (lf 2023615))) (node (node (lf 794657) (lf 1008913531129298998) (lf 108864805060676) (lf 794657)) (node (lf 103916332482716) (lf 8265105201110486532124) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990819) (lf 860277697908342792) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 882786896194338836) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 6789149506826970382372) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1008916278633300040) (lf 120959567364166) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 7379481348182792060968) (lf 1614019) (lf 1614019)) (node (lf 1892553) (lf 828743701672427540) (lf 1892553) (lf 1892553))) (node (node (lf 5033287691) (lf 3219847) (lf 846767993437683750) (lf 5033287691)) (node (lf 8633913991695816810658) (lf 9150341744470226436112) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1495254456089575492) (lf 7822239236948668891180) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 66528305913909) (lf 12818448432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 756694358065217564) (lf 828760191729549360) (lf 1220629)) (node (lf 1089973376418857106) (lf 927833887449874456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 9150593962542034059310) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419772) (lf 1062960569982378058) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805813397) (lf 95668450787374) (lf 882806687403638840) (lf 10805813397)) (node (lf 136351858475176) (lf 6715389547731715719196) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 9150566955237920948296) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 9127460872) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 909817289648767012) (lf 2483200005)) (node (lf 100617059377319) (lf 1135020366734786638) (lf 14764703824) (lf 100617059377319)) (node (lf 56630687883271) (lf 7379517376979811090472) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 1062954525352886292) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611119761) (lf 774708755769425936) (lf 7305757421183091310630) (lf 11611119761)) (node (lf 11068532865974057410602) (lf 8043564121643404345360) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53331750412361) (lf 9150485875051465343020) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147507) (lf 12819251250) (lf 8121147507) (lf 8121147507))) (node (node (lf 954848892909928580) (lf 963877533110681628) (lf 909830483788398640) (lf 954848892909928580)) (node (lf 64325255864357) (lf 1116987273641295896) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 1117002666804314164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 15839256684) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 188431) (lf 1135002774548742190) (lf 120958627840056) (lf 188431)) (node (lf 7010609527555859234970) (lf 819740897712701468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 6936741465019331723284) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 9002839860469435924516) (lf 4765048839)) (node (lf 31338833174537) (lf 1117015863829921888) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 9150539916047970631720) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927727) (lf 14966620196) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 846770192460939306) (lf 13892722831)) (node (lf 11142328842871013457934) (lf 7600959357463881646096) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 118211795902611) (lf 9150593961442522431532) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515448) (lf 1099000916973879352) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 900827139132686376) (lf 1062960569982206000) (lf 10330428900450345598996)) (node (lf 11437512781245968597014) (lf 136347495333912) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675162) (lf 8265042165009354391606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899614) (lf 6789149491433807593480) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1826959) (lf 123158389325876) (lf 9002920938456868274236) (lf 1826959)) (node (lf 4094009373) (lf 9150485866255372320796) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 9150593986731289870426) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 7453313349478921994260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 8117477209723059650596) (lf 40134926082057)) (node (lf 1400875) (lf 6198808649475800924176) (lf 1400875) (lf 1400875)) (node (lf 129207314768011) (lf 7895990184446622285868) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 882810541734133802) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 107214597963800) (lf 7231970447087142141994) (lf 87970662170760)) (node (lf 3288670225) (lf 8043744265628499492880) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 8264979110216524578862) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 13154115652) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 900814494413422636) (lf 103366038880306) (lf 14698111115)) (node (lf 66524279136309) (lf 981902372551442456) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 9298167921729048674362) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 1062924286098276360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 123156108116112) (lf 900827140340645946) (lf 8117477227315245695044) (lf 123156108116112)) (node (lf 1135011022429847708) (lf 9150593952646429409308) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693637) (lf 882810539452432392) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 909808493958610964) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8117315080136474017828) (lf 1204359)) (node (lf 94569074278532) (lf 1135017068199903304) (lf 990902974870585418) (lf 94569074278532)) (node (lf 1613893) (lf 8264925063722461151272) (lf 1613893) (lf 1613893)) (node (lf 2039977) (lf 882786897200971796) (lf 2039977) (lf 2039977))) (node (node (lf 1400971) (lf 3441021) (lf 11140464678) (lf 1400971)) (node (lf 1417261) (lf 6715389541134645952528) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 9297978762848117375020) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676543674628493180980) (lf 778288) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 846777889042399280) (lf 46732801187861)) (node (lf 31339638579221) (lf 1116985074618007576) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098995421161226388) (lf 954863182198259764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792886373586534460) (lf 778320) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861589) (lf 900815593925050414) (lf 8707746009480191049784) (lf 12684861589)) (node (lf 1531963) (lf 7895981168451274506268) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 7896161339924160348238) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3211529) (lf 129751499767816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 1062939679261065252) (lf 10000343173)) (node (lf 100617059360903) (lf 1008922875703066708) (lf 1098999263142838352) (lf 100617059360903)) (node (lf 127007486189767) (lf 9150404808059149271080) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 860280998322323492) (lf 15772246187) (lf 15772246187))) (node (node (lf 94567664795780) (lf 107212047810576) (lf 103365233573926) (lf 94567664795780)) (node (lf 12684992683) (lf 819734300642934800) (lf 12684992683) (lf 12684992683)) (node (lf 5436416017) (lf 9150512896649229615148) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 1098983324385181746) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 1116982328255512604) (lf 1062952873400696880) (lf 3691192343)) (node (lf 64325524299797) (lf 900815587817930776) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961290) (lf 1117005965339246644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345000124) (lf 16375513183) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319063) (lf 102265520603188) (lf 7305793462074738245692) (lf 1319063)) (node (lf 9224227823600260169882) (lf 1008892084880834588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 9150548947436481200212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 828743699055116308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 103365099356196) (lf 13355786375)) (node (lf 31339370061833) (lf 1135043458626453624) (lf 31339370061833) (lf 31339370061833)) (node (lf 1477224663142154248) (lf 8265123222106065813544) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1958095) (lf 1099000915631702052) (lf 1958095) (lf 1958095))) (node (node (lf 13892706439) (lf 1134996725959720976) (lf 11408900138) (lf 13892706439)) (node (lf 855780147877691534) (lf 8265042144118633463824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 837765192095268910) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756607032) (lf 14966816828) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1269787) (lf 1116985077504344104) (lf 134148203872304) (lf 1269787)) (node (lf 101717107859607) (lf 927851479636181016) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 9150512902146787754038) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 8117315064743311228936) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 138546787147828) (lf 1062952873400860732) (lf 2214830097)) (node (lf 68723570810925) (lf 8043708243428550230044) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 105015709261880) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 9002839851673342902292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 990882084149657636) (lf 92918464454791)) (node (lf 58827831877675) (lf 6715317483540607893520) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173196812426) (lf 9297942734051098345516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 14966669354) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 113260637044760) (lf 7748479281151949111338) (lf 3422740499)) (node (lf 32439284424723) (lf 9150593946049359642640) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 8043681231726390607918) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 1062957271447494724) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477269) (lf 954857689941966892) (lf 9002893911361545863218) (lf 33537319477269)) (node (lf 31339772715033) (lf 1117015860944044056) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369941) (lf 8265069196502723313736) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 6936804508817045258248) (lf 1056893) (lf 1056893))) (node (node (lf 352291) (lf 981886984287633466) (lf 1098986069003206724) (lf 352291)) (node (lf 1564847) (lf 6715389554328785485864) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 909801897895477256) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 9002920916466635718676) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 7231889378995314442276) (lf 1335435)) (node (lf 30239321546759) (lf 963883580894396494) (lf 9002956974950468698186) (lf 30239321546759)) (node (lf 116561655931074) (lf 837761893560385576) (lf 116561655931074) (lf 116561655931074)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3383707) (lf 6936777503711955402790) (lf 11476885643)) (node (lf 33538124898341) (lf 8264916043329066860560) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998051014) (lf 8043618180232095678508) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576213) (lf 134153237332016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 878301993364799516) (lf 101160438923312) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 819749693805658136) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672278) (lf 1135007169977434164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180221) (lf 14094426194) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939732) (lf 954858789453594670) (lf 909828285167910968) (lf 8117414157133615939732)) (node (lf 11585104750433446281242) (lf 783712100559470620) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1826911) (lf 8043744299713359953998) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 6789140490831622602772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1351813) (lf 3359063) (lf 7231925407792333471780) (lf 1351813)) (node (lf 8486322021408760414342) (lf 981902379597906006) (lf 134154512400466) (lf 8486322021408760414342)) (node (lf 127008023109831) (lf 7600959370658021179432) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1004403882979688484) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 900827137522073616) (lf 909818389563260966) (lf 1171471)) (node (lf 130304812884133) (lf 1134986279256490000) (lf 130304812884133) (lf 130304812884133)) (node (lf 50033618231379) (lf 9150539918246993887276) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 882810542673657912) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 774711505823563816) (lf 13153894448) (lf 14429642899)) (node (lf 1499191) (lf 1116988373152940056) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1008923970718318644) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 1099008064269221996) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 113260637044788) (lf 8117450201319434911804) (lf 1269911)) (node (lf 4094124061) (lf 8264979100320919928860) (lf 4094124061) (lf 4094124061)) (node (lf 123709958095008) (lf 9150593983432754987092) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522845) (lf 1062930883168043028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 7453367401470543560740) (lf 13355901063)) (node (lf 101716168335497) (lf 783705503086870544) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495625) (lf 9298167911833444024360) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 12819152934) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 92369915805720) (lf 6936777505910978658346) (lf 44533509398537)) (node (lf 8781505959233624260750) (lf 7896134284241535614992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 1008901980485484590) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249018101) (lf 1099000917242314812) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 878297596391964716) (lf 15838576688) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 1117002666804314136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 9150485882748046737466) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 828737101985349640) (lf 2056415) (lf 2056415))) (node (node (lf 270361) (lf 954870335600754742) (lf 129754989428796) (lf 270361)) (node (lf 103916399599773) (lf 7896161312436369653788) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990891) (lf 129755190755423) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 103364025614356) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 120957285662756) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 6420223621556246741008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241738821) (lf 927836086473228332) (lf 6241738821) (lf 6241738821)) (node (lf 16846315731) (lf 1098983323848310826) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 117660831105048) (lf 107763548586026) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 783712100156669976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134705007206611) (lf 7822347324439237607470) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 13288333382) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 981879287706239020) (lf 129754318340146) (lf 85837127663781805736280084)) (node (lf 8120639541) (lf 7379454319987958022172) (lf 8120639541) (lf 8120639541)) (node (lf 123709890978005) (lf 8043735289215570313288) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050873) (lf 7231970428395444469768) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 1135009371618508858) (lf 129755526299716) (lf 1400995)) (node (lf 1441222253529727024) (lf 7822194198753371848744) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1892551) (lf 9127583752) (lf 1892551) (lf 1892551)) (node (lf 3359035) (lf 1062930883168305172) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9a10ac1fb04294a262d69288a57b080495e529387ea4a4a1abc1fd06ad1f6e02287daa6d7044c69d536981de016411e5367829e4d9642c87b1910e1ec29b1c601047d4d86080812ea6bf0b949aed2b119c11f6644387d88ffb221c3fe535b85020eba9acc6950836207c43d53578f5221ea9aac6450bd505be0b7812aa6a70184305844aa6a3035406880268837102420d534f8bb6006c11e534d8b421df42db53458efa15bc089933725c64d129a5d34b09e213b47f4534ba00613e48fc51f7a3ee30be5868373185d47de1c291f6a6931bcc2c4873689bf105426f534787ee033493b534583b20efc0ad817e90831de42d28539097e211c424889f112a215442085b70346147a9a1c7790ade4cdc0ed934190c205fc3dfc8190f7d4cc60f393308a73057c37684bf0a714cfe37a83b08b7716842dd533d8c02187299dc6550ca617aa99cc859110b221c44253378b42076c2b785b6986f0e1c1c48375161523861c3838911c11eae2048031023a1eac20d44df8d06137a5aacc3716a94cae20a840f0a2d2f069958bc1077a2e6a8adc7810c921cd2793c5ad0d8a10ec2974efb9c6a3c9c2778efaa28b45147e084ef22b5137e08584dea66b1e0498c93210bd54cce4ac838512114cc62d0877d0b6e4b2c201532f877e27f2996c4130c6e17aa995c3cf077e328a994c03f058202f2993c5db003608fa1d9c3f3076530de1c28373186d2d565aa8371162d4c96009801b01014c8e02a823e89b716ac2d684daa6431824302876ea63f0a041d842fb83f20bea98ec4150202137a98dc6f507654c663c092c2a62f105426f51f786e22d423ccc8530f3147a68f491f1092247da98ac1fd0c0208ea168c0c105a10ed61f983b4a6270fcc37a83b4a62318dc0518292a61f1dcc346871085bb0fdc16e466185b21976330865d0bd517163c485c4a61b33ec1748ad89a3b496c986837307123472986d25b169e0dd45a0530b8086049a13fc1f7012209fa984c1fb057a085a983c6ab0cee144a40fc853103d08560238214a60b03d4017833909e24a2c3d3811c8f53214c3d44217807e085a981c72d0d491eae410880b0f5549863059260a603045c0bf52ff8c024b82251c5a9019e128a97ec77708011cf605780a90e7a016401352fb800a1f1a97cd2e10efe1dba96fc1ed25bd1b8e36e86e30edd4bde048827c8fdf22343f7523983f6010c10a5207a47217d42f89206a47341942f69066a3eb4bdc8fa85f324714bde2f685ef23ed4bd608584e2903b1e5c40e52f38822016c06c844aa5e347cc245922ea5df009c932830506c14bb615a92eb807e02f2974c09908e54b9e2d69267004e05840e852e5901a1f9644f87e4a5c7215c3dcc8950f714b8637886ef0bd54b7e06680ee842740c484a82491ecd02f60fd8212817302e400680bc847b07f411e52dd813211d2930c1fd24c14b6e8aa848122914b66319847508e2007c37b85eaa5af1bcc2c48738a5ab057429d524f8b5e036492752d3813211da968c6f709a2153a967c6330bd54b362d081e7259216e4965c81510bb217c42e52c983ce1012963c6ed02be0e7a962c3f30dfa4b0e329876e8b8316a42c685c0a58316ac1f986ff0edd4afe0228422a57b1a0c085830ca5770c9427c80f3023d4ae612492b7841a4ad603992b38f921e5e4478796a563196433452af866a0aac10852ad807a049a955c48723454aa607f803d254f065c09352a58dea1dba951c7810e654a8638384f70d2d4a7e0b9811ea53b07cc19a829f042121b643f886ca537064c07680b2a53303f48d05297866a4a563848696a5271b240a28360a52300540068082a51f199c332876ea51b13c407a811ea51717d419c8210a5131b240a2852ca50f103433680f509911e9e3e688730f4d4a1636c86df0edd4a0e0208422a50304e4359927f82a649f636a927b8f66217c44452798cae19a293bc65905b904c609b86b5069e1b543fd889f110104ae379854e811704c4007812a8113022c0058088a4eb06f40db852d0ede133431a85eaa4e716a42e240fd882603f21abc60104c20d5c02e823ea4e303ec09340fd8c6e028c23a40fb81fa03ec0e8526d8fde223443b524f8cc6128a16dc3f705b51cf60c3818f0152074407d924e8e771cec3a8873ca49f07f405a8027030e063c927517d840245f2411c5af09451e363c68822906f07ec10a47db881e49b2002c88d0fb5000600280010c4609f23c7c78f106d1fce3c787f28fab1f5444787f0a4df223c3ea526d8a1e109216bc3f705ad1f763ea888f0fb91f4e44687d2a4d707ec10b526990b61e7e43a879ea4cf04fc0a18026a4cb050409e8026a4c71bcc0b3854e81cf030417480e6a4c3018411f525f81fe0c3292ec07700f6009a92dc37f06d20df45aa525983fa0b4c146517d81fe19e4186516d82c6059c23b5169a2da45f48b4831f235145f6195831322f945b68b691870632476292bc1fd0036176c120516786a20e42106c1f3041940ee81d916724ae417418a9170a07740ec1958313064e411292bc319065e40f292ad02b064644428b5c413081e47048e7847f23c9459e8b3903ba2d60c7c19a903aa2d7413c18d916aa2cf411c8b3832323152b8e25a84b709522b8a929c37d06fe2422928c059249f01740e8524d80821092925c03d025d0a8e15182a905564062924c1e70801) (ReplayFast.packedGroup 6 0x2af499880af27254eee96a8d471a962ee41f883eb0aea0ee496a8d4718564dd499853b980aa08f29dbc0cf094a117407753b58eea15c43209333a66616e29d8c1a107414e1e300823ca5ab1e249d893990f1230ac5dc81d907724df455e82ef169e4dfc9c38069102a1e843de92d4a7631e249d893b383d649ca9d8cc2b07720fc41f593751a961ddc5dc81d9080620543de87a10afa30ac5a793af157a01a496ad2d501c14ebe0f685c4a75b195c067935b09494eae0b38550a753182c22453a7901622629d2c1710dfe15429d1c11302fd4e8621a84a50ec614ba9cfd397273b205442e85baa60b0ee40ed8573270140d63d08814855b079c3be8403101e1f8415642b18772096481a8c2b07ca321c17593991a8e4e2469781e70efa100c40787e1102a1e849828abd0972039415880c10c764d72982c1e926094e260f3877d0806205442e84b50b754c166158c8705d64e2403e8b4f072a02f4982539b819a0b6a9ccc58f26f14e5e3be8402a72b4b8c0c0538d819a4dc29c0c77d08064dde96585b8a6bf12d42da53598efa4dda81ad3811a8e2ee42b9938d26be4d6481a535f84b230ac9af864927270bac6435391806a4e3e04c80baa71b2d3c12c8c2b0e624d7c1ca838526b240a29c5c18125c616e29c4c0ef019e4d6469b84ab20614e1e2aa85bca70b07b42e15383807220da9c0cb4f26fa2af46158395070a0bbc891537f870a0bbc1fe537d83da49ca9bdc7b310294de60f585c2a6ef0e14924537585de0b9455e8ce126e7033414093718cb20b6a9b1c66305b54d6e2ff861ca28b4d2c8a25359857a4baa99ac8430a3d4cce389931f90e6215a982c385205109665a782590fb2351c6a5857107721ddc0ef8c2b070a100497bc81510ba4d323ecc1eb0b8909666a5877717724c1412c8d4725ee2d3a12cc1d918560ee40f68abd169e0bbc0348385080620443ec8258a60b2ee46a59305169d4c6625c8abca60b4bdc97fc5c51a8d4bde1dc877703b230ac1c28401102a21742ba934ca5df014402981d08f871e443e152d98cae129296ac1ab03014aee00a8080a57317cc9ac52a1886a14ba43cc6e910f14a7601c80bca537196416c529782161a0c187528b90e61c5a93ac1ff24e930de0fe93348e7b00f439e4b5587ea4bba470c1fd26c5210635988408cc30fdc33048a380564ae22dbc7790b6d22862f692a0913f17d494b413186f204c244ec3f326b514e62d185388de31bc498c489591c24cca449c3f7263d223e61b8b54911b07f497f488783e64c1243fc62525ed21e62d192d490eb00bc945485f8bea4a72429c0352535213e20992d8903300c495d420983e6082213ec1f704f9039e0f180e68b7316842dc422d83ea08b2114c1f5045108ae0fa822a844f07d4113420f83e6083a105c1f3041508460f9821085ff07e417f42fd83f20bf2263c40d098d10c620584308867102c21944c5881a131229dc5a30a75124e2d384928a6f168c29b47c190321f0240bc819102d201e40c88068f6b20643da41b390be06ca3dec85f0f7920ce42f88329017217c42747a190be1e823d9c85f0f65002640580088fa3202c3e847f590161fd23c8c8530f2120e64298838906321d4418482790ea209a3f1c8750fc520f6443883c8ff3221c3fc4843910e210a439c8951125212644a8848905322544144801912a20023fbc8950fed1f8644a87e090cb227c4324793913e1e4a423c89f108d20fe44f883e9057227c41547ff913e1ffa3fdc89f0ff521a64398878901321cc40447ed90fe1fb23f5c88f0fd5218e44688628f1722343c54835911a20d23a7c8a30e9d219e450874e90cb22743a745d590ca1752431c8630ba91f1643485d48f87219c2ea41b38f8606ca3e0c7c503651e4e3e081b280131e4c00447918f2200223c5c78b00114abe0f985ed255d4dbe022850b084914f62d1853c8a3b169428e451f8b4a147a290c5a50a4112562d3849489931034264536d8b4216da2d9c5a10b6516d62d085b482df16ac0b7534d83ce4d3299fc3f3267d04ae2d5812a8b8b16a42e2532383fa4c8a926c40f24994cb60ff932ca6370fcc98d421783f6085a964c77d259109fe312827ea5d3104c97452f58d064bd2969c41325a517060f585c0a5bb104c96e52bf881e4afa941c40f25054b462d592d0a4ef0fdc93b52638b12498a16cc3f705b10b7e1fb82de894f16bc253428d83fe0a32148c1ff05210a3e0ff828ea6a7104c9264423881e108a2a5c5ab0a9510862078420884b103c212441f881e107a239c41308e511c62098470a4bf080492f44a18b5e128224fc5af093d12962d784a486bf0fd41af436387ea0d8a1b2c3f506c90ede1f983b687630fcc1d843af87e60eba11fc1fd047d08ee0fe823a848307f4120429383fe0a4a92cc09b24b10c261008308861b080418644e3882a138a26ec41509b9112620884488a6316b4298452f8b5a14ba296c5ad0a590d761fa835c86c30fd41b0431184020c42185c20106150c3e100830e852b07fc14a444b8822112a223c411088d110e2088442888b10442224475882611d223bc41308ed138620a84e08a5316b4294452b8b5a14aa2a9c5ab0aa5153e2d5854e8a9b16ac2a645518b5615428b6c41322d916fe2d485be8b7b16a42de45c38b52170a993c41126a5136e20a84daa62307fc98845e98bd2)) (q (ReplayFast.packedGroup 6 0x44c405893d11a8e07ac9cc8d4b0782349c2478ce1283212342c180d91a8a34dc97484652291123e9cc8d4b03d6052489881e327861e7441487890b8615540cc858d1f7634ec35591570e1213e424753d1815202c40f19415282e454a3cdc297157a078c5dc879b05d2338432c94331a964f446a3878925620aec16d9435837249ca9e8d3890aea4f42a19c7810c924ac23cdcbb9029244c41e983bf1a96349c3cd8ce105024c4c0e093708f372af45dc814922620f4c6a581e327861e7c42d94331a8e1e0c32486690cae1e6c69b54338efa15cc2dc5431907e21542dd542382ca1bd40e883b3033e029405594230e6d4e663c19398a5cf0a04989426f81564b9a12cc26f02b60962a17c06502a550aea158c2a82c705840b18026a85b05a40e84259878e0962a15c385169d50a609b8152a84f15d41e99134905b2124416542582ca4c4aa11d26522f950860b08123033d507e2dd936502a9507606c9276a7e71ddc1e893f2a8371bd439c50358eee0f0481a541982ca2274246819f01fe4d42a0bc1490ae215646a58d450f02192496b54158efa274c4e88555031a06542dc92cd10b61e7c07293c3017e030c6708d3707ee16bc0e892651a39504e12e9238a8231b043b7540f88ca50363288492a8171be41d994098cfa1dbaa03c651059d5016021926aa80719bc431448d82ca1232982c6730d4d1e6e55e80c302922ee40eb80e50f361e743cf882b0f72204c9fe8d4b260a349c1df940108061d0c05c84930c92120c89b530583ae052406180e50f3e204c9fe8d4b0f3620ac98287430c9a194481a8ce1079e321c14093cb03824c4aa00c15b077e06029fec3d30eee100a9edc79f10b616d29e8cc8710ae1ee40eb814907a64f6c0c08d2702ae05741408d450dfe0ed29e1c0c105d203929c4c5750eea16e2246c28127961d741da42b182b6096637583a0829305249c481e9033a12341588149271207a412c84b509564f42158c149271207a49e182b1091b16fc6a342b182924e240f4825907724ff4643848d1a960f8c3c08d2727ea33841708271055a435415893ff8c5a0a3a9fac0cd27ea03ba246d3fd190e079c3be93c302920ee438093b50ae219041f486e70dd216e40b28d4510ae1544414846309194ff60a480af27114f0e0ce8148a71734dc69785830b1a35142398d3b08424e2a9c4c259157a4f0c9c453fb8eee4fe29c4c1490fb24e229fcc4030e264fde439880ea7e7078c1769034a7830d9c9f94827904e216a9c4c149157a351c9c482ed190e0f946a582e919c219643be81e504b20ee44e989d10ae216e4430881724920d9c68e822f27820b6436386c3050a17aa9fac26324ed4fce95887531a3a4f061178363038e49da9c4c3b904b24e249e053dd908614829eac0af190d4f1e0f2806b277f16ec9b28152a60b1bd49e34149a77e4fcc0a48d470f064df20a4c25927ba2ee40ed93f30292321c12c83b90efa15cc98285b905c221846708817019a49dc9ea9248a7e7052405c53c78926118c2328d450b024f1a9f8c15b27df06043dc88570b694d763e8882081d301ac07492690b7505269df878102922af49ae93eda6fa351a9c5c41908ca47aa9aed3bf0c921e0412c93bb17724efc1f085730efa349c0ad81d907724e2a0a4d3bf0c921e0412c93bb277e19243c0814905d24d729f5c6ed08ca14ea0a4d3bf0f0219249f58bb907c2349c0ad81d9077240d407287450f361e743cf87930f72204c0bd83fd02922d3a9f5c0c126b94fa6200937b02a54f9e9328362a7c7031c24a53bfa77e0fc29efc6ff0aa54f466978d3700fe4e4a9dfd3bf1a8e09649e893dd896a4f029e8cd4b277e351c5dc81db0aea4f741f5937319c21dd412c83b913a627442dc8861102e4bf41b386191a5e4f7c69b8657019e12949e881b71a3a4f8c3a986c30c0e19a49f2c6470bd54f8e1b1836104660c049f0c0ad014e009a9e8d3d10ea60d9c07780a724ba3474131830106bd4f7e5dc8d4b1a8e15d40ed87750b7221544158651018e124c24a846308ca10a46a28d410dfe05c42a98551099616729eecbb91a964efc6a385750eea076c12c83b9157a0fac25c85b927b2218467088170cb20a0497e93d505b14f6e0ad857503b64e529eac22f1a394efe1f887891772352c9df82590772274c4e883eb0eee07649ea8abd27b2338416192b0a7b30ba40609034a7af00f405a5035880640d407253d58f1207b49e8c2c327a14f4e30885eaa79b1be49e653d18cd21d7432986550bd602b405382b7279a497401393cf819603ba9e6c169060e0eda9e5c28105b54f263dd87b1029d4f1e0b88550a78b1c4c3dfc7bf11354f0e25b93c18c3234ba9dfc2590f124eec16183f0a77719a432b86191a6e12a46975393819e03ba96ac15f0dda0e82158d155256219a41508653051e435212cd39304b24b546a38c2b07720ac45dc83e5190e1df40f382eb273d0ac69c982590f020ac496a8d4718560ee40ed85730efa4e042dc825110c2205c924539384b21e0496a8d4713a6274425a84b9095634bc55e8d370b5e195c06784a5104619a421b845d0e621c7c322935501de4b4c0da81bb025619ec9474259a7264b546a381e71a961dd461583b90ae216e49c08861102e4bf41288258a7274eec96a8d471a9630ac1dc9392a77b0bac1778c87015e2af29c9c4b90ae2) (ReplayFast.packedGroup 6 0x191430c8611014a01dc208844925a6498c26b925d149e12d450940bf8fbe07a49fa94172732204c31d86451abe506ca0c80bf199e343c6d683bd05c209c406394070fce1f8415740bf895612d46828cb71af20b840f3807f01de02fc3a142cfa5ca0b3a6afc0970521204e3ef81e90f024fd4a0b93990cd21864308875d0ca6204c6af83e302ca4c6ca0d8735040219e414880210bd5357e6b68d65095e357aa0dc3e3284950666b684ab1ac9204e9cc87df03d21e049fa86192832505c40982e10cd2194c1cb828f04e20ef486790db25061224243819d228150666878cfb095e3412409cccf195e12bc65b47e383ce4e5a3efd39928311d0e13883bd055e1f7c3f187e510260b3c3a18402a833506425c84b50c322b62a0ccaf7096e18646c95417a7321e0432486690c32195c0578acf15ee12dc6c94acf895612e425a8acea82b059498d540b8cf21a9a402c15b0dda15741d0880503014f7693480e4a5cf059497353d5899614b29b1d36302d60c229e8c1c706c94d8e95e936306154f2631a8292a78b04440ea817ea77b1ba438953bba79206129bac80502fd3dc61918f70a6c71a042a75359806e020a98fc13d06b94c66418885aa5ff0bd4963500b81fe0c22744c1450a5d352e9b6931f0e21351e9a882dc9a8b1054209854c9a83493c988825a9a77005c0934d378d22045c805482fa7ba20ba697cb550bd5349e3de817e99c31544643c1c1104527463a9875513a11efe3df8180900b1ef44024c2b82b61bac9e2818097731efc3884b4f807a02ca55ec28305b5274e0e085508a3b08bc16c82d70ec614724e8c22f05ba14760e38362891b132c944425b81b24d8a0b0c65905b6056615d92b0829305246a3878902c24df455e414982c22af412d814903d22ee41e981591a95052612d8161157a05242468d4b02b22ee49de8c2b27ea338417093d482b31e0412d814902b20f3c1df8c871a4e19249ba93bb185512360b08abd07a64bfc5dc425b82c22af40a4851d177207a49de848d18564fd4670941704b514760ac8573169e12d4697934d10c2205c9ac8619185512360b08abd03ce1df40ac84ab096a34dc697934d019e2184077881727a2100212dc2e1190d05860a481611a6e195c17682e9190e338412d80d905b6351c3c482bb0cd105862568158829305244e989d1091a14740b0940b157a07a46a08d370b5e033c0578c8707a20ef46a58d270f020fcca11416182b2123428e85371a8e05244e989d11a7607a46a08d370b5e033c32b84a5096a34bc21c80a50156009c0b0819f1daa03ea6a0c48d02b2147429b84ab1a8d34ee0ac848d0a3a14dc98c8d468a6f07ac2df451d891a05642aa940b157a3a2497f8d4b273216242c88d471a8a34ec25a84ab03ce1df46978d37019e195c41184a508c6109c21a8d41097e4db442c88551086211c28e87470a6d4bfe1e893d49d13502c55e8149091a274c4e88e89019e4bfa744ce851d1207a407780a501560634977802703a204f41c88d1d222d4bfea058abd091a07a40ac8d3709564bfaa05c1590972351c3ec848ca7db0fcca0553d3806e4bbc013536ba5de020231fd31f26d912360a48bb9091a18fc9e98d4703da170c3c18d4b07a64daa9e9c63f177205249e98d4b0ae644d43c08149079e0efc6438d270c92506a9e9c63f17720524a13463f891a18fc3c093d327d950060e080eea7a718fc3c08bb902b212ac69b865727a6155499853d3879e4e0464353d180fe50aa31fc5551a962ee41e9848d266218fa9c5c7810b7912362468abd02b212e42568d471a6e1e2432b80b927031924334448d957a2ee40a48d4b07a612349b5c57d2269123612d8d47177207649fe88150f7a0f4c2aa8181030a05746a28b4f0afe4daa12dc4b902b30524246815903d245449de8c2b015e321c1708ce1019a49dc077822f04be096c68e9187054a4122999c1e727014b6e07f812c82b312340a48bb922a2056464383cf05c20bac6708c2b019a49dc1178261266505660a4848d02b245445dc89d313a202b405394330f021924670866905ca1d7432986550cae30ac8ad8d3708ea186469784230bd61a7c33c8d3b083246ec8f583bf08ca349c6a2817107650f6e96d913c82b32ee424681491a964e2c0ac8c8707b619048eb82e119c24f06066865905b64746316864a82b32ee46a583d3091a056431fd3af1a8d05665dc8d4b0eee05242be91d5052e4e2c0ec89d313a216c42dc859d0b32215c27285330f7206040c2940102ae056469393750dfe30ac1da82b505760a1c82a91d7005e18fc30882110bd61f1c33584d1106a13248e8538b82920f4c8984039807249aa999cd1d230d4c4e21c84a482fb044c0be51578b7249a49e14fbb9092215a748c4031053060433ec7bd1029123e06180e4891b2af40a489d313a2123464382ed1d223a3c89883cf07a20ef45dc8d4b1a4e059437a93132636025c24782910cb21e04958876f0cfa17f49aa479ba6ba106a247c62d042e45541559030891b2af40f1814913a627443cd848d277a0ba46158ce12866352c05880a91052349c1e0848f1a8e07ac3c485c32562160c323861925a6493c9c5482982ca0a041da86f90dfa4f4a247d4331a961ddca0b85b910c2205c0a491d525fa06349e0863b0576123c37386eb076a349a247d417266512360a489d313a2))) (q (q (ReplayFast.packedGroup 6 0x388c4128e33023213b4336820f0f9a21a494054c787e60fa405783ea9bd7012475282471dda00cc196820f0f9a21a4a638deaa96313bc78f4deb809200cc123832d041e1f2c3f68dea80e303c40384deb8092091ca5880dd0092177c33c8deb1d3e39fc164829905e1531e27c94b10cd64a0634a86cd29c13a967768e1b1d4a4a02047c339041e1f1c41a80f5011e19b42d284c6a95f209479a5281a502389a94ad4891d994a06a4c882500663cd46ee8f1f011f0ce4047820e9dfb0fcc1fa94891d3d37567498dd5011d3a96024824504860fd41c68e82811f19b427880f5081a01240fa87c70f9e1f3441a87a910d2131c264928d023a1a5434b86b302721ba42b4815d03aa1dcc36a92811112012c40581b30f16023c29d4e5f89e219b494a4e4785e6531270dc3f307ea402a6fec22504f6218a6fcc20f1beb09141238e82966b0dd41c48b349bd70fcc1fb94c09bc7122c79e4ae384da1872443c4ed0d2920761f983f70c5a53023f0c2a7054239a23ccc2e10fc1046619783391c19012672f83f507ee2b8c98a825d04c653940248eed023200cc0168de682330fd41fb86010482005c005931504ba046471c92a707f2390208cc3f507ee18041208017001604641938315298e4a9c75241198bee0fd41fb93150486083c3e7881f07ea0fdc98a82631bfa52bc77e83f507ee180412080170016539c20d4049823253940248eec80e303d46f1404987ea0fdc98a82630c02090400b80150092002c121881d1c4e00cc2fb832d041e1f3c3d48799110e37d408e812101e603d40b98de300e237aa6fac14b1bf9378e1f983f529320c4433c8f24910f17dc1968dfd0832515a038c07101ba02d240ec3f507ee4c5412e8e4c823353941fa83f70c02090400a804900164c54121826304ba52bc6fa81190be6221c7238de71c061144016814b09f2534440e841a910f221c6fe814b1c4d221e2f98033065e083c3e787990f52221c06e80711bc613e408e80f301ea37aca4c8dfa910f17cc019832f041e1f3c3cc87a91bfa01d422880b51c3605cc27c8120823339146f78e150bea0cbc015814b041e1f3c3d4879900e2037405b80b5052e05cc44381191dce03cca4c8ea89beb539477683f507ee18041208017002a012400593150486098c12e94af29ce17cc6fa802d1dfa106c039882101ba1f4405b80b5052e065c1068e4107f238e26fac5f31bce37d41978033041e1f3c40f841b089e37e2039c02d083620740394efd88a23bf2a73c4e5025953961fa83f7262a098476254e3952a0ba463154e187ea3472a6fc5d70c9553761748bf2a9b7066c09454d9827250e4a6bd27b029d535631592dca9a71cac351546da8da3072a68c04d00e9515e017814b04aa515aa67c5df0d49533633b81010a0e4c5aa65c3231d5153263cd820ea98f0fcc1fa83f706160c242ec8017048153161f983f51df2522475454c3825e0f9435454c1812e0a52a5fc19d058952f61f983f7297718dc0518294a9731ea408f4ae395c6397aa5bc00f084952d63c587c7041d2b8e1fa83f7296a2b8c21154b587ea0fdc30c9314904b0fcc1fa94888f1f1e3c41254b386ea298aa58c3f307ea0c2a571c00b0c0209023c8c7910f9d2b3e5678ae31aee12b456b54af87ea0fdca56c60b00c20902a2cc14b28b152ae00a8240a95318ac96954a78106529600a80b4a94719f40bf54a180ae1122a4fc731033a0fb2a4ec6770d45526e284924ca9330fcc1fa949782161a0c18854958076108a436c86d0c85524e29f859aa9230fcc1fb947a992b0dcc64a53ff87e60fdc9ff548f86ea0dcc08e948da6ae1a52a45c19707cd522633c830aa90f0b0410b5485877e34a2a41c1992495520639586aaa8ff19dca3ec72b0d512eee5d883c1177551ee04b828c8f4f00bc08e87a7041d51e62ff8448a8ef1d643b386e4a8eb21a43e6547387e60fd4184800f106d51c601d845f084551be39683e8a8db0dc41b98b08a8d70f3497e54698dd62192a33c3cd078234825d9cbb31a620f1c690535da6ba0832a32c1ff03fa0b62a04c6812811518e37587129fa33f448d4833920912af6013935115795186017820883af075c0c053858f124e12a2fc63b0cd151760df8552a81b031ca06545b8d6604e42905459805609542fa832f28af01d4959d2b3041d51560b886ff0a9d352e3ba8d4aa8a71e1c37254518192032c013544f8b1a51363c39378a897056c375839ea893156423284ab242d123e0f284b3091d511e2ba81808a3f04e4359851ea88b1f443e254438aea30ae1e38c2aa883499c29746cf8d6a0de4367543f83b605742ae9395a72a4db2402c1db100904261bc8108869f0de409b86b5069d50f60a28530a87707840a954398d661b42084c137284d0416084810503a12fb62b885730ab22fb2a1bc4cb0a5150ae2658516a85315c42b9856b17c5509e3bc93bf83c24efaa12c00b002a02eaa0cc1df2831508e0f5858d0b7d50661e6877706fa100257bd41915ee12ac5725419897212b46d654178eee1ba42b293f8a7eb0fcc0b281d0a72f160c2e1531381ae195c98952e582ca0ed296ac6f90dfa17aa6b6c06b2851359633180d90949204e1de827125a91f8613883bd0dda057c9cb83a10fbf20044074743812e0abe3168290817f4e643c087df03d202fc2d78657019e19a407784a51046) (ReplayFast.packedGroup 6 0x1a841c842f987e651ba10fc21f1dd90ac600e80b684ef17d4337820f05f608a63f787c6811f023c3e3820f0b96171c17d87d50451023e3e987ef011d087e4378e4d00e23abc10f827709ea389a13bc21f1c4e3ca427c832104ee17dc01982b1041e1f1c0028f35033a01240fa83f30e5e0fb414b8e95059221fca5894931e0d0ac602482451bfa3a7a13cc1d91d2109de1108e74843f088410f8e07044239ac190827707ee336c64082e11cd109de1108e6b01e60c842fb80330772012414b82c3042239f43e387cf0f9a1fbc3d48869023e122c73c82751bfa39fa13ac66f05f60bf434b869506820d1415887050daa22144014221856e524210fc21f05f2382c75b83391d0201241fb82c919b5087e17c82791a9a0ee410f82f91a9a17dc01984091c820a6474f421f81e617dc0198409009207d41f983f70cde0bdc43a820f052e339c10f8221043633b413a82770f850bde33780f30f8e1f3c3e687ef0f5221a417d82fd1032047434b869506820d141cd81d50afa1dcc0c086d5110a1eea13ccd4d0bee00cc2048e4704f20a64704427999ce01241f983f7193a31b417b82790445353619183211c650be617c8d4d1bfa11fc7164d4d812201241fb84811c360c840798e4919ce336c111c5f7006610240fa821b044652d2673c3f307ea0fdc6a68ce704e2323a70dc3f306223ad217cc2f90bee00cc2048ead1c3a0c8470d8f0d0542390270dc3f306210be670d8e231c5e3ad42fb803306420be410882991d390be620482f89c9317dc01984091c8f0a5c7204e238e5a0b0c69c4e1b8542391c7058e1b0f8e20d42458e2d033a1cbc2cd85330a7e388c68bc0f91a2d386e2fb803307ea084410683150486386c7064e47854217dc01984091bfa38dc1908e4184220be617c87c69c6f122c7594e1b8dc20e3a6fec3f3033a1cbc1f54d178ce21322437c86f1da90be602481f507e60fd41fb8d171a46336c17c8dfc9c07012410782451d0937ee02481f507e60fdc11282230f8a1e2c30f808d0529378e1f98d6798f60efc5c6486f9c9a01c44378eec9a7318ac3254d2185923a52684c049041e08441228297053e52447344ae385923822437c3f310de3424705831b1a460e645714d098bee00cc1f981bb03860fdc1998d2319b60ef41df83c1042232045da8d3d0f9e067c057858f0f52207c55d8d390242106c17481e309721df4074486f9d5e21bc57184ef09f213d46908d0909023cba690c81d1cfe39cca3f8e789a1339d4a5e8f0695c7381c43dd4bd103a38742408e2e90df0c6c1cc83f307ea345402483f719ae0d041648e8307e60fd468a804907ee335c10d8c1f0722106430d8d209073205c445476d85fa1a4e3fa87c48cd718ec16245d187e60fd468a83bf175d0c4639682c307d103c60f19034811f08a42e882fa80e301c404783112932392c72283f307ea0fdc184900b061603c400e8e030cd6177c33c82951caa38dc349876d07d60fa40ce82c3107239443838e528edb392c7228e0309de1d841f9876d0eb20fdc380883907ce06749318e510a321ccca548e490a6a359c6848271197520e614b82c31ca6188c41c886f0c8520e62778839099214cc24092d31c911a4e1f985df07ee0a5471b8e551c96391470184ef0092390419b8693059238e2349c3f307ee336c66b851907820efc6718591173d0c46412947306224c2476e8e9f07f2099c7664311a612386c412831107ea0fcc18585df07ee0c2400e829515c6378c33580f10c76023ca4c87610eb21cd43498e6f1ce621ec73646938662012431186930e123b446fd82c91d0937ee27c803106620fd41fb948f19a91a4e02481f507ea0fdc6718d1f13ae08941ba886310ee1a4a6f1c63b00921d843ac83f71c0e4c2439a8e111c120cac6fa4ae3a8e6386c57182671c192b8e1f983f506120c2c2ef83f7003a0a540789473062218ec412808f293201243b0875915c639bc98487351da2378c7454df58e120b246714ae38c7601243b0875907ee4c2439a8ae31d263b4c7398de385920cdc3848ce295c718ec3b087590e6a21ec1338eba90f713e401883f3066e1c2472f8d2910f60efca5c4311a90e0c445718eca9bab0ad4a484ae3a6123b6c1fc8e9c8623099ca3941198fa608aa047c071011e17cc2f68e45290e3bd2047c07107e60fd472385ef29123954a438f3e80e30bcc03885f70bea5312038ce1b1dda04647138049011e1b34571831100e2091477e431187e60fd41998309104a003c00e8ea51dba02dc161819d1bc63cfa038d499296201c401983f307ea083c3e787a9023e05cc75283110cf23cd2571c03329320fcc1fa84f906722b8c10787cf0f9a1ea443486950cd60c44078929f1d492b8e19c84f9006601240fa8245048e2b8c14b8dd510e92b8e05c8e9302e619b4a46928c811f526404784ef09f22094792408f806652641fa808f1bea2b8c19c820f0f9e1ea46fd8173251a34747615281802a02da6fdc3f307ea3a941844ae39bea00cc101804904320fcc1fa80711bf6083c3e787a9103e047c20d8173089a3a9418885d915c63c4e01a94a69d4b003c00e80b49bf70fcc1fa832d252937d66fa8048811f023ca574deb8492083a047c3f5071e0ce41b380332932090c135820f011e1f3c6fd881f0836115478941199dda00cc70d949900923a941b382471bd6)) (q (ReplayFast.packedGroup 6 0x475c14e90f48e7b07f439e476d881a1db2701c4f11ca50d0e33883429a1334247014abda8ca2af2a0fc1e1283d03a60ee80e896ab17945aa4e5f866e397a13bc32304ed2b8e3b98ae2a8af0cb4a2b544783b6511a6b6c1dd1ad94f660f193d89a6f15ec69b53c789764f1aa18c1db286121ee1f9887aa81f031ca0753eb82be4faa9e1c1e327854dfe0ee937e8b6f16842db544b8282524a9fec3c728954b9e1f092e6a72f07ac9cb538983b24ff243fc1db271107de0fb887e90eb07cc43a52498efa49223a1c2bb0e8553e606792d8a4c716ac93154f7937e273425789baa9eb53d44ff83bf127553d61e083d3124153ce152829921e953c617082e5127d53be10081ff29db0fa41f894eb82ca0edaa74c53f08ed539e07d812e9d131b2474454e58bf617f43b754b78b0e52da1a6c6b5069953861ef82811a2953262c18536a98b025ca5ec09305b552e62dc9319092952de26594b582ce153a7f6cf4308a63fb2a58c7630eba1a1499d4f8b9f16115422991e69f173e2c2278f88a95f09ac04454a78c06111aa4fc05b03a1524e1198362a91f523c7e3831b1f4d523e199831d208552360f480cb03a151fe13493829bd3012412482451bd151cea04830ea8df16bc06781d0a87b077c0a754318aba4db247fc8fd11fe17aaa03c1d903c6077c52c53f9a7f2122c24091cca7f346fc24191b8a75316842d28dc8a6bf0eec1df8bb6a6af196c2f552f78eba208a966c77d25994bd6050854508ed4ace04b8292a54b1d543ae8732a53f076c0bf52958ef250e2720c5ad0b563cb427e8e40a06b19bc17d4f3f8ef20784a18851e9e7b0aec05b4f25a5d23c2278ec6790d493c3615982da9e0f20fc4404efd8ef250fa776c1f310ea4bec43f4b4f832e2d3a437c7ef03f2218c17e861f10dd1e96a3a820e8f2f1e5c3d24edd8332165276dc25f26453b4e2ef864a9d9b00cca644ecb8e5a3b2a75ec19724953a8e7518315064e3a9a751cebd06363a8a765c19707e13b0e1be8eb7829e4dec200476d81f219c43b64eb58486085226dc4ff09b53ace00e812e9d5b007409348a38096228a750c19b1d3f03fc0934e55892239522cbc19b0b5216ac28685969d3b1ad44324e938c5a0a4a748c62510c53a060f3877d25ee101273fc72f0d5139f62d685af1cc24c9c7804e7980aa021a739c5351a2d39b607f830e84cb09949c143458bee0d12735c5ab0b5e4ba272ac04f0bf210ca729c66d1c3a4a32728c1e10ef24db4725d3390da9392609c81e10eea4d9c9b64e47833a1cd2720d4b709b938de95994d08b2f1cbc2cb4e338cf20c3a717d3f70e1d38b61d183e89c4716b42d58dfc9c430d941c84e1da6ae1a5a70dc0c7280d0b3e0638651059d38462d485ad0b5e384457884ab15bd384625c85a90b5a16bc2568da09c1b0f9439c4e0b83ce1df4374855b079a51ac704d3f70e21381e395850d0d55136e33b84da9bfb105497a4df98672083a6f0c62b08e135363ba87169a33204444286d49a2b1bfc0b883b499db0b0c05c4ce78eee1ba49fc4c9d8ae21b4499c936c975f01849d44ae38b4215b434585b726721b4243dc781254921be1cb8292903f187432b86e29033180420448058bfe111a401c6f30a951fb631682b90c951f5e31584748f8718dc23b47c184520bf2382c59302ce167234cc5930b3a17460b3855288130d4411f438f8d9250f21a2c03304210d0e07c831b05fa08a410842f784560bc43f687d684eb00f40978223803a02ea10fc243071905de122820c82eb083c116926f0f9103167268071043e3bb413a80c51d5e05d418d83211c2105d676a8eaf00920fd40ba83411d8a1b841c8417587e606ec0e183f502e903163e180c51d5d05d62e88d15033e16441e08d1e818b17dc01984e500920fcc1fb82f71c663b746f080f31a121f3c3d4881f023e106c0b9817902ee05d42e88f3d06860efc66b83d3044634a4062858b0f823494430935e85ef01241f983f705ee384443d8e0707322b8c66b42f78cde17dc019804907ea03cc17b8e030f8e1f343f7886905f61a541a086cd07223aea17bc0f30cde17dc0198d090f8e1f3c3e687ef0f5221a417e8819078e1a5a13aceed043e39340388345071e1f0c1dc85f70066139402483f3044221bc3e787a90d3210242aa819d07d6162c2c28eaf04ea39f471782f71e7d09d602484870e0a0d0470682751d991c1602483f307ea0fdc68a8baf19aa346c68c933305922012204c76107e61d64204873307d605cc382811e8d331f0c43787cd10d21f3c3d485f700660fcc1fa82c31c4e0f9c1f481730e02047c0798eb71d4234743668698871f0fcc4018dfd06220e3a401c8031bfa38b4204847f1c463872401c22110063aba437c5f7006637e40244803806601247628341048e03cc024808f0092348473a43459c9a3bb410f8071068a0b0c17c87d50a351f8641c86d08fab0b0c1f9949e868b0d1471784871c410d161a287c309ca3abc3ea8f3f090e3c723eacf2f04420ee42fb8033009209d43f0821084eb03cc3e387cf0f9a1fbc3d4886910320bdc13a47c39a9a382c19c8eb6868b37f41a2838f871e38bc1908eb4871f10241908e36868b17dc019838f0f9e1ea420483450e0b03cc71b8eb4881338b42458e2e871f0fcc1fa8211041e0a5c12183e90d420e3a1a2c4e507e60fd408f817307d6) (q (ReplayFast.packedGroup 6 0x1da4a73562189a252d241fc83f0a413ade0ef8eb6ac3f25944b085eaac3b045434793daac371054208897d071e25a275bc11107963adab0cc8290801585e268854aac2b216444295feac274eac6665611899a583e29685290286111ab06c415082214a264ac3891929582e0a283652512582610084150d0617aab03c8e311ca17aab02c987131217aa4bac97312ea17aab01c983130a17aab00c97712f217aaaffc37520c557f601a8086abf71a7c39b55f986060ecaafbc337210557d61929042a6cf07840899367266d54861be95209e7f04e479f943909e2548a41fc6b3107e220436a55f39d123002a86c1ff03fa54323a0c2f30d091b5e33b86a68da71b5c3a086d2abe31acc36a55ef899a14a2af6c4cd251157ae1728c6cab334ebcacc55e995420ba463a559198d20ba454c554fab222a7a882d1052a9d578e3ba95e2aba30f04375868b0e2156862d895a105ca5742af3c2ed154d4dde0f383cb26ed57969d78d0eabc715c42d94cc18d1e330254dca9b095e2a62af0c85910ae221443986d10e8e4c3aaefc37d029141be17292cb180532e66588cb90c9a33440ef877d0b76215441593e3085233242138859110a334c1c48e8920dd57766838d1119c6576e1e49530abb3576417082eb1835576663b82e5180d575e86082c92205575625a84ab1af520b69f5882d281d574e63f940f190549f62a981bf0a6133c667c84ab19e144161539104a213442493e55d198d612bc63955cf99e633ecaa38cd8892b031c09dc13b0929573609c93e8ab971a440a45105a20a0a6483c55c99a0a12a467d4b3985c212ac59c55c7895612d45ab55c5801600540f480baab870b841758c16ab830a6483a463f895652e21ebc3d70c7e341467d837d2a7156fe0f087750ae256f69b68861102e56ee1e8838925f956e66c984a91b59561e44288732b0d18fe346863eab6f0b8459e55b5a8320522a93c3892a4d561e34695868d6f0bac1708b06892b10a435b8494ab670bac1708c18ab630bac1708c0ea2130a641539108ab5f0f3496555ad980a0b9463a55abab422feaad4c5650ae2332aad1d5a3096a12a465a55a787120dfc58e55a587a62e62ad1ccad0956329aad0c2e518d147c623e848725ba47c2acfc68d0d163202acccc0305ca31ca9dcd3b905ca5662acecb0505ca2c6aacdcbfd095e2fea64ec7730ae207846a58747193918fe3b9863ea773300c2558bfca6d34ee49b4463f8ae2078431f559998d612ac639556b8ee61a2cab5559785c22ac252fc2e114bd4eae2c493aaab2b0ba463b559385d22c6aac8c2e918e5563e419848328194f6ea6b86d0873b1de42dd43498ff60d2206dc01d002e036a1a4c7ff06920b241ce40e3a7b6038aac6c1dd10ff044443f558b8cb25376a6e958b05d60b94549558ba9ba29f41708a7ea9bb0bbc17694dc9a9b05141b2487f87b221fa31fc63f1a99544eac4951317195626088811319014b8e971936cab0f1c3c3a386d0ab0b04440a75583990a1a3466855818eea15b49b6482f8f3e038a24ac82f092955fe2ba83d3259555f608785188a4304e4290557b837e0d92abcc137069955de2a8854b02d64c5aabac3c92a354dde2b99376aae71df49bbd3772491148621486b30a4155c663c83cb171d55be1e5951aaadb04440aa556b8aee1c5a9dfc77d277d4a2e945880eaad31ad409b927eaacf482c22891f2a4f71de40a9927b0da149a60a2836290e300cc107411982321f1a436c017010521ae34586d68f9721b43e5400190d621c400287d1000208328cdd26901c51f068c78f7b08a2466a0d1c15d0f7e4ef20d0d1ff08a248420c2c66f0f81060e42393ea82ab060c0d0818482a305540d18150a687045c9a15565835205fa43fc57510fe4b8c0c25563a64e4bcc16b5561aaa2018433194a6aabf0a7480d555b82d24972a59d55b296655761bc8383156d556e564814906da29b2aacc05d047d4fa60ef93e8816702540595557813202daaaac0352a5d554e25f8f3ea0e33d2483a845520c141960b883b6a0bf417c838906508fe4212aa8c0610479545ea8b8f48a4fb420414e90249adb1ad493e8d6caa9f41e414e9022aa9b077caa5cd190801552692284812401551e34781152011551635a8ae2aa87078435a81370ef216ec42c95418f621ff4442834d029e0c94368553f822a1a3c19e553d8ee61a34368553b801a0054043553783ce54daa9cc1df2a6f12bca8c553580aa014c1b255338ef207842dd55318956549aa8bc24d202902ce0c580b28fbb00f4a8b422b8fba08aaa97c095031602eaa96cf4920c21144834552b871232baa94c375163d209e41385baaa4f077ca8c55258336022a725c1e71c95548e9b385baaa4316ec08a9366aa3f053ca8ec1a902f5546e0f39518a5974d349659248aa331df49ce924899833204660868d197d545e0cb8127003a02ca9ddc1d5277554560ce80b89c97392c2dd5513822a2e52837cc9720c71ad436a505fa0de418c241905ea0df1204245906eaa23117402b8804aa1f4ce42dd550d819a0b5aa80d501194b0f341dd8ca4aa1705241be8b2eaa130334a83c1e901dd541604b80b684eb066413a5503876a4b940b680baaa0332241e08c7aa9ff00d405b54fd980e0f345fa54fb80ae111a05ec0430179524e0799034a1eb027c1484e539ca60aa414d91049ca7) (ReplayFast.packedGroup 6 0x244c2ae8afd0dd2164434f8737077212acad3951a8dd31de42d08b310c322c8c25785bb10aa20ac9f1842708522ca426694b7071e2cac58f86e91d39157632b8b2503ce1de447188e526761d742ae96491661244e32b8b25165a079c5978b1b0eba2c9c489896d166215ac25585b710aa20aca06940f08c64eac595496d83ce15b42db8861102e569ca358b1c92272c9c596877915fa4cdc43088172b4e2c741e592488abb569cabf40bf8cb21d743aa855d130e262466795ad2676244c5cd896d12ea02fc2c8869f0e6e0ee44bed5df2a3525d632b8cb70292334c1e6837d2a721864657496d92262e6c32b8cb7199e1df40f08c750eba32fc4b680bf0b762154415940d281e118cb09496d8efa0784669856d26da218440b95b4922731d432b8cb7199e1df40f0898713124cec3ae891319a625b42b984ab26da2154415940d281e118cb0b8ccc92db333c65f877d02920df49a04969836e14b2489cccf2bbe55fa2aec75d0eaa2e3c2ae8983130a195c3bd838903be4cec65a8913173225b42c8869f0e6e0ee41f1840119422054406880b0ffe14f466584d124c514f6232815f0dda4b1c4b4853c92db244c5cc8cbd1306261499d81df07121dec642868f022a53646628b9712da19dc944961d192525b632b8cb51996119465e855f0ca611c47fb81992451244e1c4877b122632124b4c4bd05e652c2489c1df0796100440a87bd0222547475b455d8aba2e3c32c95a70ca619544b68975197225f4489869f2c3e550c4b449758cae1de40f0865912ea25f4a8d839d10b22154442882b12261a1c33b86d124c61ad45ca49138772195c32987552692244c64dcd5f283525f632b8659277125d632a86530ef20784b00961f2c3a25a24b6cb8f0aba569c32a86570ca619643ae875512fa164464d869f2c3e25d41dc83bb2c6a1ce44b5896d26a9326e2c88c9c92fb2e3c2ae95a70cae19644be8c9b0cee498ca9383b92c6a4ee4489c1e1073a215441589132ba6318a64dcb8f0aba195c3bc81e10cb21d743aa8cc3077258d49a487370aaa4db442a882b1226318c63f84ab2ba5244eb1d83bb193e244c64d4cc38cae1964a93497d8caa194c3bc81e10ed61d743b487632c02587c347811529b225f499d8c37040235344bd497d882a10441c7897c991b22143694b9789aa498a5cacc65191a3244489c4ab281d15763bc8b8f0ed61d743b487550ec6569c2ae8b9519720ee4489869f251e1cd2489c6550ca6587c4898b9699731de492492cb102215544428c9d0d0e1a7c36886b512d132763b5875d0ed21d8c94792a4972f1954329961f12d24cec09b8eb712212e563bc81e10eba1d54a898b95077255c409b86b5029e4f6c3d8868710b21cdc2aa936c8abb569c5c78659193a15745c8cb971722359a5cbc3b90caa194c3ae90f52c3e2e5c489c3cb1225157632a86570ca61d743aa92cb0aaa15741f387370d3e25d22aed2491022210c96586550cae194c2ae8975aa6225d25cbc76b0eba1da43b1933b186e07fc100962e8abb1d743b1869f06061a1425e84d1099a147c661855d172d327632c95a70caa194c3ae808b2a262e541dc8c9d21ea5804353961f0d1e402264ecb9119022e349a28c7a97230f2c1dd8b90972b544c0f09249102220543d888850f7a053c0d4817b172a58e45c64b8f971e3344642941910222214ac183890da52e3ead38b8f1972327432c83910cae3324aec8c972c8a418a664c75d29de0fa4a8092cb0aaa156cb1f8cc92c9b07ec10085e712c256a6352903aa9df194c32c875d02ca56a496585550ab6357c97294ef2c7e33263ae8cc9267556a61dc8d5f076933269658cc90aaa58825c7ccb90ef22e3c64b8c89173a04dc75b4b8f8ef255fc5c78b8d0d6a1f82664d5a9259532e632c86571992576463b86192c8a32e2664ccc90cae1964b2695012a4f549c9dcd64527715936329875d02ca58d41dc94ef259615542ad8d5f2c7e0edc181933aabdb0d841af81410479332664e86550ca61de4b268c89173a263475b81392bda3322b26c7792afe244c4888b8d26761f8435995ed172d43d618183b121ea0eca64ecc9d192a0e443558cc12365592e04595131fad32960b68290993b1964ad38cc12c9632946448c9d077258d4a804ca58eba194cb258cc10d56569c32a8ca507720fa40b28c9d131a0c0c6af83b6994b58d465291e0ac973304355808b2a264022b24c573095616e442a882b281e503459584632c2f1614b0b5647838e03bab22c6192b4525a64b489672675590e2558c7eac831d743b183032c5f58bc1b2563f882a104c2a58980931b262c4c685ea8fc30e24a0c868d0fc1418e0f0839d2672418ab1ed59314b94d061e59340abf71644afd563b8776319ab1cc68f0da558d6329875d02ca4b941d981ff05220c0cb1a4b8b85d22e2a831c77920c558de266852cac6b008499d53758ee64dd2b19c24104d94dd60ed9374ac63044c20c8fe88edb07e43b6562f837e0edab16c69f0e65567e08993da9983567c6608c88ac3b04dc35a961cac5707f4100835eabc318c46af5589a6721b4a9bac3d926e95596ab2814ea6eb15d43468867abc24db2424c84910cd4d9e9fe83c702b64dd29a0c1e12b124d9c2b7933703524d02b14c4352bdd4d5e32f9356ac4f19e437256258ee61a2c36856238026008405d54e78ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0b786590a4256dc32b8b390ca626525d1c2e1166d2e7e0da9400971f50941204ab5ac12145a52fcbdb09522f3a4cac217132926761c8825f071e0514b048364932b41d414c8d5f220525f6a7990550536408a290d3af0a4105be05f82e102dd219e0f0838310cd21fe3b9857126d9202e1c4891687af16349c2416f8a42196405f816f2bca0f5c29ec3c902910f5e32b8d05095625f20b7c3d70cae148432c80bf0eba1d540b7877b03be0e2443f899d0802265440a880d14e6202c3ff89a71a0626a45d4933b0b222fcc34f8d0d0e6e14f41f18cee933b0f245cf86e919bd26561c481df0ef61004408880d0ff21ffc4ca86e91a16337c44287f90f6202fc08a8b8f0d1e54fc0a78ce90da20a640d48747074233bc1f19634932b194c32b80bf17462ea45d293851abe16042388ba708ca2e7c08a953f01160a647d8487f82de194c05f8a5f133a0ee41e483bd156a21fc64d8994956b1d743aa95fb173d26761c486570eba4b2ca98855913362e8c4ce8d0117e64cea52fc0bf02de195c52f83c9077a2ad24cac99513264cea55ac65714be0ee45cf8ab519b6077c3bd856b2c2a4db255accd52c6a335a52fc389259654c42b58cfe8dd3163c9c2416f817e07543bd8389079e100440a87bd14be1ba453989a7135205bc99d4a738b164e120b7c3cf0ca6195c3ae8a730aaa159c68684d102de32e2374d3af07121dec3748d0a94bf0e2405f83cf122f15cc965487f922a245c99d43d78ca6195c2908659017e297cad98d1307a221fc5d586190c96572432083d71a1e4e140ce91d687af190432b83d7029121fe68981df2bca195c68284ab10fd297e32986570a42196405f8a5f0c962ad4aec8d07175a186467e84a9198634449c28d5f033a394a661c3890cae16c4aee4ab594be148432c80bf0ee62ad40ef83d12b76203c4398cc3275e1d745d489a71352190499d8bf31a1a33162b293bc998702fc1e885210cb24ebc68586412ad52ad6adf80be955b15c49654a5f8a42196452f93af15592abe1c48912955b075405f8d11079e56ec40a87bd0afa29ceab68cde94bf196432b80bf14be341c1c483cf2a61297e3bc81d5017e15d4ade45218cb202fc29088b385da297a290c65914e6148243fc87f0291148605f82e1017e195432b8cc30ec62abc45988b12676077c55a95bb101e21cc408884307a22aa4a6e86190c82579cab58521155658445564aaf85da02fa539c0bf05da331405f86591986195c5548a732b2e2a941c495da94e70e240ef877b116222cc99d8aa50792100440a87bd155e4e645394aaf822255b40bd85550ace15e40ab8aaf25a22aaa662c2e1017d330e17082ed1565330653a8abb2c622ae265ec13306c932ee25593b490cf1a343bc8866997311d42a54cb3a6d20d92650c57525c6511a374c3cf022615e43744c9fa9ae1b520a3c053028d327614e901c98df0fc41d94bf38b0e58825c8c37920c52e3e09b86b52a8105fe2aa8518817f02fc30b817e96571d8ca259293028a529c4c4d6090a6105fe0bf958b0cb256624a0d3af180505fe32c8c9d02fe567432a86570ca61964326876303c22e444a095ab2c222e3c4c4806f070a04e49df498997e62ff43be8bfe82ff1964ace8c9d0caa194c05f86590eaa1d8c0bf894118de26241b98b2a93131964ad586571722262464f82e503c22fd45fb877d026e54820bfcc9d02fd15be83a8245218105fe1b381e10cae194c32c8989172256ac64f82e50b622fd42b7817f2a3257641dd8d5f28362fe264fcbf318c601bc08a877d283d327630a80be99231cb43544c6fac4e57b25ffc4af085216ec98c93e2973312ec54d4b958032111a5c8d5a12b352e3e60082e518dd04ee06384af02752e2e0ec83cb08012cae63282e517ed257e0fe81fb04d925064a085eb29e225724a0c95f05ca2502593c4d50d0915be5bd8bf30ade0f2c83745c184a63d520bfc56d2b5d02fe0bf80bf0cb24ebcb1e4563822205220bfc65902fe02fc9d795e882ff02fc3aa817f0b820e2405f93af0ac525d6254940e8ac7196405f817f2732538c4c2897503be1deca358577079a1f84407874710e64c3a0bfc0bf02fe569c9d78562953b1dec41f496d82220f2c37445638cb225b42b14a71836e17124b6c75512da26362c585bc92db19644ba94e302220f4c3b9857d0dd1244e35981df0ef60f4c68c92fc9093169c9f586ed10911ba60ea86e90801158e5c58a7082ff02fc32c898d2a26022cad3896d017e195c329817f0722158c9c285550b0211c47e78a9d0ef6244c63f846519052a7665984651975158e0bf839103aa544c04595a70caa194c32c89850ef62a74a71868f0796244cb25855d1f9615542b1867707ce51546484a9d8d4e587c347964a82ff569c4b680bf0cb205fc0ea9513270a15542c08a9d0ef62e444898401190620540ae8d26953b32ec3bd8b9102ba528c200417f83aa544c32c89850ef62e442008811102a1ec43de814f035215e40bf496d8caa194c32c875d12d926365c593af14e12626af58bfe930b31b41748a9c92eb5654551496dab4e0fc404595130d5633047f18fd72a020e4487a961f079a2632489c1df07963adc20081a9102a1ef498046e9902220543d887bd2ac9157609b86b527b502fe32c875d0eaa193405f8b1b11c623945978b2d0cae4cecace81e7164a) (ReplayFast.packedGroup 6 0x1ce496e858b249a3462435c6571a3a2b12098cd1d00ce04c443585fb00ce2b2c1fd875527662afa435c269233d04c63aa816f07f62b2c0338131057a4ecc68e8a67231104c63aa83fb0cae2b2c4ba80670bf62b0c9d98a67280e04c443549759a3a2b64536814915662b945648af9026e1ddca0c8eb7102a29e4419939712ea2bd2565c6571a3a019c1fd8ac5959e468a53bce0d157d298e33e8fe692271ad41ba8f8c90d752cc93e8a628263557432b8763026222e45658a772676244c1e98ac52c2221aa098c1df0ef604dc09895ff0432222413687b3285d2b0e00d925714f609b255fcb451e2658ca53dc035010529d63bd8e4a94cf299c1e683d314e9299e53d83cb157d21ae3bd81df1fce3e3440886b5110a2b0c4358aca94b30ba44cc476b83aa0444a8f406787f605bc3aa80670162199430c86530cae108c9d9930080cf019c99b875524e61dac9bb81b70ca6195c30c826704d60d9c2fd82e916662bfc64d935f0d662cea495c2c91dd91dae2fd826b266e1864033875524e606dc32985bd0cae4b74332826704c205bc14b876305d20e4464d8d1308860804495933b0ed60c0c1828679058a0fac956858b1f9e49347c595ce9257103c683899880cf4cdc3aa9273036e195c329861904ce09ac1b385fb07f6019c5368a591936298453386b326bd019e3aa93370b7a155493981b7036a194c32b92dd0c321994133826104d60d9c2fd83fb02de1d743b180670722326c6898443040258242a98fed058a24ac1f5858b0e5e54949268cc11a0e551c568492b8cae59041f0892b26753fb63b58097002602d2033c755266e49cc0db86570ca61864133826104d617ec1fd816f052e090c3b188d314f2235456c933b0722326c689876b02920c142218111255a3fb4033535f83b24d7a99bc665266d4dde1748b3ea6bf0f2c7c653498ec658a49ab533787f618643298657266d4d067a4845320d14cde9419301a5ba4b8e5678cf0a4fb1ad47c652538022007c05a476b87221d543b587690eba53943b181ff0c62025c68785eb060638840df8d129a0b0f4c40542f79f1e34148d140679f1e482c86095d700d6019c2fc82f6a33f3df406f91a295af33e41748ad69f9f41d4aeb9103242a3fec776923299874a0c6834b45801652924cec75d0eaa58b21fdc16f015e0fea381c3892bbd1b5666184ab096a280a1fdd3af07f519363ae876324f90fee381807f00ee195ca5386530caa3f3c36a899d1656482c1fd8b5d16ca10a45b843fb8e0601fc32b86d507f62cac5818ab50e0601fc32b86550ca601dca538fcf0daa0fec4ce81e716561de43268b029657571c5ae84a916c92c0e13591a28c9b19341bf8b49168a2ffc59943fb8daa1c0c7e786530caa195c03f864d16ee2d7c5818b3f16ce467c0f395c7018e0d9c1fd8573297210a45958b728dab1c0c36a838900fe1d8ca4a876b0eba1da4947826b20df46c48d1848723251b563818fcf2bbe01fc03b8657294e1dac3ae87690ec64a3ca4a86d504d641bc6c9499d8ec6267459546d5a92a194c32a865704d62cac83786d52345475e0ec8f8ca33f195c5bb8b0316ce01fc5af84af0efa4ddc0a450fb85ea4d9a7e7cfcf1a3a1c0c03f928304d6194c32b90f5a5ba34624f4c37313d141be8d19193089e4672831c04f05ed38363ae87550b1e3832413c16d2ab5097e1b0825f06c9115e4138456a04700cc0178fe89fdf4a241c84fe78ef61002381c7031f9f1dac3ae87690ec64a3a74ece9d0aa53ec606784a09f1b1decaa54e9d8aa2134c2ce4e53805609da710c75d056e0ecc6874d6f8be201346b3c02b256d34be3bd954c9a4b3e347cb84811f1134668d091b10902464a689c2611c41343e31882949a0f3e2cab38f8e9a0b052c7fd4d038c06110a031c0cb0282018a67fc019002a002c119926500c533363bd81df29b12ece7f78fff09023f9a381d3af02de195c32992dd014e02b405786190caa33a49418bb30e0533265ae83891b251b5666486d5095635e2381c7631936110c678870306ce3474b158cfe8e073e2c3818ccc99e348c490a848123e5326e3b1960f0a5e5824a5380611c4209b25d9d2830cae194c96e865502de1d8c0fd826704ba4c2415a8cff1766326c7c590a721d20b246784bb38ca6195432b875d0ec6104422185eb2c1e582433b83b122b6468c8c491931efa2f0c22a8bb296ab512c5aa4cff9a3a2a74a258d2e99b75834a204a9da4a605241c488ea925724ac475890111ba24240ae8cda925733fc493892f12722a744954cff99fe052452b877712d933fe3bd896d138e244c4ec4cef840217ac18293e097870eec1e583cd178533a60db9646977f4d7c6b78bbf07b2349266dc77b10512c060ef81d903ce2c02666cb5d1b2634b45e68d890ef6332e09c8eb6956b0e241bf8b4294bf19e455a4917a42a47cc23f922e8e073e2c66486d514be05241e589168dab1df40f385a10eba1d5432686b30daa2224440888b10ba219440b934d080215541dc87030e725752664c4ab1ae5245e52f89172b71330e51484a9142132e685082c921c1326e8d3918f0902467a0bdc1d907962e2c33e817a905307641e5882917152f3e1db83ea975b18bc23a4bab924e0f2c4de4ba9812a024c0e84ba7897212ac5434ba5951a12bc5434b3980b6111a4cac6310521148615390fa82df)) (q (ReplayFast.packedGroup 6 0xce400144c58b46169433684c4ac2702640135611890e3cc2b00c0930132208aafdc243010d57be0808026abd71e242de42fb8ce20bea0bbc5f702ed4ade01580bb016a0a5c06e92b6ab6b011c935557383ce55caa80c69b26ad4b7e1fa86bf0edd474617695b482b31e249c6815925624b7ca62950123a11f0e05187c2abcb0184af255e78c1a17aa158c00f05614946008801f016d3f1692882409f473e8c19c83231f8957963058446a79301bc0368a60a07f1b1429743a987524f227d1cfa3064a40faae9c65924ee574c16c55df8bae1872ae5d5cb147a295c34789d8ab97572c51d868d1385034600a80d1047e49daae5c68b2b95577615b80b8abb719fc33d876eabaf0b0ca8a54bd8fae03f4a5e55d381a20a4aae7c2b32b8d572640285ff1672018493b55c784ce4baaadfc6750ce61dbaadec261267956e637a83b6ab6f4b4c37e8637076956d60f183d1080556be0348b70ab5b1e149584ec983c60bb41de84029d8b3b2476281d082b34e343c481588d771aec35c85eaa6f70e149bd55ab8d7a10d4950943b838e12929bdc06905de50ec9bd92c8ab431dfc3995507803e11da5cbd5072b42033c05794f90822195c41185af0f0207a405280ab0cd24a0c32294a90bfe00e48b69263294256745cb84d703a24d54ab88e4d018a065cad5826b1d8a3b541fc8e94ab57012474a94f1048a250aa83c0cf2a0d568632b81e9276d5676292959b80be1122accc6bd0a5d5656226841f1a0d562e303876eaad7519cab55583975e0b743318d02aaf31e1c2e15571a8ca009c9a8805505b955b60f18402aad70eec6b05427a84e44fa5cac5dd1729559e63e83cd196155961e483d11a6155864b78971004d55762ec8b38aab7021402880570949016e224805b104505d61be837302e9554602284209c130f343bb8e09283155363198470aa97164439d4f6d9eda120c7b255478c1e4b82aa1c21b211d46fe0f391beaa831d743a88668aa7f18349705539872a0d7aa98c39506c11fa670d940d10661fa2a95c61125c11e9e16787e282431e1c939411b8bee13bc07a87a680070484001811aaa5307cc124804b0f231e441045527837249daa77c41129dd548627c879aaa3f36541e98bcc9cbf17b472f479983ce1e62420c55710814d860cc9360a40f18ec903551d8d8258daa8cc3792af1544e36095eea7c719449f14bf38dee2fca9d5c6f3275549a63649268aa1f182caa8541587c6505293ac1bb24e9207e2d7881eaa0300d4a8046058c0a5582a80d399017553ce85e824720c153be30185eaa9cf003c00b8086a277121423d913aa9af18bc23854b98022006404354b188f244aaa53c03729cd529602a9198a9471d743b18531037e153aa37c03100663e92a2cc38716ed08ee302823aa8832c141c48c049fa707fc0fd82c48f370d142fb80330f353f367e68fd709da3f4a8d6c2551e994666302823ca323464427c84ef235946468cc84f123214dde1249376a85f435c150915ea84f458427c8fbca6c300f428093608447003c111541f8cda1a5aa03d5b1095e30461708c10a637092498d54019ed6425c9f7c24920654f6e8a3913f08a23daa99bd33722a14efe8aa82a121a94ee661f84ab18854ed60ed93eea74f33a45cf80ef28de2ce29d1cf7d20960924853539d9f1e41d412490c09ea73d4c9ce539fa662300a7a9d39f1ea63d1a9cfc24f04aa404a9ced0a5209209247bd4f53848e3d4a9a2c9ef11ea28445029345124d4dde0258a66a637012c98d535f85aa265299bcf6b08aa44fa98dc5f114cd4ad67d3814b2095299e01592b5041d1a0e3418a66a40f17bc903511ba232446c2288f5ea6333dac8a391612066448c7de804d28b10a8e1519318a06f11f4243913a85470a8c86d829f206d4c668679137054240aa64cc1db27e12ef65de83cf077e32625decb93077a2ef264acc952a522cba599c77b16661012980c1df07124b5e3598f8ca52b004400f80baa5171d8c301960f1a0549f60ef8902a39b54ac59151bfa73a4b228cfc1d502f927a64f4890691db0e241ba88eca337079c87ac77d273d329699f8ca52635418e831848508f646e2831d1cd08f246fa7f6c411081e11827e7c10b0a2d32362b28c8c9f171054009840f004a3ade09385129d3b4f542cc416b82d63a72725c5f920c533661748cd89c1b13442ce4b3b879a2cec5c5439f87ca4b5a1a4c80d0ffe0e7c1a44d4b8ef2543c94a4d13869a0e7e0d4839e998316143994c9b8d1615b46a54c8d8eee0f049f593a728c52cee2be928a907320e4a9e4b33991a204257fd4191022221434686d295f33c749494af5a52e0e3a116c04f04592b2e2bd93a284b31ffc12c4ac9919e0ba44d34ac5806a02d2424c55f10912b0e346877303c60dfca35883928712afe0ce937895670ccc800439d83ca0e72417c1e70b7506be3bc85bb284e216c0d7882e94ef21cc3864a75a81e4c642dc43fba33616e2033c61900cd07be75292ac8263064c0f7406780ce0fec3b18131289629d453b8ab3156a577c9bb4ab38cae1d8c033813128960fec2fd928314f629e62238d0694ef29ec8cf4a7580ce0fec33289750cae194c536d28321e9299e08584e092eb25d41be837f14d925d60a4838914c121ae35a8a74826304c432b86530cca347403383fb10d605bc03385fb07f61d743aa8a77057a) (q (ReplayFast.packedGroup 6 0x208c23585eb141e288c21f852d0d824cb40be846d08d61d6c25186bd0ece10449448f370b4258dc0088a4f13ca108c25b88cf098a059c2a28511146e58ec71244c58402167c0d385a103a20edc0f489f912660efc48944a3838212642a9417d8b4e168c2d285a102fa128c6e18da71446585c6c68a631dd21312531c5a10946168c73244c58b42128c2d1817d0b4a370c2d38da7144610fc2628a471492208c5ad852d0ea61b0453185ea96b7168c2d08a49148e16946e185a71b4e10fc970859f0392149c3c0876e944714ac29481c70ec61292262c5a10b46128c52385a71b4e16946e18a4902fa3cdc6e88a23098a585c9a4943b0a55131679b817d0946168c2d08dd1144613146e7868d1a8513160be84c5021e2b869418516898b128c2d185a102fa16946e186bd16ea14b40a186cd1b1a13949448d5d1e6e3c84714866d098a20d443b92bf1dde17cc22a86951bfe0db401b808704d63b1a511c5a30b4216946e18dbb0d16373c35e85292c2e3c8427684f11dde554471444a38946288c266c5a50b46371c3c485a30b4a4df42668aef096e361a4b4c1210d7a25a2511c17d144629c6538852c9447128c3a987630d7a16f49be93b324e615540dc8ae11046288a570c17d0ea649cc0db852b08221b14360876309f6298e31586689447169c2d181ad034e1d145eb8ae116c636a46d5838907a61eee0eb867d080113eea8385ea894705f479b85a30e8a26349cc878326fa49cc0db84a32512343429684110ec61b0435e86c509f610d420f8b5b0f7635645758b6d1b7a20f61b98d6c8f773894b1c93550cd113ee2d385a31b322f5c5b18d531b52137608984cf86e6327a251c1b902fa3cdc2d385a30b4a367c6d98aef096e361c96c808b08b24d2a0bec5a30b4a133c0be84a31b8e26349cc878309ba4df475244a3899e05f42518789099b16942d185bd26fa4ecc2aa8aef17ca2dbc1e984cd0f72203c9bf861918a513360d681d682fb133c2518f370b4e168c5318435099a36640be8dab0d2234ca0bec5a30b4e128c79b84cf1796298c21a84cd1b32288c29184bd082a167c0d681a727321e0c9708bd70b7a49cc2aa81bb0ede2d8ca6b811302fa387c3dd883d09f513362518f37099e298c21a85a70b4613346d5898d8f062632266c5a709463cdc2678bcb14c610d42d1942317ae0f4c2e281ed15c206e42668a230a4610540d687450afa09e43c4933b05d249d49b88d0094c734342e294230b4e168c0d681a7036e06e40f6852f2b321d4c3b185bd131a12942aa8dab1b522d8c5eb8ae107a60e2453181d69a1b169c2d18d0d036e06e40f5852f2b321d8c2528d991b522d8c8b68bd69a1b048493987530eaa1e0c297943b1a192f2e2e285a70b4616940db81b91e4e367c21b865f0949128e26787890946133c9b085bd26fa4ecc939898d0aaa06ec5058d8f0cae208c25284b70b3e576c20a85a30b4a232c5778523087e4b3c3b74a0b8b4e168c0d687451aea36445e58ad50cae0f4c41182790f860ba412d8cf68947133c3c493b30946166c2de44a38b46133c3c4927303764ecc20a85a70b3e16942518d871aea282c5ad86bd0cae54fc3b744a38b463cdc26793610946597425b8aea9b1f169c2d184b715c12d6e2d18d7f1b1e2f2c5ad916d8226591a251c59f26fa07b43aa87590f0e1e0c2df81051a1a166c26e84e1094612942ef852522da07429b0c1b90b8934362d385a326c23662267c5a70b4616846d384cf1b1a3ba4ad585a30b4216946e18d0d0a46169c6d3843f099e291c20a8f371046592c2f5862b2c224a0c777565d89ca1064b2dc41f1ddd592e2d185a11b1a16946e1859f099a19fcb2d8dbb083e373c20c87852c95596e2d185a10b4a370c2668dbb0b3e1a2c6e88ddd0f02576aad5c5a30b4239962d386571b4d34362d085a3099e36342d38da725b216842d185a71dd2369a267c5a10b46291c2d38da70b4a370c20a96171d1235946ae8d0d2b5636ec2679349093e12940e3809d01ae40fc23b8027048218ac20e861918ae086c72e84871cc956ae79b85a70b4616846d385a51b86195cad58dcf0d1e350ab28c8231dd3033c25b8af29c4b594477484f91c4959462769650acb3127c25087632caf071c2985655893e12843ae81c10aa5594e3798552aca313c470b49d3893e12843ae89d2990f152c2a6875d190d4f7e0b893deac9f16842d38bd909ca2d9470f81132496385ab25cddb0edd592650784b7119d1e3e2d385a50f1d3c2e77184851e1558ce23c847b1de54d862d385a32c653c1623e8ef69c3f1214276847909f23c2c70f93611e0935e66bc868b1af51936326849e8def1bdc37d85ea9d37195c4114e7b8bea13a43858335283d398e73d8e6305923a6ab23c389193d368e27c84f71de5327e3a681a703621d1464f478f9b2e368c3458da488630134262878f086159162d385a50b4236846c484b729f22bc26becd7d096e2ba2050c0a108ed49fe3a681a703621d1493f563f8ec6125c298563bac7258dc93381290a6203fc2ff86850bd558e6008802302513ace0068eb2ac6f17f436085eaac6b1e0433456339b521a2c6d556318082026405a562f807e20dab16c0d7004d58a63c385bcac4f0f4c9fd562189ee38a2b0fc62b0bd558769c7809925ba2e5c05b56178b4e168c2d285a11b8610d46d3400389f2) (ReplayFast.packedGroup 6 0x10c42cf86bd12d21504237928f08b51d0699d876e88df116420f445b9e6e05f401d84d70b7a11bc21ec53f08b64dbc21e468f88fa121c771467b95ce1a2c57244378bb2177421f8be4886300ec3c4803b02fa3cdc2d385a50b7a4df42c0857f08621e3c56f84b70c2a35ca218c03b02fa16f42bf937d0862169421b8db70c2a35f221bc03b24e606e40be85bd0afe3cdc21b845b1d3511be70f8f051dc510de20f846f08b21282218c03b02fa3cdc2d385a5086210dc34584d70b7a49cc2c081b91b4a131441144d78f1200ea262c46f08b511b621c8d96886f00ec0be8437087315fcaf5443782fa00ec3c485a5035a069c3a285bd276615542c08bdf1b722dac1e983892c3110c6366803b02fa3cdc3aa85bd0b0215fc32b878e807705f479b803b086210e422d8e9b0b4a168401d84c50e8210d4520843708da105421c84e51e6e167c0e6849d09ae4c7433d8d3f0d1e1a449d492f91b95135e0be84c5007611b420a80cf09ae10e43a0843108ba37fc06f94268e8300ec79b817d086210e422d84d18cae127a236cf3702fa10c421c845b0076595479b817d086210e422d803b098a16942d08411086a10dc52086f709463a6a21cc431007613140be8f370b4a16842688af1082210d421c8437148236d437b85110a2e128c2aa85850b0e043c6e58be70e8211ac23685eb18a61a1435d8d011b91314e2d085a5148203fc62947418b4a168452081a727be208c6b5876326ae1d049b34af189a200ec2d285a1144636d4262803b0862118428b92d9006e033c06b861901011346218803b098a05f42cf85a50b42105457884611a1a29046da84d309a24d5c24f84a508da152429f81b9039a4f4c28d4af1882a10c401d84c502fa16942d08435086e29046da84d126ae17ac2358823019e135c22e861918aa56bc6fb84791be110c601d84c502fa16942d0840f15e210c46998435087229046da84d309a21074013935708da034c4114d33881e16942d08d0d148236d426984d1083a13f49ab89d3094a11b4b164d0d89aa132c51b8be488632bc4262844d1e6e169c2d2845f08b237fc79084311dfd34063468d3e95e33cdc0be803b08de131422c849f0cae00ea26bc5a50b42233c578843509aa2f92237c4e5084a0114b108f2b0a7e10f671484f11e4100ee262817d0b4e16942d08da1144e28a401d924d083a1164531403b807616842d384c502fa3cdc23085ff08de366c21e845b9dde13b42798f210a7e3caa21ec5a70b423cdc0be803b098a11842ff846f1b3634cc79b843d0b4e16840be803b098a11842ff85a51b4211bc6cd96211e56116c26b8d00887b169c2d084c5007611842ff85a51b4205f422d84d71e6e11bc21e800d1a1a36bc9d5812e9a1b169c2d08d0d1b3534ce6d78d0d8d2234d221ec5a50b42169c6d0817d08b6135c5138a29098a00ec230843d18a700f40134b6f9892186c6d6445b8b4e168479b817d0076131423085ff0b4a36842378d9b144e28a437b8553037e14b435e845a88df16842d38a2714521bdc2d28da1034e123426585110a2e52dc6aa85550b0a043c5ec8daf08de4f7c6b19367099f0bd469a446f8b4e16842c28daf144e28a437b85a51b4252dc5ec810f0aaa12346aa84cb034e03f42a2846f08ea177c267800f1a6a0c341db90fb1ac5133e2d385a11452289c2d28da124ce14b435e8d350d1a36b2237c5a10b4e289c51486f70b4a3684a5b8143801a3ab201dc5a70b4228a451385a51b4213140be803b0286132c28b803708ba298a0a1cf3702fa131401d85a70b4228a451385a51b42167c6cd951116de050c29585291c4a06fc0db81c9027e58dc2a9846f27a5050e2d285a10b4e36840be84d71b363cdc262803b028600dcb108f2b0a7e34046d7868b0c2a36b20a1cf3702fa13142d385a11b3600ec5b785a51b423a246aa84d51452289c62981bf24ce2d940a18da30aa211bc2f58613099e36b25b7c5a70b4228a451386f30dee36bc3098b6e828716942d085a71b4228a45138d9b18a6499c0a18f3702fa131401d84d70a7e34046d7868b1b5a186c04080a50b4e16846cd964f1e6d34060be8f370b12593a629cf370b4a16842d38da12b32116e6d6868f1a6900ee2d385a11452289c2d28da108b600ec531842496df1a2c6d64a638996544ca1b852b0eb61b140df92670bd611bc2a944c58b4e16842628d7714c62db656494951dfe114c6ff4a638bfe16842d384c51aee111ca7d8b6c898b05f479b859f0b42131420a8b6f099613545318a0f1b024d5c5f28523087e1bdc2f5846b104607343b7859f0b421bc43c28d950d16364a5f2d357093e129423581c7207e17aa531c4c502fa2dbc2658a63083e2b26777844f1dfd298e262817d16de135426584150b4210fc564846b083e298c2f54ac996de13140be84cb083e493c5b7843f098a148c0be84150b3e16846ee86571046033c74b8ac90dee1d9c3b74bcb8bfe52845b14b6f8b4a16845b744c58b4a16842628b6f9b1259142ff844929422db6005842316c73bbc22a8dfe96b706fc0e392f70aa513160be8a23098a1d8c293c75d092e517429644c5944610fc208817d0b4213140e388230a4e150c37b8011141e108c2888a63946e1064777452794461314293859f03921dbc94187678cce584477744c5944610fc208817d0b4214b43ad86c10946)))) (q (q (ReplayFast.packedGroup 6 0x126632d94ee88b70b7c0eb81150076167c2d0845b0382073424d84992b7e14c43ad854f099628dc32f445b88d60b7c0eb803b0b42116c26a875b0eba19d437984a5086a152400881ff03fa59245298423271a149c4d3864b015e24cc2be8e628a93104c2f544d585be116c20981d7022a00ec2cf85a10db6135421a84a52946132c2a48a370dad13562cf803b05be1b6c22d846b082617ac0eb81150b42004451b842309a91b6e33b854f037e070cb1f95be89ab0b7c01d859f0996153c0df81c32c7e56fc3b786bd0a26043c16f845b08d6104c0eb85a10bd6293cb23890285bf075c08a803b0b4616942d08dc3148629046da84d505be372c34f86f326ae338423585eb0db617fc25246db8b4216940eb8a43148204546da803b05be372c34f85a31b861354379935719c211ac2f5859f039a539216fc4d5022a075c2d085a51b6a168c6e1803b05be2f9c5218a4117e6059c36b87010c1a1a9236bc6f70bd611ac2a842df8e0213540eb85a10b4a05cc36b82df07d615f476c42df8b42169401d81d70b46370c380865702e60b7c26a8a4114864e94960846b0d761a9226ac11503ae16842d28db50b46370c2c285871b962f9c26a86d787b234fa26ac03b03ae04542d085a51b6a168c6e185850b0e2f9c6e585550d0e1d240d681a70e8a13363df871085bf16942d08be71b96168c6e1859f0ce656fc69f92c107b20fac6ec41d78b7a075c16f857f131a133216fc1d7022a169416f937d15d10b7e01d86570b4a04540eb85a31b6616f42c0859f01ba35f416f86d72b7d0b7e30a86a283af0b7c06e85bd0aaa49cc9d981b7037213549d081d70afe263450541d7a4e606dc0dc93a109aa4ecc16f85bd0aaa04542d18bc71afe16040eb8d8489ab12dc16fc5bd0076168c16f84ff0a1215fc9448a2326fa2b1c21a8a6915aa0dcc5b194af1d8d0b7e08a85a30b3e49cc9be81b7037206ec26a8aea822b0b7c2de811500761cac93c46d7837649ca347c897110a58921e1c6750cee52d216fc2df022b045436684e50d5600ea16fc5a50b420b7c2d18dc30076045436684e50db60f0c2c48be70e5634fc08b808b007638c4243949b1c2d0f0e2d185a10b4a370c3798a41148613942cf868f08d61d045f385791db21b5ca2a8d6b078634fa36bc4e50dad1d06379816724c619dca6685eb26ae067c0dc81bb2b16129236dc5a30b4216946e186f300761cbc396868f26a61312347d5770cee321a24ec1710dfe0eca08ac49d05be16942d08b7105be12749d485a30b4216946e1803b0d1e2f9c69f81150e82372c93194cd1ba61b6a3a0c5a5093a168416f8d3f079a1c042d2849d0b420b7c01d93a91a7e04543478be70b46370c27286a90cae167c33a86772b7e52d46e9819b1bb11b6e2d285a11482290c2d18dc30b3e1bcca8092df0ede356c36d836d1c1d1a3e08981730b4a16845208a430b46370c27287490b3e06b40d387450e82372c37995011a7e022c1be8dd31c1e1b6c3b7449d85be00ec34387490b4606b40d387450b4a12742de93b30c2a1a3a3a0c68709ad1a3e6e28b7317d2160426b8dcc893b0b7c272849d083e4e5c01d86870e9206b40d387450b4a16f42c0868f17922d646c584d787a6135a347cbcb159119ee2ff94a0893b0b7c2d185a51b0e4df425b8aee85bf0b7c0dc81c7019e127433d92730b4616845798dcf0d1e12dc6c6468f8d7a4a8233dc49d05be071c272803b0b461684366867b0d1e363498292a08d1f127416f867b0b461684774467ba86a0b7a24ec2df037249cc16f849d0a621af40e6859f007656fc27286a70075197e2098be48a8f3cac24293531ddd15063ad8523094514c606781cd038e167c3b78531082210fc21a85a12c921bda298c5310a8e127a24ec2df038e1d8c24e852e898b13142a045278b3e1314293876f0a86150677984871e75149e6ed84871bbd135e2bd8bb91595131624284891ded116e32f843f09490b7e32b82df0076167c41184a508de10fc22d84131e6218ac27d443d8826587a16fc4e50076167c2d0865710461294209846b086a10fc20f843d1e6211bc2f5932d03fa0b7c2628e711cba135c4d382c91d19135e2de853f12d2534a262c749034e168420c8485141e16f49be93b30b02265c45e8925142e0ba4b13446fab7e19dc237443d8cae121c21e446f8ce60724296443d894a10d4272965a88631a3c78784791ded05f63b18527144500ee79b817d0076135c93981b9087a10c42628e9a886310f401d84d724e606ec0dc81b702fa16f42bf937d0862167c23784d5918e231421b85410ec64d5c26a852c8a831bdc3b788230d8211ac2f5446f887a00ec26b9273037205f42de857f0b0215549d98431096e15040eb846f1b0915065e3846f886a4b620ebc749035a1d141e981d70f7a2264389845b8c7649e221ec03b02fa135c2de857f0b0215549d9937d0b4e06b43a2843d1b3a2f4c56e83d3096e09e46b882ef0c32311a21ec03b09ae49cc0db817d0b7a16042aa93b326fa10c479b85a7087a3a24acc867b08b636c45ee916d16d1116e2d381ad034e1d143458bdb16ce355c1e983730f7510f679b817d0076135c2de843d24e606ec0db81b50b024df421885a70b3e104422d867b096e35e4793846f0dee154c26a85230e8111be515868b145d116e01d84d724e606ec0be85bd0afe) (ReplayFast.packedGroup 6 0xb0c7458ed1057239bc17c8299290e391217cce8b1da20ae421f82f91df2521c72280c507e60fd41fb8c632016532a15cc2b927fd10fe02482c91cdd10f63c286688877401c8ff84ef247910d60ef81e314d510c6408888507121de4af843d98ca212521bbc37104364232023c047084501d608e879700e90dbe2fa87a5283d0b7e3bb837f25fa2044ac3880e84fb010405a422b849a4fba0d6c1ad0b92171c0d8c22b04f906b610681190f8e173c002827c8233046410641a786de0bd435a86eb034e2204a9e41a78ff61ffc689417d8ac214e209fd41502ca067c01e92da82571a742f5411583b64e52089c5ff088500ee01d8113293604fa089c113022a00ec34387490b4e168c0d681a70e8a04ac09f81b11b5605f42e241b1822a00ec39592e9086105f60f58bd70aaa0f4c266413fabd6044a095c113299210d408a803b0e92169c0d681a70e8a16940be85d9027e04ac0db81b117aa3c9c5e241b182260ddc08a803b0d0e1d242d381ad034e1d140d884cb1e4e35c46bd84d716ad06c60898377022a00ec34387490b4e06b40d387450b4a36945b084d708d905f608994c906ee045401d87490b4e06b40d387450b4a05f433a867703622f5416f857f087d0b7e6d28d970d0e0b7a0d8c03b0ce619dc538811282fb044c1bb811500761a1c3a485a7035a069c3a285a5027e07ac095817d143e28bc49488f70996135c50d417d8b4a1d140d381ad0b4e1d2401d8115022604ac20a813f036a0ddc37b85eb036215fc0be84c486ef1e0c2c085bc836316943a281a7035a169c3a4803b022a044c095813f03761a1c2cf86a30f0e16f429f81b10862189c3b786bd1b2e369416fc4d716c106c6089878703d606ec08a85a70b3e16945ea86bd258504ae09f81eb036a1a1c09581b10afe1a8c4b48d971b4a2d8426b8bd48363153c3a885bc82571604095413fa4e616fc09087230afe1a8a089c1150076169c2d285a11b420b7c5ec813f06ee10ec1ec8b650b4e16846cd8bd9022606c4370861b189234d404583811c1d0f662d385a30b42369c2d28da10d0e06b40d3874509964a246aa8b65087a1a7c34e951d1a6a36bc6d681bf02220f6436792d111121554693443d8b42169c5138a290bd616946d085a31b4e132c9448d550dee1a1c3a4874506e610f46d686cf1102220c3fd88732a320bcc22d8171099e358a22dca29144e1bdc2a9854f265a15542c283b71b5e358c1e38710887b132c2cf86bd0dc24f546eb81bf250a18bc2a941b18b4e16846cd8dad0b4a3684343874d034e06c43a2959f06ce0dcc6aa940b252510de01a961286ef16842d381151aee4a0c21a413f8b4e168408a813f16da35da09fc11505be00ec1bb85a70b42168c6d385a51b42289c51484371b363a246aa8bd90d0e1d340d381b10e8a2d9409f83732b3e36b221bc41d14c504fe2d085a70b4a36847448d5516ca0dcc5ec85a31b4e1af4acc9437027e366c08984370dc2383a21bc04502510dde08a85a70b4616846d38a29144e0b7c5ec84370dee118403285a51b423a246aa803b16ca0ddc21e86bd24fe36b221ec5a70b422d945ec85a51b42168c6d3859f0a5e50dc0db81c70392366c0898c9f1b5a1b8494294a71c1d0dde1bc837716dd10de2d385a10b4a36847448d550b46369c3628613286e2d946d684dd1b350b7e16f85d9086d0b7e16f85a70b4204542d18da71452289c01d86f70bd619dc96e85d085bf168408a85a70b46369c16f85890b0e00ec2ef86a8886f169c2d081150076168c6d382df0b12161c3544435822a2d8ca888ac885bf0b7c2d385a1022a28a451385a51b42168c6d3928300821094a5b8a6308761bda16fc03b022a169c2d185a11b4e0f0c0b385a70b4204545148a270b46369c262963302fa175c96e8f0a82fb1bdc21e8550822b04543c0811502fa1e14352803a82fb04543c4817c83af1c449fb8fe682fb16840eb85a3022a1d4c3aa803b0cee16946e1817d086a36342ef84b715e6033c969882283af00ec33b81150eaa1d4416f81d728aa153ca5a81b5037e10dc2a3443f8a9e06d42df44378b7e00ec34f85a50b4254746e58be71a7e15f41ec83eb1db1075e08a803b03ae14243b342df893e128c41141d7822a00ec39187850d5505f6b2b84a4822b00ec0eb82df022a19dc339817d086e2d6c29644378076167cad5846e82fb00ec08a867705be167c23784971445045616f843f08d6116c0eb81150076167c0d887450b4210dc0ff8201146e132c28485850b0e1234511817d13ca10d4b248a0f019e2d8c41180650a8a150c1db890329ea0dcc9f4446b882a104c208864c886f4d5c21b8be50dee17ac2358823039a15043b7443f88b60b7c0eb81150076168c2d08a491b76291c27f8a23086a10fc6c6935724f210f4b28445b85be075c01d85a30b3e168422d8a470932126c21f849708de10f493c449b85be00ec24d86771445126e2d181d70b42116c5248a4705be04546dd9357094a071c24c803b144640fc281843d098912660eb85a10b46116c5238a4905be00ec24c9659093e19dc9ab449983ae116c2d181150b4236ec01d874d0e8a126434f869d1a8637446e787e116e912660eb845b0b42168c5238a4926ae168422d81d70b460b7c21a96511b19116e16f81d7022a00ec2d0845b190e274c33b84cb0a4628dc24c85311045)) (q (ReplayFast.packedGroup 6 0x4e6a3a2cc0316f655fc6034741833214da36dd41d175a1b6a391c47710451c2e220810b82164a2236dc0fd05b11a6e34d85ea8d9f00cc9ae841a8d2f507407e465f8d7e0d9232dc53f0b31193617282ef1555190e2ce85990c4714fc28b416b82d61662309c50d2a49026e316809a87bb177c1ee45eda98a02da2e7c4ad1891172685382c921d1171633782fc8b4f531405d459fa3a611e48e5456181523aca2a4c65900cd151e04b82c4851f1924162409b9d260a3c04d82dc8a8b17dc7664543819a0b7229dc0cf1d3514be31682bb2565141e2e281b9104618ac93c445b88b6141c53e806f14b9141e036806b1609116e5fd8a9900d22c8a220c6c91a9910fe22d906687bb0a1433043c7887e4c9a1a1c7c304b611ca188c2c918250afe2a1954c857300dc02a8263010d0966191833506723f0a112c22506420ccc8b842259fc60c6c7e442218afa30ac110863b0f6e0964162422182b60f1c0c041a38ad2068a0fac657088212920bccaf5252501c698386a48003000479480711e5e122478a400182f23b540ce800080e305e476a8071011e07d472682bf2b6907d60bc8ed507e60c440bc8ed503ea1f5479441f59e6a08842fa81791daa0ae473a804903ea0fcc3ac81bb07ea15542e183dd0a0e0d0c6428c7b12c631e42ac827b044a086c641820b26c61f1ca018eae868705e41a18ed48a0f05e476a83f307ba0fa40dd87590aaa170c038808f0ec2070c1fb8cdf0ab2337402085510c5658721eec17905863b52110c3f307ea14ba000c3f302f23b541f5872f1e6a1cc479785ed07ce0a5c380804904420af473a8e4d1d2a188c12282c90002190a0bcc071011e06ec0e183b907ba389c28385410a7605e4a4d8f288a83526c0cf453b8a8214ec1dc876107e61d645d88545077a1ce43248de28a8b141c038949b011d150628383dd1c4e0c744128eae8a77141c038808f29360f7471383b907e606ec0e18f29033e05e4298cbc31775141e1ee8e2707720fcc1fa83f71e6a0cdc2988e4d005e17d42838d090f8e1f343e888690a823cbc3848e5f1a52275c68f8ce31e3e526475780f30cde0e6429d454187ba389c79a8337077214c4726802f0bea141c68487cf0f5201c4047924d0a821c2c79484fd1e3e0f4c9464541903a39d402483f71a42338a283c5311c9a0f747138f35066e0ee4038808f0ec21d643808737249a141c27e8f1e8a633cd41dc8071011e1d843ac95b50a620b0439a453187ba389c19b804907ee521c6ea8f2f1cea37d474a43dd80e2023c9b783f307ea402c75785311e6a0c7c1ee8e4d07721d843ac8f290e6e1c2c69483991baa39d2298c0710fb6023a1eec071011e1f6c1f983f520163abc18d8071011e0ee43b0875903763cd42988f1f0a0a0f742e18f290e6e1c2c69e856b1a9114ee6fd8e748a633cd41f983f520163abc18d80490ec21d641fb853107ba3ca2298c5f5077215543858e7b0e6e347c671887d1a52086c3e883bd0415141e33684f10bea00bc34b94751a110f76038936f011d0d0e15c8e7505323a52038c5311e5e521c2988f2f082e01c42a280c480e30f7472680711d5e3b542988f2f0a7600cc2fb841707ee03143a18e7507320a7c1a18f1f0cee141c35443dd9c9a01c47578ed5063614ec01985f70a623cbc20b83f70e0203143a18d091cea1f341cc829f10120d0c1ee8f1f02e60404283924a8a773cd472680711d5e0c8c2988f2f00920fcc1fb85410e8639d42a28ed5073214ea2a2c3f30586522a2a0c417018901c620b80708a77348466b4531890e3c52297c3390646389c8058eae8a4f176430e45038776052226ec5ad2821124e3c48668878b19640ac41a588ca1bb40af93eb078a21340d288310925135e0a286c925260d94117839489ab00dcaf744cf8092379c1268e38899b1ddc0ae856904f113162ac84650789128e361849b872a0d8a1e2c5b91f7614ea171c2e3018203920d3c3c5034d126612382491ebd125e8d6908c892b46447e6446f8bae177c18795ec85f703e417d427781f209da236c62b08ed0dde172837688d7178c325445b84063e8c8bb83211fd510fe944926085f30fdc3c486590edd0a7635f8360844f17fc22c861c811f01241f983f507ee3a2c113829d1cde10fc0388ea905f237bc126808f057a3b441cc8ce5181a0d041338ebe811f3a2c02482f91bde09340478ef5053a39bc311843f044e0a5c1f98e45018a0b142f88001032e0fac380864285f30be4745829d087e0fcc1fb845b08da09ac2358c0c88db391414e80711d523a2c21f804907ea0fdc75f8341062a3352235c29d00e23aa4745843f07ea0fdc60582f51811116e17c80711d523a2c14e843f1cde089c1f983f7057a09a4768839918190be67458049048a51fc722429d811e3bd41fb83f329763b8423e8ee4844f52440478ef51d160fcc1fa83f71cde10fc14e8c6718ca089c631900b05ea3aa2113c2271da20fd41fb8c6507e6319c70a82f91d520bd463142f98ec20fcc3ac83f507ee525c4128ee71df20fa41f384f10e661644636422787ee0fcc63387610eb20ee41e0839918ee3aa44128734811f3a2c1f983f705f2023c9ff8e6f087e0a6c63383bb18c5023e1608e8b011e0aec21f408f85f2116c15d8e6e800f023c3e380070fa6089a22dce4507e60fdc0388ea907320c6c66b42f99da2) (q (ReplayFast.packedGroup 6 0x1b560c0894f04862bd45048021002610443db46cf94123fb44b889270ace07643678181129e008400980b50dea3fb42f280250daa266406682811126290416b46d59fda104c9d7853b1422280c36a877d14e925c63678a0904563fb420993ab27322834508877d03ce15649b68855108e26f44f792e712e126f69f58a030cc625c652c8879815e22fa367c2970302253c1218af514123fb450c887912e228dc50683c112d21554367497194123fb450c8879052e06044a7824315ea159436783cd13791b3e20a905723b647742fb81990d9e13bc7ef48798302253c1218af514123fb401080130822249c1e987b7a0ae47147c285f7009a4ada0c0ca091fda0ee44b88a3713de2bc4493962303b205742b383e1030228643db87770346211c240887892e328247f68971124e2bc62078415032e06742898a0515e2274a599c775194125c60b98021002602d40ad83b914123fb49d78a110efa15cc08a494f95ea28241158fed129e170417782eb269e22fc4b8938d26e602bc4f78927077e0adc82b82531f092bd6504822b1fda004c9358af5166626f452c8bab079a0eec50c92e713dd2cce57a801324d63fb450488bf015e2eaa57ad3090826472ca43848123bd2bce30b8946941310442078d0693b7097411f48f58922468a3cac5170e5e144a204c55b1c910db6a0a812e84573fb42f28025081e004c20884131ed644fc9ed9147229600b41158243081240cc47a89db24d626f4186911505ea28243ca94d106da099c8914a09852e001413f82b521ad23d620490331fda103c20893db227e10548ac802511ea1a1c2768a050a224cac0cc930a91eb3fb4207841127b626f47b5822b22c228240878af522460df447a4a099fda103c20893db137a3dac115841522b244fc2f28fbd09de23d4502814b0222144c89189270716164435244099fda3dac207841127b608ac121913f005a451c026841522b217dc204912328ae3ef4579838f14122ccc8b0832f09da1512599c413229610548ac85e5004a26f418a9115061e0e5c51b8535097e45742868a0495e7276c1b983691c6d10267f68f6b081e10449ed822b0826452c20a91590bca26f4204868715e6445418d832122663ef457a89db05ea28dc29a915d0a1a39fa57ac367082210541c7838b1412285466688f495e70d9c2f28025061a0e2c50a88f503be2cca204c9bd082a4564207913f002645842768323066a0ce4502911522663ef475085108457006c2ed894f15e640cc1158255212e448c99e84090dc244548b0832313792bce00988368b83545c12285c0841b17dc1064af18826105423f84e724352bbe012948295d715542b8855914ae200c5254ae98eb61d44372422d8bf208b2573c40f082a2b969a59201201213bc91f4adf8eb61cd256ec9ed071e2912565c4ab13812b262ac882c958f00842f0941b015e0a42555c41108263ec2538c413242929ae20984152ca529a69d780b494c7104420984d0949f049c9954a41845e0c3212cc23f268d089612c822491e324049ef88f0946f104c20a89ef27be2832517c411082a04dc09c8a2b93ce0e3c5214a238bca103c20a86a50a21287e2409216925f247c1c7892e9007104c20a8802942f12e42568a288af7285c2bd85751471285e496856d1269160e2c189688cc7198c208841301b2129a505c2ef2289275e207841513ad279635e960c93af48ec8fe84ed2485274e2078415247647f42779004931b15ac2af8a4892d3059c6a249638aee157c52647df925a1e660e98167146a05944fa81c102ae00842f0853714721f7c46380af12f20a4c3cc937113411f7e3be81e70dda1f7c50e84b309891f7e208841309411cde2088415026e04e40f541d383a6270a0f5c9df071e28ca0e9c1d3147a0f342f281d30d521cdc51c81eb2af2572c8b547378bca074c3548a3d1a8a28d420784130ab6479439b93f923c51cde2ad80250026104c20a948720b20ce4096896283a717943ef86a703a61bd43c0873683a71794012830f03a510c619a904283a717943ef86a70e7628ec01280130822105447d812d0706067ca4381d303d6240c81d8a3907223f9c1c7843114651f7e6a28a350bca0094009896913be0c34a0a89f505ea23ec096836d033e07ac51c83bb24921f7c96349698bca00944b4830f0dea0094009812d131925a62088415071e28cc012801311f604b40cf81b712d20a741c58950931b1afc3bf80250e6e1ce44c689510716274c0cf81b706c60a741178e330e864b924e9c1bf02ca38cc14e498d8efe1ce439b88fb082210541c78a330d7e00941218969027e067c719852f037e07041b29371269d25a609c81e903d6231c9bd8a3892c73f647f085351fb9250e1768a8c92530f4c29849258a622f0ca42490392060cd4112490392063ea418f8f9c92070c7419b90448e4f1c9c38e876e91ef3a742ce48bdabb6138244cc2e9181d220e30386c9294121368f9923309f23fea418c3c128c5209622e935a903b15c42b58c50901311743ea443f9f4610fa3eac0572bf91efe0f681208c4f189c314876e8c7f031c328863e8f7722ac17489428f4b2a041748c088f2f17dc367478f8d92582a3c1d0091f4e0c8c7e34767865e0c9c8f0476185a650b474947598cba17ac31682da89af4a24b0484d68e9b058c0f481d1014a49923a4c6270c5a) (ReplayFast.packedGroup 6 0x103c18c842d0982130c2f4833f05d6184c2cf913e8c2710548ac459f8be619bc2cf44c389820c6433781af081e1054a7985f309860d04123907d0b3f0bec3fa887d110d130e0d7901504a2425a260c42d0632251a234c6bf06bd10b618c8181081e104420a8243085a479c8fc8263217a0d04215c42b05f510b612183190cde06bc0c085f3085a13b434a887710fa1fbc3e882fb068221c41319014885b090c0d7818108221054906907d0066098c10790c50f8e0d043e9822c88571fc4937822c835f51fc0c0411982ca0eba071c0e3002620dc07182690301038e07181af0232082c0c0841104d6467422791a284170604009844d0036021a08cc1af041604642088479241504660c0801301c6113400d808704c6090c0d780210bc2113c8a890c120ea013c2fc85f70066046416382c922060a4415b83f923a50e0601984ed06dd0ae6209914a841706bc0718411082648242279214835f06bc15c820b09ca2bba15cc0e3035e103c20891e7082647b420a91f920c2082c15c902315ce13942f28407081e1054353947d13ca10ec4e3842b0982167a15cc4e5081e0ae47f48ae70f7e0ccc39791bc85730094009812c8417103c83081af0702082c90082b906360c848de86131fd10ae6207820b24020e0483081af01c60ae42f891ff085a14344e1442d881e07cc22681810036004c8118fe9085a1f1cafd9460885b105420791f901f219c420991ed0822479c01085e1080e1fbc41a82fd098e0e5c216878b012243fc15d82928573105420791f9070203e4338906103e6104c8f6841123ce038c20382b9204608443e388351a2e131c215842d08d2218a15cc40f041648040d780e30bca0094009850d0f0e25e48c994c30c4246f2105c415081e47e41c09061082647b420891e701c611340c084070bea0c8c2618fe90f0e464c3cc820b057253ca3ccc415081e47e40c087c70fde0bec1a082b921791e1e22681810036004c13580868703103c20380e30822479c20991ed082a47e483091750702480426181af081e00947f480130332049a261c66d0bea07cc017887501ea1f1c3e88835098e1324215842d0f8a11a6234878a8703103c0d783811fd2418481180e3089a06042f280250036004c2088413082a0c34187838f27be130c78e8787065a464c1c580868f0f103c20891e7138e10a453189c08c430fe489f459f83e617c431094450421130e207906103e610548fc841323da10448f381af01c6101c397872b237a47fc19985f10c42272c4e38211098610aca224381804a1434a4141af81c611340c0801b0026020c0d78025081e004c2098415070247b48fc85350b3e15ec289812712d202bc4c0457b8826105451a88031a8a25a42a58a3d036a1d442e1857a8b3f105420791f9004a004c27284eb025a3fa21c0c41308fe121490a422b84a244fa0d7c0e3081e10448fe920f089e48ba071c40f082608ac1c0859f01c647f49108479245d038e4b485e50bc2176c07180af13024ebc2ac960281c7038c4b4818100ca103c20a87870ae215642b58a4d119a28d425c81e50a221a845758901070606ba3c3c9690f0e234446693990aca23623c3c0e312d21e644b187b726f222fc3a98787124e583451d8a3d158628ca3dbca550aca29223ccc013004202dc4b4818100ca103c20a939907ca29242af87990a22144c34386a1021e29444828a2f03ba05341c187b311121b4a071c96912ca272c05788b701c615942ac89d90d9f4e644e740e38d9e060403285e5081e47f4071879b139e13944eb93990d51167e1c0818100ca15540cc859f12ca02bc45b86cf01c6273c9cc858d0f7e270a071c4b903ca038a367c0c30d9e270433189908b3f0e040cc822b0bca103c209859f066624a47f48ff30902401ca3e872b0f6d167e1c0819d0b3d1efe2f284e50d522b9a39bc94f13850e06012840f002610543df89710f7e08ac0c080250042004c0978ae7138628144968929016a01fc2cf88fb12a221e439b8111070228f42be93ba92530cd419990088f7f26642f286a70d52008400980b501761efc494859f07c218549a24999830200842078013082a266428989bd016a167c4f786a10e562a745d5807f072a41ba4f7c5e50826105435287bf0b324f7c492459f881e104c2cf91bc925318545d54925925224924dec415081e266428981810bca1cbc35289bd0f0e27bc9be861b264927be0c0801b00264ebc04149bd8e5e104c20a859927be0faa4ccc0250026049a4b8c1270a2d253e0968ae6924f103c20a858d0a2122fe2f288938d4a513c35448798026009409785e515ce25e449688fb07c2044418787828f6f0ccc193948f26563f5436ac6e11e391b3e06080c7116e2aac4e043bf804a004ca6d422b882641b4207906108f241d20c0c411081e341c0c08021002608ac05b41818042009400d80131fda08acab0840f082606048f685e11556280c2328a37072e0a4c87f938d04e22662115cfed045622fc36789270daa28dc0ad93af14221df42b983bf02291b567f6822b117e103c0c0841323da104423294f914051b3e7f688790457103c0c08f890456037c8f9418183022bd4504822b1fda009400d80210bc2004c20986cf2ac20bb417088bf133214ec9c68a0305260e5c51b846520da0a948e546cf94123fb44b889270daa0efc51b86cf13dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e20a8c151273204d20a8cf8b000e04d42c8858b0b0a237448289010ef2038c1ea943e800f04d40718297000e1644b114007830201940718383081e105428885130d0e001c08781510f5e1fdc1e4833a826b04d4071417f882210543598490826b04d44ec8a57121a0e0c25385e50d4a103c20a877b02fe077c1e4893d08023b0c40a810f10ba14642aa858d269a295209ac4eb026906a61e6837f249104d62f286a5004a004c54e84c3026a052447581df2b76205442e81a9139e249c52741a9a69a156cabf89cb0c26246a09ac4c30eee2a7433e801324d6179435281351212506440a885d02fe24e40d4861314a2292c2ad934c82ff00942078013082a05cc4b6812702fd06a64938938826b1ddc09a81a92a7a222c40b8b8b249247442bd8904835317942f085db0822105435986b511fe0e3c47741358d1a1ddc203840f082a50640ef87e11022203416f87470d5e1ac435a87b10ff21ffc31e92071c12155428c810f287a0cf419d81a9026a07cc15085d507421fcc17f44c38eee17942f085db12ca2394b0284c30fc11a560f0887e8cfb0f341e889648ce319445ff462185ca4cc2309c58712d117ce32080e28bd3104420a86b30d6a28aa2cfc5a50b4628fa2bdc8dd07ae22a22aec4eb01750bf606180c105f914d6209841511e113ae14b80e289cf104420a89dd071e2882261c6b30d6a586a260c0650301129e2088415027204dc56e44918d6a2b72216c411082a1acc35a892e883728fc1c789e2881329dc42b43bf819e129a17eca290cc626a215cc40f08224ebc2308619264909661e993c50cfa50620d7c2ed04f10026884942f2065001e00386cd05e6179400481f90d4a06bc071829700421784395872f282a0a4c105d109054507e607182972c450026003800903f2082c36685e504b2288c351420b804a004c09381f90416103c20a82b884b3082c20784152732096415cc513138509661b386870822105408789cf11d61de40f0855d29b226d41c789c683f31a1c00386cd0bca00942078013082a1a9c289810f024e10b418d81970c250026003853506fe14d400386cd0bca00240fc840f082647b48fe841523f2001c739883b0fea0dd417d4009835e104c00483bf20d9002600386cd0bca00240fcc4e50d4d0026071840f082a270c28981f90c420024152847f057107e600386cd0bca038c0fc91dd26064904153915c83f3038c152915c8013104c2f491ca800f001c12c800903f2082c20784150292270c4f285130d42271c08789d91f1623ac4b4944f139610244e7420b804a004c272812d081e105427389d309d613d48fc41f980120964012840f002610542888736801309640fc81af01c60a5c0c08021080e103c2ed84110826105424884c10af60024830906d20fa41a484180f90be6167c2768695067e21dc76d90150bf2218c43786252049002620a84910af6130412c81f901c60a5c0c080210bc2101c20785db0822104c105800923ce47b48fc920101f217d434a88770fde0bec17e833f072e3b6c14990bd21fe17e47484009898206042fb803304d60022105c0250026139457381990251002620a857b098209640fc80e3052e060401085e1080e103c2ed84110826082c8f391ed23f2480407c869510ee21f43f782fb05fa0cfc1cb8edb052642f400490fe841710542bd820b0836206c41087ef098515ee338866f247d130e260825903f2038c14b81810042178420385db0822104c20a92b9244a48fc90980f905f60bf419f83971db60a4c865910b0013013c04880088983096400381af081e10548259193235646cc2fb80330ce213b434a92b910fa1f4411582430415124624880070822467420991a104b206042608243264a2aac47a89c089830964579814889230964370814884b3001c2f284c106360c8419186130af6130c12c872f09223f52261c0250026130c804457b89820c843c384e68a6b103c2099193234211fc8d744e7881e104c20a8fe90a263fcc80190050a6a139c2bd478789820c6c19083230c2618860098025254d184e012840f0026104c8de91e123963f7c096850d0bd311fc8ee44c185e606bc012840f0026104c830906d0982415c18f948f08fe420c83f850d025913060d7800720960094009842d0982420c1928fa70987066c09344c18bca1cbc248c6e10d4910b60d7841320da103c1df9060800f06bc2078413085a001c1898317062a415c7d3906120da420c12c83bf88fe41fa12cc50d077d001e0d7800704b210ae215825104964052215d033048e425a12cc0070486038c2088413269e198c17583852296451c47c849122a108ae2fb8870800f001c11581af0302105481991590bee21c43e387ef05f60cfc1a084c3212d001e115825901c60b8400385e90302006c009826309822252003c1af08221054003907d085641a2003c5f70066001c43845e9835e105480a90c50bee0bec114887084b3038c00d85db067e0d0430982ed0bd209644564613835e038c14b80210bc2495c1489015053242222f4c341045610b40d780e3052e060420a837307f2098c8659015218a42dc153811b21923b2c7d6422b8302103c115833f068242f4261c2630bd108ae207822b082a47e420891e703020bec3f8926f045a42f413181810036004c4ac84c18c2a021a115c40f035e08ac830442d81c6) (ReplayFast.packedGroup 6 0x13ac063877b000e1054209813513ea4f7c51a897901c624b40ae8567079e05340d7811505c205bc4638a3902b22682071c00712f2038c51e8415082604d44fa93df146a054c06380210bc205941f1941b282a074c14882f30aaa163c3318659147228749a6846510b21ff40bf82eb05da25444638543043208bc4ef8375069505fe0038413225e0f244e1414d82ba159c1e7827881c7001c0a68a63143a4ebc46384ad01864fcc071414d800e04d44fa80c70ee61c042f9841508264f7c51a85651472164c0a6833d10ae21cc1e993bc829b179400387010d461054209813513ea4f7c51a85652b96060a09ac17f0be605fc0a6800703f224b41a68583146a15940a980c70ee61bac09a95cb13861c3444b88850da20e0c47d434d829a001c0fc80c702fe1dcc2f281350d46572c51c8571125a060c1a6840f033a0f048e0434d8dd6104c1a6819d0782473a1a6c57108f2120420495e2830717842078413245248143ef8481248e0b0c325417d82fa275a0a6c14d02fe15dc06381f90bca001c09a86a303060d344eb41838aee1dcc216891f06ea1a3cae8414d82fe15dc2f28007026a1a8c4eb814d0042004c0c1834f8b0615720c1c5e5000e04d4351817d869a16720a6c33f02fe031c34585e5000e04d4351817d0d660534209922508ca298c273417d82fe15dc2f28007026a1a8c4eb8411082a0e3c0bf80c70bca001c09a86a30b26167c2bb87730dd6298c0be8a25147e060c4328651134a0f144668ac31395060e3b9818282fb15dc345877302fa28849f5884703072244ae8417d8aee1bac2078413082a12fc0be91fb243e211c24088910e1905fe09a8411082a05fc1c78a4503f224f40638007147a07740c18a4d0a7212fc42588430a3e24321a6c19915cd060e09a8007147a07e449e81dd082210540bf838f148a031c2c1818314aa28c43bc84ab0b662164442890d0677079c3bc83891e7d07762aa896912c505fe0bf83bd01c505fe09a89ed03f224f4063817f0b0625a452a85550ef2060c51884ab0b66218440b834e830704d40fc893d018e160c52a8413082a17443ae8663077e26c446c81dd01c505fe09a89ed03f224f40038a3d018e29341a68a550abe29343bd8183136205fc3288a63146105fe0af85a3067605fc3a78807074209c407141838cc628c41ba8183101a10040f183c511b10d3609a8a4d13da031c0038a3d0aae0d3442a87ff25fe27621a7c37524910d362db81e112190cee20984150dce1bb42e88a4c85ff4e1405a42fd8afa15e451e41f982e607e2171c5e109d6192a09ac135082a498c0fc42b9942e234425588c283d7103c209841523de48742778ff482a7031c0038411082a054a09ac135034b13ac9cc9622826b031c0038135146a292407187790ad6069446684b903ca16ec43088171d9106961cb80210bc20a5c149841129f24e3451289a509560ef41709332826b069409a41dd897207941ce885b0f3e0b8a0d2c559269a215442393eb14c6031c0038a1d108206942734135818e1dec0038a390abe0e5c2f280210bc2176c5318a2927d604d44288651102e26a4a19960305263b249c688d0834b1de4b0a934c82a71acc35a81ea82a312ac564414d8822105435986b5083504d609a85590956069209ac0c7000e17a44248a38818f053409a80c714a2001c51d856b0822104c20a94f9145a12ac0a88a4b27be498c4fe8a570eea578c42b8873106204d40a6841502a2292c9318a570bca17842ed8641015e58120a8c0c714a2104409a94f9145a12ac2328a70829b04d40638a51000e1044209814d0b2a292ca7c944914590536209841527be27f40638a511272076c09a8007147615ac20894f9145a12ac99793f0826b235407180c714a212e40038a3b0ad607942da885b0f3e0b8c4d68663145a0bb424740c7a75e031c5318a2d11aa12b4010840f0026104c8f584651496160c05a40c7800e28ec20c82b91429001e00380c701c5001e003813514c628b209ac007026a23540a98a510966077209ac007026a29440a6815103bb2a74a8d4151800e04d45288151135a17942f085db018e07749b9960483bb001c28189fc826b29cc09a4151800e04d40a88a4b082205343be882f10aa20aca7c940f14590536003841108263ec42558a2c818f14f4003c411082a001c1c78153018e04d40a8814d05fe07720a6c0070302104420a852b02665834356806502a6031c0f0814d0d0e2a7493d41dd8ef2240447785592c2a16ca003c153018e001c09a8151147e104c5318a21095612420a9c1350b1600942078013082a4e6475b40c7800e04d4208841514860e3c4f3890503ba077c209853b14520de409b81511492168c0a987fb069e08649a389a9018e1e4c0ae815f126a2b1c4fd41dd920a104420a838f13ce0de409b8151149223440ee82fd02a71eb4260815285fb234417e85a30ff61e4c19d834d02be0bcca0a89fa8923119490a440783ce0dfc6a543bf8822104c1df433d8ef250c219dc93511a2057417e8792829b0784207841503024cac2888065021e15540a693650b6d05462c28802800f07e4003813511d62a740a89399139e0cec25c88b686774e644e7841108263ec45654151826a16443678139081e10543bc81e11a96548c343957c800f2a740038151120a0bfcaba80e285ff12e425588a91556)) (q (ReplayFast.packedGroup 6 0x24821a6c1170dd6252c4fc892105ca4ccc19ec0af097222ea13cc33b022e05cca7a833d069a09e40ad894b13f215d43104279867605cca7a833d069a0dac13c8815022e07ec0ff877703b24e2417282c51296255431d944284f30cec0b994f5067a0d343de8279288e27e213cc7bd04f2045c172944712a909e62be827886d7045ca78896b13061ddc9c486eb02b615d440a880d101e1ef43ff8873253e4ff4388832512c105c608b94f102e10d360b993af24a509e63bb815b04f10cf619d817329ea27fc19e815b12b6045c172836b069a294a1b5d3af11ae256c08b82e505fe3d84034890a869b1df413c433d8aaa0cf44f5834d0ae6294a1a6c20103fa16fc0db83650ea616f219ec95b022e0b940fe954286770cf44ad833b13d608040ff83af02ca24ec08b821b05ca07f484783cb13a90cf610081ff075e059419e834d079a24621a7d4a921250d361e9833c8697001c2f385e30bba13ea19ec11706960cf410d834d127d0d2e10081ff075e059419d8135022e27844a4891d05ca133219ec1fd040207fc1d78165067604d419e834d06960dac1c690a0869b08040ff83af02ca04d44a9890f0eee0764097434b840207fc1d78165123207fc10083b10dce045c1a5857d069909fe13f92fb06890d3617281d927f50d2e0fd8135040207fc1d781650cd60cf608b94f112fe1334488433b840207f40ff83b1075e1d6cabd42ff8032004404042fd879226da179c24f20290b8e10081ff22260e6486a41af9062339c0d742b9840207fca754259878225aa0fcc5e7112507ae4ea81dd878226da0d7c8cb026a22ea0d1c3c12ad9045e08b815f83fa07fc94d4117835e057c0d18117252a49440ce9385134e07740fc957283bb057c08b9295033a49449c289a7003e178c2b88559135e268c5cb8475275506be003815f0346045c4ae85e703f6178c2ee81ff252a49440ce8537134e079c255899b0a762e5c27d89af08d604d43208571221a42144c9829905c5057e0d1811712ba07ec0ff815f054606bc14c8520835f07ec0ff8c9d20b5068e08b895d0792263a0afc1170402007c2f181a3122a11ac9288ca50dd22e5c4c989a7133611d43be81e709564eac4d1815f0dda13120d1c11702e64a5208bc1fb03ba24540ec8117034626bc3bb83d3025e268c09a82211325068e08b81ae825f07ec0ff82c50c76068a08bc1dd04b2001c17e81eb134e4e143c481dd122a179c100802303f6178c2ee80110c92162c397858124f2267c0978425131e268c27d84e11336045c21f84651fee13b47f841eb85e6077448a877d05fe26bc15c8993131e056c0f5882885ff0774380825885fb07749294259935e24544c783eb04b204d44d142f383ba24542aa8573134e4e1492941dd85e6269c0ee85550a6d0bce0ee855505e615c42ac89af13461e0432486f30e710bce0ee83e50ae226ba0eec1d313260bcc1dc83e5135e263c0ee80af116107760f586eb0eee07744078873261e1c444d58691133e513c4d39573097618544cb42f383a6264c0fd81ff015e22c40f187d9134e1df425c85b910ae21cc162863b0c9220c44d742e38dd64fea15cc20103fe0f8499f425982ba15a412c88e683f3263c0f5c37d11cd0776a0c88e683a708040ff83df023106be0fd81ff051d05c60fe908e826b05c409a41a58e2e1cfc38a418386020eda0c0c0070156058a0bfc5f708aa4dda0bec60104c64c8a0acc3b3075e18d46af4157abe23c1ca2d4153833202649eb414d9b2a2f342b48d8c827f04fc89d914d08f2450209fd14922a611fc89e413b800e1be437e95e6826b08040ff86ff076d04a609483cd07962f8a094cd3d07a62ed2084c14b1ed5038e9e581c11139031e328813a810f15ac966401b8efa46fa009c2b70751001e0c080070036004c30a8617010d009624c849680431afc1b14007826a031c00385e5004a103c009841108261054071810914c60084351813f029a4f7c2c18a0113e61a2c8f4847902a613bc0948ff6829b001c010813f02ae1e249d9859a827f001c0718021029a05f2010c10914c6038c09a80070bca00842f08413082a1e0409f815902fe4f7c2ca941b0572066405782910cb219a4a698ae682ff27ec25589f282b305fc09fc021002604fc9cc82fe827f042420781a514c604d40038a1702b212ac4f988c3030611e423e92030c92588c1f181e9027d060e0848a6302b212ac09a89f3034a038c00380250026060a0acca63100606940718135000e009400989fb02b2060e0f5818328160db20d2c0e30aaa15ac2af8115100629220c1c40f082610548f7921d09da48a2084ca710042004c084834f14c6038c06380070bca103c0c186a3034a1a2c1719548834b29342328a3083070694084417f8b1e00840098a6882af008400993850a6e02d208ac5552bd504260718007021215544c688030299042609a8413082a04249ef89fb0306105420993df24c629ac37996230bca001c0718157026a248c14b811502fd060e071800702fb1794351817c82ff1a9c8ad4109826a298c08488f908ca14d2084c0c714c605643bc85b310b22214071810902fe1194aa984e682ff031c0718411082a278c1c7833b147d056652484651451042606384c10211054e2098415243e11e4916414d85fa15dc0ee893c822b04d406383b9268626e41f0896481c7) (q (ReplayFast.packedGroup 6 0xd2e04b834a867b179c19e418382d2060a106c03304190e666f484ce83eb035c0fa438f83ce10d217cc5a905f10de6a7881168027025c009403b80763c5a1b6c007058e045c9a8436b83ca0fea1a7c5d914bd0d361c48cca86973884af04347871234ba19ec6c316a90cee2268b9885ff1ddc3f042fd86fa25b2171c4b92b1903a625d80e8855b1decaff428f84b6558a116c22d02e20a5c23581fb03fe002213cc025201a40a41278f4484b34efc818422d845a02bc9d78982845b05c407083b9022e18840578571131505c607083b9022e0f940b882590dd22e5c1168271130625cc0f387e30efa205442e84ab0b7508b612c86e90402505407083b913f2079c87a8201282a2e5c374822c84b303841f292508443045c4db827112c105c6121801903f607f40ff801102e2406484381d9849202047ac41718402505407083e50772045c3748b9702e208840ec87a712e5076610094150dd22e5c0b88221040a0762110c0e10772045c4fc8a2706f6386c3f387e5100220341b683fd0e7e4ec20ecc0e107720ab20b8c0e10772045c4e687a7137d038608b81ff044209640708271219e045c17080e184420764070811704f22e5c9cc8171130622bc0f284b905d243d213cc0e103f607fc14780e103b2178c00f84752756088408b81fd03fe25cc4bf846521e642c4164912e84b309640b8925084b308040ff80e1267e08840ec8117003e178c3748b97015e27e423a822d12d64eac17089f70ab24cca116c9f9095627c2067c0cf1045088611083bd077605c44b040878972021a110c20103fe038499f817105fa25aa0f5c2e90809077647689e883b34a5407086491fa64a520b8c1ff01c207ec147412f85c2045a070c0e1052e045c0fd81ff05c211ac15140f1805654a2070c20103fe03c44c580e104b20f4c1d7816512210386078898b01c204bc2f389610d4a07640b8412f92c20f340ec86e102e1038607086172c9a03c6070812f01e207f40fd826d0c2e07740f582ff13a907ae2f3820103f656a20eec019002202bc0d1c619010504be07080f103f607f413694710486080400c85dd034604bc0ee831503d6423c8958341068a1f1c3e9822d225a11742248441044107ae0d180e101e204bc0ee831503f607f413694710486179c100802303d642b41a287c70fde088419f844106be0bec85a931709ca151422688832166113c857422191da185c4f441eb862a090c08b820103fa17740ff8341059243bc1a287c70fa61fbc11682fb21e243dc22e959d06ba26ca0eec11703f607f40ff8347205504be08b81fd03fe32e488b40f18046004407889d5025e24ec1e581271216044419d4171822e07f40ff81dc825f275408b81d3015e27fc46b83bb05d20d340ec913903f2294a078c12f03a603c41e681ea81e304bc05781d302e61ddc1b381fb03fe0b1431d80f103b205c4375870f1136205c17192fc82e302bc0e98173022e22ec17493d9227207e40b841d98346045c10081fb03fa07fc1a540f1822e26dc45a80c105d2078c078941709722724a6489cc825f1ddc1b381fb05fe09e40ec812f067a272409a8221136d0cf60d181fb03fe0b1408b820103fa0cf41a5d25506460d1e80e82c920210cf63bb863b16750cee08b81fd03fe3ee47d782c91f5509e617f81a30eee0d9c0fd81ff058a18ec48c82790716247417182f525fa2484407813510e6331449842799232045c2f381fd03fe1a9413c893685ff0f341e9891885c7078c0ef88a7015e236a165c20103fa0e2c23442798d1a077689c90b9059243f20d1c117040207f40ff90df22220b2484f40e181c20cec08b81fb03fa068c17281dd059602bca7a82788597045c0d182e50676179c0fd85e303fa17744c5896b04b21ddc8478e872056091c1ff8815101a0b2c0ef960683bb068c070833b022e0b9417f94f503ba27fc46b82e309721f6452942e3822e0b9417141dd879a077217fc1fb03fa09e6847902b04923d84a3894b12261068e19d8117058e08040fe81ff12b624fc4a583990eee09e43dd88ab211e3a1c86791110182078c0d182cd0736205440681b328d204cc1a386ad06ca252213cc77703f602bc48781d9044105c61b589f881c30cec13c80e102e207ec0fe81ff06f20cf4a7a8399015e0b1417f94c906960d3c81782491ec90cf69d7837903f607fc162912f29525324929417181c209e419d8117040207f4a78898b127e24444b58777078205c410d8967088225ec2d2838f115e078c19e956c871f08040fe8117127e05c410d8967088225ec00385e70046178c2ee878907ae4e5c4bb84e109f625fc25f91c881c30cec08b80e129e2262c49f896b13061ddc1e085a103ce1f8c19ec815101a0b2e08b820103fa07fc84790cf2222086c16682cb0736259ca3481b30d5a32f2070c279067603841bc833d14a60f044fc433d867a15c44ff83bb13a90cf6a7a80af0efa079c08b838f07820cf48ab88ba871f045c46b80c1071d0e664ad83c112950e3e25c93dd0b71038613c80e11276294c1a6c77d022e02bc46b84b927b1038613c8379022e07ec0fe877706da205440787a110e60d341c78399015e15c446780c103c60384847824920550e662b88932871f15c44aa4379822e0b1c17287bb015e243a1b6c4030fc649f21a6c77704f20cec0fd81ff069a19ac389436b867a) (ReplayFast.packedGroup 6 0x71468e8ec4859f0dec1be8b0c84f7073c0e581bd038a09ea166ce0108a23bc2165ce4f065a38aa15cc5ad0b5e044a13dcec51c02052c715427983ce1acc2af4273839e072c0de81c51d8909c61908e4e842709c42d785ab042611c47844213842609c623d8f188443317c3468c5c8427084c3158f08843b002c940421b9dd6388c75542139cd6084c24484831e05084e788847b1e35081e1c18afe83f7077c48941f9885a19a430884cc83e31e049c041d98eea4f1a0e9c3c1259506ce00692ba835f00d49b541a3a6d2571411e41718eee15f417e41358ae255ca07bcb031f1d02160ef877b2ad1020e17482ef182d01a607a84ef098d00660ff81fd0bc607ec08b8085010605c40d782e701ee258400c89b30436421c80682a10c96426200cc20103fa110404280f712c2020c08b81af05ce090c2f38201004600640fd81fd03fe004404088e900d23d747a28f591e9a081c110827104e608743b6813509c63da207bc08502e227540418117035e0b9c12180e1077207f40f187772ada205440681a3136e03dc19f838d06ed03de042817113aa020c08b81af05ce03041218201003207f400889b3088227142d280f703a60b34a3486ad06ca04cc0d9808111d20e6c0348f5c83a7020c08b81af05ce090c00c81fb03fe00440ec901881ef07f410089b3088227142d287e513aa229408b80c10bce07c40ff908721160b4413d839b0c9e1e4c09980f7077e0524352909b0cde40d43448692834704d40e989c9075224620b8c085116a020c08b82e7034602140b88918834705cc92940838106045c17481ae8107021445a81a30c32021404184b71375020e30c808513760064008808311d201ac7b341af810a22d20d1c945010b06bc0d1808501c20804011801903f6004404082cb042607e446f895704f20e0c1ca902883f307e4127839505710b2e0d18117058e17720d7c785035e195c33480e1058649420d1c61703450ae608b820103f607f409082b90592403c85583232139068e1658391003200440d142cb8c3207f41008441059603841dc80190022020c16788f314264c0450342cf810a03841dc82cf11a6229c98088c8859f03841dc82cf00d6241c47e81e325ad0b3e08b82e904250b2e00c801106ce068e0d1895e857308040fd81ff21ba406c19190ec83f308040fd81fd03f109e68b0832306724a9c7da4213840207ec15c4121840207ec89490290646443a042c1af0cae0b3c0908085022e185c17288aa82430bd4042c1af0cae0b2c09081af0032004413c8349010a084a1a4c6570c2a0b3a109c1fb03fa084a13cc1af024222ac13c834912b509e6070872d0e4a49e2090c279035e03842f3801f0bc6195c3c482cf24f232442de81210afe06e43914279835e09e432b82cb8c2e0b3a13cc1af03f607f40088657059e1854370955b059609e445584bb12990b2e0d78657059e18544aa837b05950b3e07085e7260658d435242cb92aa233c0d780112ab6283c2cf806d0dc23d7a15ccf451ee23d720fcd08b201a0c8c84d41afa4a2494c0d7811705d20b2c07085e7004600441f282b92846532429b81f9084a0b3c270819b22890b3e2568a1a857312b425c8a26835f230416584ab119e1e2492981af116a074c45d840711ae230416585e30022508c9cb81f9118a1094465869123e232320d7d253080e235c46081af03ce1f6446741af915e1ddc16788bb026a0ae446587510eba06bc2aa855b0a6e233a0d7c777115e04bc07083b90806203c439945f035d101e46082cb0956233c9cc9252859f03841dc8117025e09c4167840287bf08040fd81111f823ed41918f9a85970b2c92942f585d2045a165c2cb0bb603841dc82f52336233a17ac0e1022e0d2417a8a53144e0f8c1f289f9130609c43f48e1b08c61f9c9d588011026291a1a4c0e10772045c3bb93d885eb03841dc919a8597176c08b82e9025e038408b820103fa233c45782e507be0f9445588bb11ae22d437582f51172110416588c911a61a3420342f581c20ee408b836905ea0d2492445dd85ca1eea2edd2530f122afc07045d980be527a2eac0a30c6e0a422e8d05d064a40f22dfc0d7004d16e60f28c9a8b6f0df496545b5816202a41ff45b3812e3cf22d1c62b0bfe1164211800b001a112423b85210a6a4a3a2d0c2672471132607a84c88b3f177430e458f9f2e47fc22a92308b0b43047aa84552179160e37883fa8af707cc3c84101808a0404282812c8ad3180cac5455f86fe20e4a354007800e1d622aec0070e99155e003869a8a7b001c6a343dd800e0f7226ac00709a904ae003812a886f001c21b4539800e1b5a29ac0070ded148600396368a33001cab8426f800e09ba0b1c00702c5144e003952a8a07001ca9f44fb800e1aea275c00727cd139e0039546899f001caf344cd800e4f92262c007104d130e0038cfe8983001c67744a7800e4d5a24cc0071579125e00394508923001c32e448f800e4b5221fc00727c110d60039354885b001c99d441b800e30da20ac0070cc1104e003873c8823001c446440f800e4be2204c00725c11016003926487ff001c93343fd800e4972013c007004d0fee00385ea87af001c942863502550efe10081fd0cbd0ec60ed8b3283d7078c0f543af8772240a1d4c3d309990e861228498873b1bcc6604177806605da1a6c77b0699)))) (q (q (ReplayFast.packedGroup 6 0x2a122d1c5a323b119868ea847f238d197e8e18f8308a246ea32ec4fb0425190602080b68c7b0b2c1fd85fd0622192a313c63d0552190431390808c270384309465185d63042327d0510536407a320c63d0536189c3a190248c7b415c313c6070e860a9c15291de8c0f0a943034625806a54122ebc03500aa0562146c33120b905666af80970bae05641464545865a1512310c2ed05c22a9a309c48f0769181e14c90f88c0709cc12045f3881a02da2f7c0e10c22199c2f5c2cb07f51316154908082b30384013824102d20c040ac428b812e0a346af80e1006a01dc2628159051634722f4c0ff004d179e3bf84090e6517961968331207117469189075054e4542145c3010516009a19dc33b0ba117862ec83628bbb1c7c18b4175809e05d22edc32d0662420a2ecc7530ec619a22e6c32d066241ea258c2e515610cee19d85cd194d0cee19d84b11969174654d8a9e8b9b12cc656402f8bea00bc6fc45cb85d22b4a2e3c6bd2c1d04ae095811c85230a44aef82af132a10f22d9d1232096091485345afa0ea48cc191917a8b5b412488f8245214915be2b791508b570ba460a45a9849609448094259a20a09622d2caa705ca2a122d1c3391fb5167e19c91e0895f31f464284af18fd0c36168830c8b2f14d42a8458387e604ec0e5457f86660cd47e045698f060ce419091808abb2e9425884bb1891156e1a0942487b70f6c81b914f08f2450a286d3a71a0d13c609e810c863312ec00d42cd83d20b32112c2250ba23e8217ac52119b5083e18c82f482af0c8c6f5411b80ba01640e2406989f200bc2fa820f02360dbc3e38773106a055c336806887570eac0e24325864a524a277c60102fa199c24783fb0d86072a271c71f0c95138619c952088e711d423986330a9d0b5616a8d0e819f1d8c30380cf088d136e95a8f48805300a42ec44c980524daa0d7c029035d131e0148568897f00a42c144718052168a1ebc02907ad119e0148760886700a4313442f805222f220dc0290e4d104e014855c881f00a4a39440d80522ea2203c0292bb5100e01495be873700a47e2434980524b7a1a0c02929190c5e01494e4862300a443d42d180525022166c02927e904160148104859700a49f642b980524bba159c0290de109ee014841a84e700a499042658052104a10dc0290dc5084e014840e83e700a494241d180524a3a0e7c029258903ee01480fa839700a43b741c5805207420dec3871d01047627d86e481eb30fc6078c431872054462040f18052061c9384075805217642234043805218c41eb40299cd63c2401484791e3100c602a8263270d00a67789471039e06f407780431de23c6470080291c9e00ac0f9803104263cb4708949b1c823ce479185f5081a19b40208e6b249a3c24285847d1c563ccc07a95d70b663b5c73b86250122217c14f87c701e2218c3c5842f1cf9010e78c85ab0b5e11e4792402984e209cc0148271008648e413d40439c0200a40188e9904ae2c22014c02904e2072c3ab87650dca347412e8362805300a41098f2d09b609c40e587651e4601d413d804324720d8430b82d080eb00c42d685ab168e2d2c25f8b488053380413881cf039606f40e28ec504263cb426d8f2304263cb4284821b0a1a00a413884e500620474025824f1c5609ec07a8074823b09c41098f2d0a1a1424014821b0682139420680310b5616bc715827b1cfa03d43d5804d023a17342e585c70bde1e8c799878d106a1e2c6f084330992119c784421b889a0ae41668f00806300c415982cb06921da40e795cf04ce0b6c41b800b270e3982018ce990432073c3b482dd05660d24132803104ce0852018c21b049a0acc16583490b420c5c01885ad0b563ac46fe85172b9e099c1888e7684cb0acc1a482651c01086e15983490b420c5c01885ad0b56086c75c8dfd1df5086e15983490b4238ac01884f109f2086a1bbc50b2a490d260188eb1069238ac07f82cb04263cb40cd92ac86930c5c79c83391c9d0c5e16582131e5a1cbc15980310daa3ac2165c2cb1c9e0c5c1098f2d0692143476b83331c550d2615986e10062502c758434184263cb42848ef0862f3ce476b82cb066a393a189c26110310b2e159827184ce58ba018c031039e072c0de81c504e20c7c18e831b05960c4c76242cb859638d2189c6e11c9e099c1ca427184e23b5a159c03104e509c6159930904e10ace76b8e2b00620acc18993091c7d0c4e15985a11c9d0bee0058d3a85973b3c2d08e568567084c796859706463ce2018c0311d31010e021850d25b500c616583f9056600c41b3875f039607143b2803f2612085c15a88371c260ed412e831706c6522475342cb8566084c796850d0b5216ac76e42b383960d9c3b282b304320d8c3ab86e524b50ace01882b325d6501412e8e6706623812159c03104263cb4165833106320cac15994131cb2396c07f819b26150ace3b481cf1c0a384c12e8601056620dc16d800b04790b2e0188769039e399ca09825d0c0238d441b832900163b7c786823c806300c41898e4f064e0d9c3b281cb05960d841098f2d05f61cbc76b42fb8cf2084c79686a90a1a38aa165c2fb05950c4e1968e4e85f70d9c1098f2d22fa165c7518e3b0626390a018cf39065e393a014c029006200b46f240299c3200a46f942f586820bea173c60113b50b460e781cb037a) (ReplayFast.packedGroup 6 0x19943a187bf05c11f16077947101891efeaaa8b9e8bbb577c30e85dd0c951c4606487110e7b0a5c97591088e23032435b829725da025c05d803502951b5e07580fb07f91abe20186a48d1f2cf4a068b648cdb18041cd46038806101c28b45c7ab82440a2e2c6770b8d0a9e23f92228297136c153814a8a870d741af84050eb61b1c04c863889ab4f3401341cf8ec61d54372410589aa031408241a18bfe40fa097c3f30396073c39e40c98c324a0c3db82970c2e05bc00381a10192098c135807700f603ac2a187430b8a065c06286eb025e104c35745c583420a5c30b816f0192098c2a18743000e01eca978311a52a088c170c001062103260d086670c324a0c14b861702de184400380ef19d22e7c2ad80c906ce09842a187430b8a07a405580a5274e341c097802705c2180c1f483910a26191433646038e7e060c36b42e1974604bc00383b919b61ab417081df1f1a33ea2e2c2970c2e05bc13085430e862e7c07780070a8b4a5411183108193068467480ef0c324a0c3db82970c2e05bc308800712be09b41f781e9014a06740cb9509272603249d387d71a0e2e8c26d82990d1d0fbe5cf80ef19d2156c33386192506184430b8545089253e468394d50b8a14bc1f7939b08221914301866d8d8e07422e2d3af07721cfc1f887570e5a1cc421a84070a95151633386110a8a0fbc208866c8a8b1cfc3df81d08343186494187b7052e185c0b782430342098c03d85430a8a00243e8947a8a8b0a5c05d8097001106863db82970c2e05bc3e281a104c2150ca3d8008887718e429041a18f8a186494187b70486001c14b895f04da086402487d303d202ac052819d032e062c9c9811b004e20140048711262249642e2810523fe42047cb91b1034210ec2a247d3852e001c1f387c58c324a0c3db82970c2e05bc12180070f8a1f461cb8007033a065c1f1807100120e8c017c569005d1f16b1a83f08f7f1484364824105124e322e2c2a720c212048364185a6820a9c90884531f2d00be38885c5248a42048bf802f01e606122e2c2a72086420c2e2907e8e1f1c3c83847af807203bc5cf8ce90ab600fc3d793a6876f1be41db47bba326468c22a8f7c8f6f4c2400347af83d22014b0080ba8f4f1d6c3d345c581e619bc450926d0b89138e21984e28f474184227906881930abc36793ff01920712059d29101662d3c06240b3806a02cc94887a314f51eb602b84c78f02131c0e5426f814a11ac13747ab87e2531c052826e8f4f18e436347a390a60ae221bc035013210dc1ff81050a591e7e37f90648f331e64875829920991e66153955e8f2700043b746c1806a02cc0d7440d881a02ea263c4c708921b0421a4791880e4c5a3c5c2ed2b2d1bb60c183e886230fc41f386ed0c8a1b1c18847878f020fc23c1c02908911cae12b824b1ea9152e28d854b15ca1caa3b9c659058e045c1fb86450f021c7c3b7c6c703951db61758942847f016411f42a5802a0a923b4c0ab02c51d96a8d8c428ec3001c3afc29707e11d663bf83488eaf088c956474f858e045c1fb81cb05ba1b1c304823e8e9b2e2458c8c611016317a39fc6290e7b1be41fd42a580160a92362c4dd0d8a0fea2b4c7830ad257d4841473794c20dcc55b4727800e0ee417687268b7307942dc874715c51cae5e38d831b023bf46bf472985da2ae2393ca6515b207ec56047238a6a2c9a38bc4f909ee47f238ac4c7088d1bb61f383f10e520c34adc46c78d8e1b0c1fd443b8dda0a9c21d47138c66072a388d007054e3e9a387c2a70b1d1c368d882a720951bf604d82d88def18b41fd46f18e620fc2376d0611f4e13d483f46eba1d20a6482546e3a0920a6487346d783960edc16886ca8d9f0e9c04f8e928bdb00fc2f6465f8cbe1b3c7c0844f1efd1b3e2298455236d1b3628987388d7711548e941cda30e3ddc22a918281df06ec0e680ee8d6310cc32546af85c22cd46758373167d047e70e811e8d37192c37783fa8d270bb4a594007800e1a4614b82168d1f440487f847f220d1a2e87290e308f2439a1d8c15b0761052e7cb814b236119ae070878109ce1cd20a5c14b200d19867ad814b1f6518f610c804905a20d6421983fa8c4f418c33091ba8bd71dfc39a44c585d619aa0b1c23f02c610140e242a5802e146214dd5df0525001e2628627000e038414b86590cce4a6c93b862d0c7a14ba003c627052e001c32c94c529fe4e340768466800f189c300866709de0a6c94182a5052e001a154c3d1079e2f4214dc4c50c4e0a6c94d82970c5a17aa14dc627052e0aa414d80410cb25314303464f832a06340e2429b898a189c15482a5052e180433384ef000f02e400380d905a653544be864f054a1a2c14d847920411a2e23c9052800f19640709371000e14bc0b282ca89df038406684ef000d181e05b9509017513be32c938d173e0b2c29744c5854a131482b42a9854a189c14b803509de0aa4303929b268e5412303c607271a03b484084678cb2531401a851907ee0384233840502f91a262e68fa48c0f1964a6294fe8bd7038432c92770cce574c30781c10bd513be82b82a5854e0a948ef862701c20a5c303862d0cb214bc33384ef24ee18f60e0863c89df199c29786590c5a0fdc070860109de0fec1658b9f02ca02e233ed18b06723f2a330d0630cc119b626e84348cd70bb4542466381be)) (q (ReplayFast.packedGroup 6 0xcc0708007052e18441358263268e0a2c3a1928304560fd420982ed271e10340df8613086e0d5c1d38bc1275e0e245954437a26244ac14cc479225d08ae1458263268e1d0c135807700fe00cc121822b06ae0e9c1f793af05310fbe0038e69053e38e214cc07700fe03841768298874f001c814829f21990d5e0039031053e4352115d28301c2001c8988e852056445c847912b24b608ac3e3878d05da5444a6a912d225e113c72a42ed81d603b4a7c853b05da10dc33d428b84c64d1c1358033000e0a5c151828b22450bb6a7c853b0cf618ac29042938c8a10243b7414d8e3e18a432540338c2e1a44019412197da0532019c2ed0c320a5c019864b0c564a0c0038297024204fa019c2ed0e6218649418007006602945cb87d7027d00ce176829700662e7c0778665052615120eed283000e49e4334865325ba0f6a0bac6110c321b24949817507e24a4c05280ab004e0c041f441758f020acc93c8715131100ce14b8039006504860ce86f080674ebc03f928304d60a4c9c680310486001c09092690cf653e48a89033227e451c8919097165600cc2fb85f902e9048614b82ed0cca199c135861100fe001c090864b0c5614ec0ee8e8305323a3a0eec2970c9618a42ef846b01d603b403b81cb0f561b2a090c2ed0cca01fc13580070e5a1c7c1ab8007052e4a540ee8121172e53dc88f435780021eb4a7c91510532448a176c29300110bae1b983891aa10b766d7940d1a210a665958373071235442548d5685270a5c1498743268e098c32c81ff2a120fba149c293268e0a5c13192b12a121e1a149c2970532571c2ea829285331a440ff8007052e025ca3d83a30532098c1fe931f1a3a448a14cd47b07460e9ca48826d05321d4c3c083f119d207a41b0866c853357843344293800e452c2e8847d22bd05be34485cd065e4002098c2d1099d0326b0781c7104502ce3638360805f4a441364007816605bc00380138c2a0e52003c297000e0324059802f0cca5374a6283f705da575caf581310c82199c00c84c51a0e17fcae4801304b505be14b8007019202cc017866529ba53141fb82ed05d6575caf58131169e190497586670032136c14c816f0c1e1184009866121d1004e1fb86cf0c5a004c01483fb0e9e1374979416f852e001c06480b3005e1994a6e94c507ee0bb41758b4f2bae57ac3b684c5096a0bda059c02f0c2e0324003866500320a5c0b780b304c2052c37e8625253502ce14b8007019200bc0b794870cca53145a7861901664a0c30b826d045e0a4c12d95c91a0e1a4c2a190e90532136a149c297000e032401786650c3202cc0b7948704da53145a783f72506184433380190c5a3a4c00983fb074613742018603175e15a4aca872882df0a5c00380c9005e199430c80b3250622cc3108d0702de2d3c00a9601100905be0178743052e05bc2e395c705ed05be30c802f0192001caeb95eb0f1612d4310414b838e0d5c16e40d18526574c30080d0805f00bc14b92eb02de1adc0a58009000e0fdc00986590435052e35b816f052e00bc97580c9000e0bac30a8659011253145a7814a8d834f4493b416f805e0e5414b816f005e4bac06480070d6e0fdca628b4f05da052c17542ed90a61b02175c2ed01920bac52d46b7852e00bc06494dc8c4b0e4414483a30bdb1b1c1b24185a61209b2017c02f030a098c14b929b01921892271c6170721061630c802f0bda0984a0e861124ee2ce40e3929b09c60a5c003861702de19a43a987810ba2061435b8e2d06c91ade30b861901921c9a2f6c6190c2e00bc271800701920a5c0b794c5169e052c2a192830e1d150e06482ed14c9138e14b80c90c2e05bc2f6802e816700e4a3880b2872f19b4136402f8192185c30c8621052e05bc33487890f161e0412187b7005e12d412c402f800e032414b80971abe51ec5a785df072e0e8c271819d0d4a00ba271c297019202e2111c253049a405a064c0c907ee088c32c8007271a004c10d854285c338342cc429180f24f3a064c223052e0324975800705c2199c33286b70c2a1b749418291032e0314271821a85231d5c06282908d6f150c11142918c1a4a541484651857257f2170c2e1052e03242eed2eb0011150e064839485c3088c0648007052e004ca4895e104360e52111c223019a0fdc064829706f2001c2a18223271a001c14b82e10026088c3a480cd0192196433394250e9d150e0f480a5031602ac9a386010236058a170c223052e001c3c392b08523160c10983ec8447032414b92eb000e088c01e8197255202eca12809701324e1c29d8651052218540b782e10cce1d84398871f0c8a17741a3c00103950b8614b816f06f24bac3cc8543111d0a460648297000e088c0cb803d0176026429d9425250656c4a9d88051a0d088e06486b7052e4bac003822303d206749c295c30522199c332874305c218549db95b30ca20d1caec871f0c8a17743e281ca8bbb03249c295c3052e0de4363888f09561b8a1a3c1e1000e0ee41a3874719750d1e00383b9068d0b8614887430192199433380070446067414b837925d64a0c06285dd0c1a068c170865d0c950b8606493852b8618ac29d86eb0856501c48b42918192088c05580a5052e0de497582910c2a183c0b781a30cd21d4c275888f0e190a4614b80c905221cf2111c0c9052e0de400382230e22) (q (ReplayFast.packedGroup 6 0x17fc9d3861303d20ef2086c667268e180427740ab818a001c0678169014a4a0c8959131205600cc9c680ab29f2535414c40ab9ec244c422a80ef01ba17fca8793a7211e07b40f4824902fe15d462185b7161902960b480cf01de33a45cf8667018a03840198007052e113430a860f09de1d0c309807b06ae0ef40f480a501560d0432580270c5610cc0868275249a048c1378541030213f42788355263109d60038274821b05a433380cf01de0a5c0628b9f0c1e13bc3a1861300f60ef432584330c5633a41a080ab01c2029401381e927263b4c01982a10c2a001c113844b027e1c2c291819906160432039c0071ec240ac113950f00e60924847426f911e0e4c1d340cf806609bc320822b07de033c17694f9271a00c40b48665000e0a5ca6f864b0c3a18a410d93af0745033e07680cf0ca119060b49471018a001c74282ed29f2535421b42ed82d20314070951100ae0bb2137c22b02d251c407580ed006a199433380c5000e01e430a860f276e535421b83ef01c20a5c769864b0c5210cca8183bd04de104c365422b81da03140b482970e8608ac9a3463789360e4a312c303071901ee062807a8aeb3114621857516fd067e2ac8573170506060708181033d181e5be8b0902921d346828c2889b715c426d44df89be2b922fed3af0b3101d60c580748bef0dcc61945df986a305c62a8c4909520f622b5c5730ad62e022eecc570ace2e1226dc57d1709054660f8c23185230240a88c2688f7001c891446b86f60e1c0a442918cb252920a6c47b22a10316148861502d2031494180ef19d22e7c30686650cce00cc0038297029a156c1a481cb04361af42248d0709b50fb627d858287470e8c8a884b5095231221d1c42b22450c468189095048e447a062c0ed052218549418033052e1efc01a953b2bfa02ec15c819701890a46188816900660a5c1d180a5015607a40ce814d0c9611ac3f6862b2bbe0a4401386ed07d911ee8a5847b22b90e8e3af831182d219141888b9725ba0e8ca0d8197271a0a5c3df87310e5a00cc00383950bba33a4077855b270e04fc926851507da4a5c1ae45dda8e204fa1f6c033000e0e4c4479125223e11ec88e4311852e0e8c0b486650f7e0c421d1c16900660a5c297874307c61dcc9a3942511c10aa607085570e690a8e57d8b1907522c4a02fd26906c613ac02f80990a76112a067c2a902ca033a12cd34120e907767ad845521fd05a60b486150f0a07720b4c00722be096401981692a1e4ac43c085df08ba2e7caa09509271a4984113860f000e0a5c1f683db1a824cb41818c6e82d309642ef860f00660e8c2ef816908be010412c8097054505a614b816900664bac00385fd20610fb63078033000e0a5c04b80fd07b6068c020845f0c0d05a612c85df0c1e00cc0b483a3a71a17da0b4c25902d2025c2ef845f00820a8e307829700660a8405d41698bbe0964155816908c10a86a8481a282d30a5c04b935f043201240fe85df0c1e00cc00380ed01d600c415281690bb21da495982b307da44ca12cc03304b20a5c312425980660e8c020829725d60a842ee8007052e0964151848908fa4364869819d271d17760199347052e4bac00385d50ba211f48a543a38bba0e8c14b80330c4b4bac00390328bfb121c81643a38bfa07fc14b9491012e4d1ca3d85d502d2177c22680dd05561224243847d23de3e1c85d91b9033a4c6c1d180bb22e600f41908fe48c43001c7b541698bbe00cc003803501da03ac03c802702d207142028393111e448a2fec29700664bac12c8297268e175400383da8bef0a5c0d145df8bbe177614b80330bb9177e01995df052e357c2ebd33d268d173627d84cf08061b922e3c04d009642ba2a2c3f507f61b1c16895ec8a8718d40e545319f2e0954840450da22e40a4155912689b747dc89140c7984a30746048c29018e308a262c44108cf5794744414587ea05121d5cb0906fe2c5a0a2c14507564a4a1e7c23d09350ef61e7853085d717f436540338d2200ca14fc235052505663c08734819f0f441de8d608067185c019407b800e44ca034cfb9067244e2019c06900f600cc06e8243000e0a5c30c861104c24d1c06792830e862e7c309807306ae05645de81e92726535413ac275205e11e48164275800e0a7c869847921a1056603d86192506001c99b4073800e0a5c898902b211e3d84895804b08aa17dc03984e5090a11e489a912f290209d404c862b29d24512067c61925060a5c0348261268e00cc00382a30baa0f6a034c07b0066038413686190c22086402480692506199c33284ef173e33a43a1861302b20bac119863d052602cc1b0862b019e1036683956485d70a5c18394ad1a0e2ef20accce90cce13bc332928301c2001c14b91312256056431e80b30c560a620acc307171d01a603d86110c3209b40198243000e0a5c151809726be19a43c082eb00d208cc11781590baa02ac020853b055257946834069800e0bac14b82a3012e4d7c33487812a820c1c154928300d10c1e5cf8219009207a4a84866c80d32e7c10c8049000e0a5c2868d0703d2109caf294ad079214ec6a08637265a0eccb0483070cf234740a492ad225240a488c8fb700d24482175d131226e4a0c243912a8517457c155903280f7185c03d422b88ce175a03fc2eb16be0dd45a8407b81d603b403d807700fe) (ReplayFast.packedGroup 6 0x4401982730c2e2c14166829f0cd10b3630b803300222c140398273059a2fdc1b991a2853f02fc5fa837d223d09ce30b8033002218545fd84b51281072e3c08219009207f414f410d8d8a072a039c07304c20432137c503043502ae29d9393172e4e42039d3af021a185c1c8827304d60d9c3088ce900e6038428980750ec6199421683650cf2056203ac3f50f020a4c334407387ea185c30c861100660ee403983e70dea01d430886192506509494a8a790f0253e432b84c724f101d61fa896f015609bc3568441060612fa039c3b9006607a45cb80752506568c683807284e74ebc08683b107ea185c30c861104d64d1c1b3803304e60bfc108831105be09d613a84b52a350b7e6688207199d09ce01981e927264e9c94195a306f209cc16f951b1a0e559a1d8c4e3021b0e541d8838d07ea00cc008893f0dba1b84306850304264ebc0e881592b4202fc1dc810c876300cc0088bf5160a0d9c60383b1180a1a34369888910ba1a544a043b1802200cc603838d17ea0d9c3c28615275e2fec16683cd180649e4a9b8bfc87432c7c4358b2e85ff0e8459642df98e6334465a8c850d1a077c16f82ff28321d1c40a958f1c110e8e213863e87432cc4abf8afc85bf0f3416f4273995e052466983cd04e50de658e8b31165a0f341d1421184223212188cb93196255fc6564245999e324c1a081fa83471e0439c412798e631d44358c64804b00941d0825304a23d3a068d151228e113c89f40bb8b5a16a4188407d823608f201cc64122450046121807d002200e4975812680fb01f412180d1002200e467480bb0cb219540d1824301a2004403e803919d20ec405dc78107ea19a4307829303fa08041ca835c80734ebc1218039253a1964a528033017e1994a38856f22be121c89f4039806a01f43c0801101a20fd412180330cd251c401c88250c8a53e496e83792a76539ca5c8e792b46146405d86c72756106c09f83cf07d2119485f824520d50fa61728c70879f0b946354379848601f43c08011104a53e4334803901a20fd4019860f052607f44b98983095615ba03ec07d0cb20de467486550022034412181a307631d8c121849a86f301f432b8033017e194c96e866528e20f6a150cf9520fe094c8ae4127a67a08b203ec2430022049c2eb824300fa33a406883f5173e156c97593870459049e03e81270c1e33a406883f5173e156c12192eb008208b49c382a10b4d049e1bc954109261764307824300fa4bac6748b9f01a20ec49c693472a12049c1e7853b07b6118499388f720be094c69243cfa62257e4996412780fa0ec40668ce9024d0ec61bc85d90c1e01f467480d107ea2e7c2ad824300220f3a111c2231eae09147a543798c1e01f467480d107ea2e7c2ad824325d64f0411e822d8b82500203ec22d006201540fe82430022034499e80cd07ea01f420985a68553590c642422d8022090c01c842b072a16ca008c0d107ea090c3c286bf0c2a18341d882b3045a00443ae86590cca0aa45cf8ce92bc20efc2ab842d254606741f383032b71004606886bf07ea0ec4159860d04861d6432e80e106f21c6c008422d8d7e0fd4159860d0f0a00cca9d94b9045a1974281842d24f20aa432c80bf294a2654b2083e70dd216da1efc42b0b650ec63c2824301a20b3430692b10346034416687850cd2194c1ef8ce9077e133c95895e1006602fc93c83b087bf00cc12180d10c2a0b343c28669017e194c95892792a7652e4a528995099e0ec6b2083e9275e090c975861500660ec4ad1831087631b842b79161206644cc19a84ae859b1afc3c283f50d6108b63c286bf07ea10cc33294b9099e0b4410fd5352bf9049e1f882cd07d1008e5988b2107622bf2008c03300462584019801111c608b4488812707bd0346019844b048603441c9821f25d6171c0be86419efa094c825421f8066034412183930896448a068c24301a2087c019844b0b8d03463c281fd262a4e3432c95ad0e920fb406846338a7634e493c45c784864bac2d9430782fa0c1a2dbd5a322a115d6a7c87d52725112e1c28371163d0e8e1ab83a32ae510ee20186a6881b2e6c1e98cd287df140c0ac83cb800207ca1dec6f502b10a6614c8b2c874f1d7439c43a389562c921abc57116610d06ad28cd086171dec3bb8cd285db2cc41e98afc8533079c3be8b2916362c8c3388b2484eb0f341e58b9c84e732dca9b8cce84df32bc05586b31955091e3ad843a845714d431992d284233224abf8b8c830301240c0824f048e379a0f6c679085906060248ded049238f20b4c387070a2cba086c555273d033e3e58210818b09541238f54815732bc8eb8b92814b0124139407b933a10b2039d51b195900ce039829700664baa039c1690066031407080a50c8a02ac039928300f6199408680ef02fe1d0c2ff818106ad01ce0558169014a1e0406280e1006603bc03986650c2a183c08682930e8609ba039c0ab01de11340b480a50f0203140708033000e0a5c06e902b1ec2199430a860f021a01cc21a81a308060b4484785c7227209242fa925514cd02ae0b4822b01564a0c06783ef06ae0bb40c0d4f929aa09d20bfc65d0c39033e32080ab845602943c080c501c205a4019807b07de199430a860f052609ba052c0c502d2033c0529283021a1d0c055840d02d20314067810d0e8602ac05280ef173e))))) (q (q (q (ReplayFast.packedGroup 6 0x3df4825919d0be211446b3410580f2186400880af018e0844323866505760b0c160938d020a2e7c13681fb0bde52b4a7c8d1d124a077a082c01105860384160864700f2186494180ad014e01dc07680eb07fa04140e5852103c1072e076807904c6004430882c301c2133415d938d0582199c33286192506029c0578211006619eca7c800129aa0b4420186d72076180c0e58298822f46341d090a281df101c29640c78c2e01e2055c2ad17e215dc5f0407985ea01e40559433002102ae98a80c70156004403c86490f0249e41088311002202b4324803301ba113441b93a3214e46c47be904b009617c46b340c78422004403c8649053d02ae03c860d01560fdca86865906161972055d315042201e4008861525061834324878124f202ac0ff8116815719243c081f10bb2194c2ab86e480f3031c447807900224dcc9c6852f056e03ba03cc0c7111e02ac03c86650cae1d7498a8011015e08441a082b705bd01e603c82f5818e223a03cc2f500f203beaa08011015e08440778341853e2e7c8c491a32362249423e9299076902ae00880ad106e02aa188d5df14d9045e2f1811725ba0d5a17ac07900220af405582b7262a0b7e0638211006603748378227214e448c87483a123390b368da9195090e469214fd47120dd03be063821129f2089c83740ab84220c4203cc0c7111e08440638341059a004416180e105760b043239315015a029c057807926b60bd414f80ab234501e607086670022183c2668079173e03bc309840305a2249481d860680f3038401980dd05be01e426a8924859b004415d82c3015e14eca548d1505990d06108801105820c4698a83de818f00443c280c7271a19649b9852f0cd1051e6188373161d031e06383410f0a0c4493c8615250608442ec86690ca61b948fb8d07172a4a2c33b94ee818f0c443c286690ca617641a0927900221854941860d015a029c10894b92a224c5406382f529ce051a1bcc21120dd0d5e34583db05924294854848721450d0610883110c2a4a0c83743118022191c16180e1042219943c280010b990c2e008828527190c1e2fb8b10818f0fec37295990cf24e0c2158c2f018e0c1c83a831522f50c1e3d1831522f2113c8ba42ff870a0dc45a942ed8f0a1b9216fd0e12142445c1d0880923090b364929188855b15e42be8dc0853334b469a84a905310a7e2ef8c4283f718649418011015e184430b93af05860aec5cf8613177e07ec8de86bb1f0907eea8f81fa853334d468d8cdf07b234fa0fdcb5d1a9e07ec6c942758eee38bc97e427385860042122cc4d05ca342a115cd95179a34b469b8d80810b33e40428c428423138c1c641e187fe14b20efd51b155a57520e5c5b10b3a50a49109243218e41fc8ae9107125640120a7d429259504de07085030dc2456a055c5b1096a4ee204fc09f0529021617283da80e71e14008853b24f215d40dd860d0dba074411582c301c1006e657837519150046019801b03a60042011c22f268d0046042801b0022008c3c08073006602ac3088665039601d493480e111c6261c4af897b07721dec03295cc810b008c3c0807300660214055c14f0cd102169d7801b002218640398033059a04dc0ef83b10cca004430c8611004601cca7c80ab010a06ec0a241df8066006c0088619059a008c6578c8b02ea32b435a95a31ca22e5c2b98b92826f03844b38987077207ea008c011006604dc5fb801b180a01cc3bd8b0503be2fec9d6812717fa20fcaf941df802200cc09b8bf700e624fc011860f00ea053e05f9122826f00cc0088b05003630140ef8137055a244c44488810f661fec0a79519063a2fd20e9d5a72a1505163c084350812137200dc0110066185c582801b06fa2fd200dd3af004601cc00880330c2e1854306893f18062fec25a801b2a3602fc1dc83ef0c8a3b040bf40cd8566155a011c023268e00440198273019a32541179440819b09cc0119347019a0f149c68073002200cc0f0822f160a301c6028c030e8a15c40f481d31ca22fe4359814483c300cc1398023078a4d1c0be81e1059a5424188824504ea08420f0c023078a004401986192a121d120a2c145180105d659182ff1959049eaf285ff24d2110a042d1a30cf63df422a92832325008e9d7803300e609cc16f8175004602141bc812682eb0d045964127824e07841858389053e119c934412796360d5c59282990616079c1d14023806601cc139837905be0bb404283f50a7653e42ea85ff024e4e9c6748b9f03d2156c94a844924d2543c31987510cce05d43098023060e0d061c48cce860f0e24669840d173615c464c8ca285bf01cc8d18379250602141fa80730066568ca7c812719d22e7c1f493930ab607f4a878baf03d20c4431987510cce05d40e684b50681049e01892690cf502160428601060d02161bc803304e601cc64a83b1006601cc1398379059a325429d85d507d20194042911f214a439c1648126810b0b7c04283ce87d353e42ff865706f201cc008803327261ebc0f4826d0e890f3e64984b519150ec6ad191a2860f0c1c5c743a18592392a166cc95165a0b341d0437984e600440198619160a301c602820717e90bfe6578b9119150a66744829885db0b341c482df995e12d466742cd964612d45964023965a0bb4011429f995e31d46678cb70ce2331a139c78500e6) (ReplayFast.packedGroup 6 0x1cc22f80790c2a0e4c447906e80f301e40398615072a0212019c64d006502161fa80310bb200441b181bf036e06ba03cc0110cb20a9401a808080e70044044405f82de3f42019ca8905d2304a011c2ef0b4900469d7805f0c2a017c3c2801100e6192493c80790d7e0fd41598033004602cc05680a725ba4a0c0b583670dc204dc1dc82b7271a33a426281130c1a1afc1fa82b3077e19749528d070aaa4b2c04240b380be01e435f80330046087a039c07900be008c30a8073028257f467440738166017c30a8011250601e41fa86bf03a2199430680330f0a008c14e83bf06ca01cc09785352bca060c05782731a0e13bc99485fd02420a8407a418380be01e435f80330046185410f40eb870a2d0a059c05f0c2a01e401183f5016606fc0db865119d102ce02f80790d7e00cc011860d2b5a1e14334954100220d940c19387036a07a4005834b106e2f3c162405f8022029c0568033004601e402f86470586038420283950165017e0758033004601e4674805e83bf122c8a941d784a63e3a0c1c033004601e42ec8cb282d70d84b158404820b05ac0a740eb8022029c0568033004601e408280e1080a03ac03c8011015a029c08280e1080a00cc011805e81d7191c075410580220b0c011803300f2176415b938d006254e2059c0b303fa0d72075c3950165017e2ec95308067008cb178011040201e4019878501d619a421683050cf20c0c30686532c121854ad6954124f202bc94192dd29824ab416283eb2b42017c5cf8553020a165202fc03301d655043c28669040210b433c8011004656b430a865300f20c0c18280af29820b141f595a10aaa0ee4956927925ba4a0c306960900be0d9c1a78ae507b64b2c1224033802200cc01194f900f2195c07585d90306075ca87830b00c217fc26041d78bfe0d8c93481b702824edc224418386a20d4c24d410b84a23daa03ac1df223d00ce03c80eb0066017c00880a7040202b420280af00460fd40c1860f2a82176441b836300ea4dcc181950f07f609ec14382c50772042a0e5cf7b04a64122085c1d7021505e60f084850912465a085c6070e9a136c744810a80eb01e400880a7040202b4202803301d6060c2ec8363004620dc02f8b9f2a8202bc74f9297078e01d416280fd05aa154c0f885991e3a118428a842480eb00cc03c80230022029c10080ad080a03ac0c185d906c64a5c1e38179106e017c5cf95410c1e02bc1fa83b9056e0fac9c6878100ea09ec5d686790aa61ccc2aa81cb03af11ac01c41cb82a2042e08592cb18ba2e1458a834d18a9060e0118079006603ac100933d0421017e00880a7040202b420283f500be1782098cc4f07122c42075c07907ea004432380eb01db1e141008665026103ae00882bb271a01e40538201015a101432386c700460e541b186650cce18042a2405f840203b4075805500be07120b5c38528b1053e62e83891629049e8248797231d042e1be83aa819711ac031c2cf184100ce1ca802380f20044019838b015a029c06580e1080a018c29d8023029e004405680a7080a191ca5486c706ca097c11a8233173e133429a843f09b2153c2788e070d09008e008853b01c2008c085861104ce0b1499683032975018e30c80790066018c0938011015a029c06580e1080a053e13081298bb20d92031c0330196038403c83f500220d540318611097e144c33c915a80c7004406581270066099c16280fd00f21b543089283015a02bc74f83550716459c13580e1173e5504031851b0aa21a0c9448ae5088604a4683854a80c702b40538405015e23dc0b5844300c610fa093c079002202b405380cb01c2101401986470d8e042c1308364821700441fa86110cca199c16884cc819701e40198011015e2c041c5836707720b0c30c826b019653e429d927919d22e7c94185d90bfe09843b8878106ca0fac36a820125520c0c1808643087e14e428d81f51bfa053c572810b024e36fa065c03300220b0c135861900f20fd467485d90c2209841b2820103060acc03a960909824a2c06584c2830701e40198011058609ac67485d904c20d9495482010c22550430c9283056e0ee405680af07160d9c01183eb1e3a0c0c180842d07f607e421f84970c721dc4261846325d2190c213811327aa053c0c1822b0b1e12249784183a5962c042008811102a1ec43de883303060b7434781cb1a6a4f8c66f41cb8ed6081c5f741839656060c17e8d2d095234d20c1cbcd09522f62093c1270d1a2fc45bc834d1b95049e2008811110a1b44a1c87471b96370c2b281d6821705245db8d3f1a922abc5a6403380f200440198647015a029c161833d01c21334363823509d500ce03c8011015a029c01982630bb2041eb1584ea80bf041c21f403380f2004405680a712be101430c8611006653e42ec805f28960d845d7810b087d00ce03c8011015a029c4af833d085a18441fd8619250602bc121803301ba049c108823304ba10fc0c182b701fa18d40e581f107b605ac1fc8626839746747be804d0395060e2168011015e0b140f8954103060faa108c011015a029c20285e083f7154c27e8596820b0f8494b8794818f0df45af4079818e347403c861925060044082864906f1045e08b90e283c3469c8c7848b2349077e89384872231041603c86192506031c10881051a3a41ba0e5d1b12326)) (q (ReplayFast.packedGroup 6 0xe245a641bf86fe2dda0c0c4d32969051e14487930d8e0eb41af412b8d3e0fea062c5170a4a0602021c23905e607b402140bf85fa296a021c24f0256031411d82f30c2a004400c82cd0086514c35f84fb23ee06fc05f83dd02261064125814727b6479c21485ab1515010e095823b05e61834008801901d60fd42348679085a010a127c23b24d203aa095c0c50f120bcc3068011003204ac3298668847741bc11cc10305e5008e01182fe83430bfc139911881df06841fd852101dd073e20186a282170edc15b83b2818b0bcc0f682f3018a040e30a9282818b08ec06282f30f0a040c57481cf0692042a081c23b05e6185400880190206195c21683051a0619e4683846923ed040e17986d90002004400c860d0f0a08e40218183253604ac12784690042040c237424f84760314085424b849e092c12b8f50849f3d8c127909084770bcc11d81ed8022006430687852b5a176433493152bda07b4372423b85e618543c2906f042a448c7be90a7049a46c400891a324f2157411d43058022006430687850cd249e42e2842c85ff226454242f3840e0bcc99e962f05e6004405e91231efa18742ff919d2346114c33142fd85d22c1a17ad2690bb2341c1b185ff2b350bce10391b11efa448c22682cd052e468c06f906f08b208548ce80251ade412a062c72b0189094612882571e8d0bc63cf859885c319640bc42dfa2323de412690a28477429c7be82cd052e412c05e85f10476228a075c0eb0215016e02d811285bb2e9c2e78a8c85ab1c2470142cd81660ab6008878904b34ecc05c410b821651b2122c199017108ee61f84b3188508e61eb80428213116c7b540c5a2463dac12790968073448c0848fbc804b00e4012803904ae031210fd0311ece095488f40bd817a4e8a109ca850972310a102c481244107ce00880b88303145c28d852311ed04fe363835e81d357b498a40b3801203a4059813f040600e400480e901663df40088a7d2346037c891414d800e454209fd2eb209503a607480098c2a0022085c37d048903ae1bd838506e22d02062cf6b04aa40ca05ec0c505b9018e08d938680871b7c36c821308061aa2004c2cd01d2001c031800901d600240218555029a0df423d400980c6001c0048011027d002600492eb00c611ec021820505aa176c05e8fa7049e5494280850b202a042ca9640eb961200440758a80829b060458a400980c600240f98b09029a004454041f380121b64975806308f6010c000801100320df458a8a5b0976087c0f981d10ba107ce33a87190d51060600383c926610026031800908f5042e0668bae80c7018c23d40438086042c05982388217010c074c20708f5033694492610a5214ac3049558808703340218238819b11ec021c0e9019a018c004d2eb0022002422d802582163d22004c7850032060436c860d004a19d428183fb0d5210cc0218008804b183436c818103e610b432c82590cf20094af6823a84b310b432b867725160962066c063002203345fa8b091502001c075414d80d618845fa40cd8022000407492eb0dbe033422d8f491ed60c9c196831500aa0532066c0e90db2004400c800125d6001c1be8b15043e18340668b11163215b48ae421f8db21b7c000869d0c1a133c21683d7086600220a6c1f308063e147a18f75074a39b2074c2ad01d2081a09fd3c91ed503ae0358f6a817b3e6419783311e9202f47a140e9855a51dc57480eb000e004400c80e903a213ec315814c81d3004457480eb25d6568409f80e90a62188412a93c9210641fc3838d3081d3001c6148a81185a3084584877501d104fe008813f01d64bac00387dd043d0b761798f4885ab1d9c82b832b21050b3e33e9046827f04fc156c01108f60ab209fc207027e0b36075823980220ab2075c23906f603aa09fd28325d6038400382cd0f0a1b9427d82cf0c5604fa167c0070a190b360039477039e2ba497580110f0a0ac41a4830d23ee40ec39b946d00da3daa156c45b1ef90a96253849e85430f0461c429fa8ce55ac6984299866a2aca145c5a320a90a1e27c907a844b0ebc11241938326062c0e240818022020213dc7630f4d08461088f9a84e71e5c814425fa2be44fc2439150848b0da458540fb825a000407d4239963a0e145fa421f843e40a47db8339225108ae1158476846b0ccc19091108467188c28d422b8c5e1c4a10fc5e51f360cbc7e04211866e40e2075c37d1609018e03182cf01d5081e2358703075501a6034902a81ff03fc7e741f585c2145a0b2c59d2856166204fc165013d07a63e1849d297507861148324837f0bfc18341b3a23e446423c911c820f1b1c08341af89ca137a0abc02b02ad060e3c2858282f3519429e40bf8ca602fa0bbc15f082905be00382f082d3001c0bb412188ba19ea052c219014902fe3c4850680f33edc88c902909c244a202ac007017d00de09080110112185400880350102015402980790112006401b83930946183c266403780f2191c00881b3011200d4040931308ea117c01b8131a326468423c91a2806f191c0088019111e1b1c1fa80890cce199430781d10a8a0a9426686750cfe020401b860315ca11ac0984141a52608e4b04413786660cd47eb412f800e0a2c8994121802200d49408080816705a4a2040ada3fa480427b8fe8814f05e41664085a3fe47cc24491fc80f3) (q (ReplayFast.packedGroup 6 0x45e05c803d022d087e239854c83eb0bc41f541cb843e09440e540438586010a0e1c03d0259010e3248042820f1274492404383ea010c00c82390fb6186430786150cce19942668403038606ec2a081068473186400c804303ea00dc00482190092183c26686730cea07420fac6190c8e010c00c81f483db07b461441f58dc21a9433386650cea0c1a0e0c4db04ca2e220a8c2f317da2fc42b28bea80871924021411983ea1672021c619006e010a083c3f504e6223c75d4043820e1864147861500320e5416082bb168a3a940f781370c1e199c33284cd02321074b188027051202549c381fb017a1e9402141198002180a083c619006e0aec160828f0c32191c30a8019072a081c08381370c1e08e48c480250655041e05480b12846048c0c38199024a002405e929b020e4c4c28281c125ba046481d854d02a109962b98c5e8247048c132432f85de1e92196ca8105ca2a92147c615051e18641ca428f8c2a186492680370c8e002423092612a1e182c26b82bb051d0cae60f83c118590a4e1fa829281e3070c07842f38ae60bca085c6f90215055e2fa81568303161c0c0415f82be0f72100c2010bd107fe0ff86f683fb004400c417f8cca05fa0b1c1fd02c5091e3b1824683f714d40fd43298f0a0fb2149c78105250c9e100863c81e306d40784141828249a211cc73f25c904960928123004d0286050823908d90b3e1ca82cc851b13b4a0f4265843201241324137826e0c9c167828d1f410b3e19583291f5104de1678137209e0cdc7cf41bf837e12e44ba4327865a0c9c1978fe2864b0c9449495f71f4d0bce2be82f286630fd41aa8432864b3f7c2cf9056846308c424c432389320902190d22f246613a4915431f84d600da007c00f10d90c7606984a486130fcc1844311818a167206cc25b29590356ac180d501b21112185c4ff29390c1e3c98392860b06e42e142f58002086a179c5671ba1023e04783990f2e38e216fc69729750b5e12d950e85971de436842b5a0ae1e6c8de42ad863a08d48134299975e4a24a56425b84b657940bb955d05ad0a2ea6785ed07210a261b682da84e70fcc49240d381a616fa12cc0590949093e7c982492185092e25280d308d907360cf85dc8383402c92f868125c906862bc8577171105d61e683bb1ad105b63a9875b0ec604320a3c14702da0c7c218416da3020c6c8414147a3c245bc1919056814318ac050413d85160a6483d83371f49045e0c785f2822705246428c7917222c72076c0072b21035e3c08074818f0dd463240b3991e0dd465f4043985a2df41d48c26804312d425b8a9e8013010c010826d05820ab4004407980220962010c0430cca004400c807901660b3432384fb004102ce004804300f219944478789002200640a3929b01664d6c68380ca816719943c480110032183c2a286470599026e0898449002a035c236882280f301e430a860d0012010c332878900220064165932901da0b340f88647099a0b0c15d83ed2536026c01980230832073414480b281370a5c3c480111d0644640e0902905ea031c3cb40798136577c021800926b60044994813d01da05d414b82bb253601e4011803308320a2408b4079a232447c88d81b300f212140b6417581724e64325413d8136149c35380ed80864ca416580090cca0044272942319da02e414b81f105764a6c0d081c1039a02fc13984b700d63dea063c40705e61252021c1750085008630b80eb07ea11a4010813d01d9019e000843a8087019c02186190496031a033c24f05be0ad4004878900ce010a03ac01100321b32033d29b0cd2019c03a42f38ac20bcc045818f0b850bfe28992a2854b001cac941ed879a317a0e9c1ed29f9060e41182a501ae1122059ca9107822a0a004c0b30f0a00241fa86bf05ea1b92076c785002200640c1840e80130004059861701da074c161800881db02cc17a86170f0a004400c80eb03a6199489182cb01da4a6c31683ed0a5d03b630a86170022008ca6e87a50c8e03b411d916885eb183430b87850022006402182cd0cca100c26641d3816605d630b80428167074c1369487016611340ba824b85ea34720e9c0b3089a4d6c68340b3816605d40088019018e032c44780430c1e19943338647099a151436387930d021b02063c619156a031c0a440b382ea074c059861104da092c2268175000e4f6c9358d1d001649a422442fd9e8613e47cc424b82ea00440598619239a092c6648007055f12e48a841478e86051c297424f8086085c13641c1a232093c7af4175a0de070400882cb02ea0a5c16082bb04da4a6c9ad82af04761f02157ca851886008c04381a082eb41bc0e082af0f7605d2165c24326524e8a0bac0070cce1994008817525361724634417580321d0c297941d028e0cec0ba42afa0de19940e0801122323d7c88f8455159e580405b803f274609b410941c18c32026e83793292746183c04d929b0022448c7be91a30b92037c53f416d82a6449204dd06f0022006431683fb0c5a199c3328011057614bc05c864b07c6026c16581c102da49dc15742f383324f5a16fc26d00850a268c780df1ef1045e16f811684e729bc1e98a9084af52442a192b2849f115488f424b95b20e24532423b896e12d45464085810a12142439240847302740e241ed87a20f2461641bf83da0df40df41ed8292) (ReplayFast.packedGroup 6 0x32c4645801b03ca5514093408d82fa05dc0a6808d1606440c86082c9018d0236068801b0365015e000801100320014308804b03a205b43168619011a09b402b8a7a8123001430c80010cca199c00880190c2218ac1fd84070096192c086809124c602e2048c09b04963782027c0a10186004400c8665000a184414986190002199c025864b1da6074430f862b0c5a1b240c1805b00f2011c30c824300222b3c0648359029a4544905921522064304048804e808f18640238268819300441219151241645ec83a92152346440c003840b062a024402790c104c60d6c7c7804d005615ec07981171ff50286061833f000a184430c82430002199c33280110032191c0fc86c70f26101c168840306c2512c29a9289027e06dca3c80a104ba098c9398acf01923e3a061c01100321994002861105260cfc30b861904860004333836704c2099c35780c30c8e07e436387930f1e101c16883650a6a06dc04d80a124e62b3c07b80c9a2f648cc83a922b01f2394a061c0110032199400286110526185c00086670d5e099c13086190096192c76981d10c5618b419881770d92060ca7680b92766030c0a38264811f05b42944005800a004402182f105cd021e57b838705b9012e314869a800b00043338665002200640478647010e1d6c00285ff099a14d4203806108da00dc00688370095030e5679150800b03240028001011e191c0438649052e4a0c3328011019a0b0c16082bb0186127ca5486ff053e44ca061cacf25ba44f4898903121aa452423f80d51b2a2b6c6228d7b0efa4b34061825506d503561e083cd04fd03360648001011e191c043875b2506199c33295eb276649cc0db81b9094a0afc16180370c8e19243338665002200640b08b45270e002421b8925065218da064c005011e199c0088023019249cc0dc81608193023c161808f0c92001403980110046359456780c90002191c043801902760a7c8e940c98022008c99e80cb049a4a6c1408210800b4a0c00880c92506202400240c98112341a047d329011e192c00080870e3a57ac20886f52ba6004400c817f0bfe1bcc94180891a0e52a42688acf273a03d2047c0010cce004421995df0dba007a043c667002200640e8831709f61872025c04b000217fc30e82cd0dba199c3328011003209bc35840618bfe016c06480ee809717fc33386650022006414b84cd0c8e012ca878061001200141b3808f0886026c29a8087103d023e1b382970c3a0334043c1bb0732008c9398a851886021c04740cd8d72006410d840701de14d4b0781c72952208a030c5ff0846107c0058805089254740e381c908e2208a025c3f706a6035420380cc805b1e3c1c640059a0e113401680050b42018400440058002341c2ff86670cca004400c844d01b241c40009337000e341c2ff86670cca004400c844d04b602341168585000a077416484b702de2a4c3f584cd0f92100c168820d22ea3e240ab9200805b341c226804b20e2059c12d808d045a161400284b70059059e2268d07000217fc33386650022006406cc1ff0e8614bc06a848f09b9012e1349328805b0004333866500224cdc68385ff089a080c811802d04b60774046822d0b0a0b24025408d84b6199c33285ff05ae0a645d780d904c25674291832706c1012e10180110032001c0b78a930fd613343e4840305a215a4104402d83fe101c301840305a215a45728aba800b004400c86670cca41c499b80071a0e17fc8f9820d0f8e001441a802d0002001c3a19103059207dc90a94a90c5614cc1fd840708060b449159233109a08ca016c007041a1f1c0028f8f009600b40008011003200f43a19103059207dc0d69215011a555c0a994a9016a13340b38535080e153a13bc33f04ed0ae699e800881bf001c06f84531acd031e06383088543099c41b40f185f6014400580f1031e0ae2108cc4505421d92034c0690afe0842075cd1d0c2e03aa102c20524810d8e29680e10b690d7e33c941486bb0b4c162434fab1254ca051c75315bd01d605180750c3258ba03ac6490f020e7c1f2834f06ba185c03a81f10b22107ca6b854907b50d76b1780a2852b55040ac426984ce09a2051c64903e20f9407083390ca619542ab80a30b2219641628547052a502ca0a406d952a31f40368bf486af4af4a2a9362849b090ca0e8357159e43041268f8e86af00443c492732a4e008a1a9d41d2b91047e33780f3023d0c8e4028e8885cf00dc16642858ef21dd4669407780ee00da027c5f9009d05062458a1e81471d541d3409da5e248c200fc0890599005600f862b0c020fec04e80a3003a005400686650cce4dc419184070f260a6418e884e80c32ebc030825d05ce4e1c16682d7019a0a140a0434f8cae07c2050c49f094a071c050426984ba09a40044259a95a0964120434d8b9633d21a0cb3705d2299219ec48323d90cee23e914c8467345c9438fc6836308cc3e1404f8592013c0d843398eaa1d7439a4337a8f2341a153c48b054d0cce2fa8d66865f06640f7432d832e07ba154c32f065909ce1548272861b2a5c55086b5061a297218dc48522850c3654f8e5115410c2600395e8860f02e40ca85f285e70c6c7da42f18c32004a0e1c2b1038508d67dc823520550a3e184830c84e731fc6318c83105a31ea132c00729c50946a5e862b295611d211cc0071309)))) (q (q (ReplayFast.packedGroup 6 0xb7c0f4932d06060d5a06cc00f00fe069404c86170a92004428d810d0f1203449bc85c301b24ba475281b502fa087a06cc6170c32003c008878901a24de45a283230721035630b854900cd01fe30c801100fe007600e80d9001101fe008861900fe146c05695eb01a9043600886190a3602b406ac015001e027203fc617022e03541318619001e043412d851d00fe029a086c011001e185c08d8117021a2d14308824104c6152430c802303e22be419b411b8c2e003c008811a81ab185c007801101aa046e08680b881ab185c15b80d500e1045e00486170c32003c0088f13021b001403840ef818202e2059c58b159d0146028817880d3001c11c822f01650076034801127ae00749568069831e061c08d8197007a097430b86192b7a003c3088011003203bc092806901f6070c1ae816880d300f42ec806881df066404c92bf03490326184954f069e58f2052c0a5047901fe683807e8183003c002403b8076219202ac7250e360d1a002d635000a17ec3ae876302560014926807500aa01b2002c657000a01d402a8011273215542c4872f042e066415880c92836082c71980c10cb209ca064c075000a004400c95e10c624acc1af8490818308d406482f31f3501b603691550636458a036c06d227a12248a0406d890e077a034c20102d500160078781000a004400c82ff0a26391a002c00500d203bc0cd92a50182004400c838d072a1dfc03640ef81820e5400880190a0617aa060c07505cd01a603a82e7001e0e543bf806900220064281819d0e65028e169816280db140c1a44069801e01a439d85890672552c03a801125d6531415880b7008201b40ac875102da1bbc37a830f044a320454a8a0b17e901b697580a30672082c036877f024217aa036c117041501a639d8555014601d4008939929ba4bac034806d041605846af406da9ba2a545fa8c8518c61df40de84b901820dac0a4861500d902b605680ef021a401200ac015096a12dc57641a5834e06920d9ccb1154601ac59841ad992e32c46688aa319a62cc4142883c83530ac405c939702d9069e153833d23fd069610291fc81bf013406f406780ce1aaa0bac1751a460f0469e417f82fe2b920c9c6b905d902362a480c680cf1e040334001800202320c1c001060d01f6000807c82ff00040e740638002018a0bec0010f2105e6000819282ef00043c1411b8002046a0b1c00102c500a6000802882df0004264416d800210ba0b4c0010735059e000881e82c300041594157800207120a6cd71095a2b42095c0010022006495182b30255018641b821500160182086c4f50219026e000809a828f00445674145846205e20a0c00f256104fe1ca80088277010c9584131801e56b2093c001062d048637a825681af035c90c847f2469045e33583bd05350436279900881f3151c56240e98c0203a207ac0d3094103ce28786aa81e31cbc36a40ef815a1c5c27a924281db21a444f40e3816a151c05c40d9a6b2000407840d7890e050206ac00f01ad03463c4927880371d8c00d40cd9e3a0a2a064c3b90559030e35095a08047004401186170192030c56b40c9804615243c480c7801e19a2061c0c90046079c0618549261a0dfc06680d115b60f3434681a904f2382c40a834d15aa2174ac08ad1018e219c1a040c789964c342d880c90aaa515456681a7018e2b02068c1f101d9033607682e9019a07c467e40cd85d20dfc1e6868d035209e42dc8e0b101e0d346798cf710e6033431d8571034903369ba8ba12a8252da064ccd91571031e9868ad703ce031c55c837f0d1a51ac13c8e0b102a0d3456a885d2b02123456840c785d233641bf868d079a09e470585b9069a33dc2468cf28187185c01140a1890e121423c92268137086c1664091848600da047c0352aad023653d8f1300a2014c3274049843201245a2805900ba193a03cc1c706c208fa030d3870011016e5a2938680af011cb17404f87162a0402793991852015c1b383190c2a308202bc00700ea2fd2027d44d071630b45408367185215c425c804f2ae60aa41dc81d306561964071828106a20b62027ca81185212e4966404b80220aa2017c5590aca317a00dc75306aa0a3a00acad109723602007c005001e013c271400f800a184430c80010cce199400880190036191c0fc8047080e0b44201804b00ae003c0b68723011e01841158015005d015e28892bf0a29003e33380050022006400d81f90cca012c0278611001e011c000840705a2100caf58619159e015c1368251083e245a02bc04728e205f48d1907522a248ac919917b218247cc0b48229041d003e3328005009e003a025c05700960014023804f0c2218643328011001e1f5c128802e801f004400c80470c22186402d826d0242003c01a831c80b72ebc6b2825880af006c323804b25ea19943338001000a004400c81f908060b442038047009e184430c816d01de1c8c115960f036e0054948941d072d012e00286192506001402786171a3a04c200dc01b0cce01e200dc005008e013c00286110c2e186412180010cce199400880190122012c0e8801b0d96016c20382d108063b4c2688701159e4a0c83a922b23e648cc2d78380803700040088019000a184402581d10122013c30b86190cce19940b6814509ba18b402b84d1159e4a0c121808d1a0e05346578cad1532) (ReplayFast.packedGroup 6 0x34e25e84cb0a3e3152062c5552715030e04f8115170902de1ca8024813f15542b9819f0ad61bcc57d80b70186028c48780112546068c03d8a6f0d0e01545be84b90d5a0e0c04f9532816f00443248a6f004e0aba057c2070049013e0028011072a0c7c02787410c2a02bc04980991d36051a057c0c5072a00f40c78187032e03843a0819928420c7c027838d016e02a4202815701a618540a3404f807a0a840628197033200141ca838d0dc2454401380af02464e74027923320ea0cd48e940c5800a063c01e80fb025a0314007843d0729028600880ee80ef028406b40738c2a01ca017c6a1005d005e03b8016818b004406240df889a0cda05cc15b02f5028e05c8b8701461f6462e40db8f12004409d40b982e602e406f8b16817302e46028011151e036c0518c5d0f1250cc60c93c30f3a1ee42de80a318ba15542c58581189e31640ae919f162d036e3248011151e028c62e84ad01a2312a05cc17300220a5c05c40a380222c5c06d8c6101462e1c54782e30291036e06d86490f0203940518b870292081cab740e580222a3c25992791895036e0518b87180a03a40088a8f0972028c5c38573004e076c07580e50f3a1ee406d815481d7028c5c381ab276903a61ea8148814703a40608c610146007c09a40a381463182074c01109722a3a06fcc61170e05c40a440db962e158c5c3406b80d6310a06cc2c7270d03560468008819b18c431a82f480e70014039409d9f62006407a4085810a0272064c0050729031632c865701b5028e1e68148813f4ce41654071804e4542032c50f00e203ca012c0251efa0194a38919280cb4aac04f4025804a464c0328011000a0024007804723624e1c2458049235d009603280050049027e00791b0804b4a0c10a8459233a468c00791b11efa412c2f89123004a037a047c005011b011c9c340438132010c68c408b831206440ab4083824e01a2017c77f0739006e017801b18b501fe09e907b1f4a41e482a82d520e501f640e8c5f0aee313203cc23b042501c6060808a80d3001430e405382620e52028c005006d011e00780050262011c020820720dd011e002800f0262081c83781410cb204c400294c5040e468c3a88011044e359402391a12c6203f41a1935303020a22023c00f08fa46c2013c01129ba04c4013402983ae41d2013c037059d007e0028207000a0d9c0088615003e0144002803706ce009c004860101d6014c023823700520a0c05880a280531e141a486bf0c02001416d802900f1011e35f8005008e03a2029c05106ce001401b80270012180432c86530cca466403e800b013e20dc0c582c480a3001401b8367004e00240088019036e03ac14e8047085a19e40c940478f0a18041a48029864e5502013c103000a081a010c1d50706561200ec08309622a3200dc57118ad005e5a2805300a1005600881ee801b3e9c27c9082800b001430c800f2506097a002c01d002a0984135836700e2185c2a480070c32003c0089283002e02e4002801b001a0084011941d0db64b8c00880b90c324a0c30b87890b1a32a40d4817e8043005413586192506341c00a836704c2005c00780110172001410e8619000e185c213880506a60344184838f0ef6553c0108457019206cc34682648037003c00880b9000a08741588555000e185c30c818305c204cc011801b100a51e429280d12512553c18681ad03b20a9200dc6191986008a00bc01d002a01c400d80b1032a063430c928304d6185c2a48027002e00a40a2808e804f09ac058819d0152003c00286192506098400380470c2e004400c80270722101438580cd28f204a418081af01fe05d432f83250569006e008807f1d4a2d1430c9283003a005413080710c2e152430c861100220064034801b0046052c0af83fb072203342f686c302321a0417c401b84d6185c2a48619001e18440088019011a166c2ce85350f1203441a384470036041c32f408d84d6185c30c808d1a0e0cdc3c480c506163fba03fc011168a1864941801d002a09841358071056e4a6c03f808f9a0e008a03fc619001e2014a3c80d100d2167406280f103e901a630b854903e1019e0688310803b01c4008832e802b00540388617008e18640078011011a1e043c4801d00ce01a4284808d0f12004405c858700fe023c04c834304da0364011406981aa019e008800f0c32185c0238071002a02343c08789003a55040338ae1083e1a64572906f011e01a41364067802a01c40088244803b001c185801d0a02001ca8a813704ca31f44e880210225007620f859320de14fc67880212399005603886170a9207c400a830b002a185c0468789001e15240f8801d0c324a0c03880470022019c085865b036252fa085c011001e185c30c928300fd019e2c9853f00fd005630b808d0f1215240f8800f0bb2007430c928300e2011c308801100ce145c572859d0e0a00540ce819506c6017c0bb8d2b0002341a033c617011a1e24007854903e201c430c8011021a019c04c86a5299e3c7423b92f50b0e042c49283eb231206fc8e9410d811a1e24941801100fd036614c8d0680ff34640df8cf0803b18649418011003901c630c928300fe185c007801101b201c435294cf03de0f0c96981a481b3185c3c0808c80ff01fc1308047001e184400881a501321b6c06c803d03de02dc0cb82c50f86)) (q (ReplayFast.packedGroup 6 0x53200dc00f0529000e002962f001e0a543c0800f256203040508011168a00149c380290036000a014c781001e49e2001c011000a000c30a8029158a51c40218087000100a60028011017a0b74000401b800e1c843c08005024e004c00bc00502ce000a003c0c100222d1400b8005001e001c0d18011003201cc28192832bfa0ae200bc00f000e00ec39d4007800a004400c800f000e005c95185030729005e01d8007800e005c01a8080800f004400c800f01822d14aee800700120104b18801b2546139c941401b8022006400784250d4201ec34f809f00a9001e3c0801b0e36001c052401b8022006400792a309ce140c02440078076011a001c1470003014402b8001007a001400881cb273a01ac02d4001807a0014b178001007602ec0e580470061000602680052c5e02c400d8011007e000491b818d032a05bc01e80050116093c0358062800300f4014804d000a012cb178007027a0a5c01f83450f9e1ea40b9801b002200bc0158fdf23aa000c270844d00de00047c1402f807a00a4007804d000a012cb178007027a0a5c01f83450f9e1ea40b9801b002248d47ff800309c2113403780011f2100ae01e8029001e0134002804b2c5e001c09e8297007e0d143e68869082e47d4a3780a9003600bc384805d0c3e0a3427c802b1ff100fe007804d000a012cb178007027a00f4014841723ea51bc03a8173003641dc83d907920aa3e9403f803f031a1c24240811f1a7a41ac82085872b6e4a5a025c01f0036066402791a4807b00f4002801122a2012c01d8047006e01a2025c06522a20014b17804a80bf004400c80cd099d012e003803d000a04f4025403f850e3e9201ec03f0332004401e8057000e003c071403fa45e006e2aa800f000a004400d8029082e01dc245809900be41e4138803f0112029a02fc005003600a424585550105001e003800f00be105c0424083a2a2003c00292350036094c0288f9080bf001401480b3000f017c003805f1ff6105c007801102a633c2003c0071ff5017e028810f009a003c00882bd033a4544aa085d9168a41d402f803b010600a404d8253082e50cc17c86431a49020e087804d057a00440ce8b4500be00ec14b800f010647cc4268797089a002c68380df0bfe111c068816481070014038c0132505017e00280d5008e526c9c3805f010501a617b80be80cb01ac0234061800a4e0c030405da55e00bc3e685d301d901360028070808b007c0124023808a00140298022808b008c098800501550036028800d008a094ca13404585fa3e22017c2ab0e1201a2006c00d20c100ae5d994e91ff9001e8f98045000e02440244007a3e600a4022800700ba00ba003d41320ea117c7c7802b000e098401d831302022384919917b04ee48aa003c08d282641d430d806522a2001c22f8f8f08b2482c026844d24660ccc06e832c808b47cc0148377008a02ce00d922e808b0114a388184808b04040228367001e0a8401d80b301ee41d49199231245600ac1bb8321245e1c1c1b792a90b5d02ce1ca8091808a18542114029a3e63ad48a880910051026e8a88253000e090c0e5939d1e8200ec98a8f93067e0d4443a81e11ee5022e83d8f9304aa46a2044c01f0169020e17b8f53161101ce27381a280d317c40674059801e022a024c60100d100be02c802e805b00445a280d4804f00445a2400b805a0014226933d000a00b42268601001e009c0059433270e004400c80490bcd009e0088019016e01a432980b880170014016844d267a0014013802d0c02004400c844d0a06179c039809b0cb2466404191510016108432b80b28107001422682910c0a341a016c005005a0e54041402d80220064306800f0f02001422680892c6a195c32980b7023a4a0c683802d1a0502e600880190a060f2a041c00f002200643c0844d0cd217643298655016e1b94aa0844d010502de2ab806880f3004403c40ab81960092051c037027d027e123827b05d5022e162807d800a009cae38011001e04bc18f80c90c2a0422035c131019100ee37080c8805f022c17d401da85202aa00dc021018200842aa801b0a6e01f200dc555004200440178571013e006c3bb8a8d03c630a40f6803b0e8e1b9ca5a94b7097a02e462a8a8d003a55b458a881102724cd201dc09f005e15c40f680210022006c3bb8a8d0032030c05b80a3003a55b440a880d0f4200ec35680c500d6305a062c78517e619641a386fb099d028e017809f002215c400d80c3016e07b43bb8a8d03c6028c0a792fd101a00ec35a86b3186a123462a40c38ae207b46148011151a078c03c84890c2a08840a78274816f1d2c04f802f0ae207b46148011151a078c05b80b98abe028a05bc571151a02dc00ec131003902de3bb956d102a1e840358131182d01ae073861500d62c5204fc021013e513c05b409fa89e081a017c0212846008400d80111522317c25c809f005e2c6204fc1e50efa16ec43088172592546c0f580271836538461e83bb185900be1be8c2c8043027c01081c1005e2e242b28439170500be04f80210afa159c0178c5a813f00840d08b810afa3142017c02108720702010c555013e030c2bc80c5039a313458a86f30042192401781a3014604141f08c290ef630ec08880b880431bcc007802f034630a41f39455162a132c62a81390146034c42287b50041) (q (ReplayFast.packedGroup 4 0x2f41514007a49a01140048027011d00060038001015d001e1ca80018f0a003c00092b124f21854011800b05ca0bbc25480068017000400786150016008a006c00d033a14dc0648013801e18543069541002d00360028071001a006401b8d0708c2008a006c03b001a00540078013004e4a0c40294790006019a00cc071001e097a006c037002a07cc15e82970036009c0068019003a00a4819803b001e00ac124802f00423efa017d15109120cea015cf6d1edd00868b290db229e426406c8eec803b003c036401980424574006c03703e60af400d8019004e003400e80290022024c01580412506116404e922f2bd600ca015c22326e24e1a00ec03b002a146c0568053005d003601d81f3057a006c00a801d0006003200ec02900060fac9d281512c520e52006c021001a146c00e802b26e21e24182400b889a01e425484b701a2002a008c01104f900ce00882dc806307f40fd402f802200ca015c0110c9900a6008963080370044aee401980223a92005c011150d001e0088aa88007000c00280a10182001c00780110e5e002c9c180f88017001c01d949b000a03040164003800a028406080070f02004400c80030b162d14926800b01b6139c30a80a50145002e0608011000e000c00580230b164934752800f0002006c75e80d1284e) (ReplayFast.packedGroup 2 0xa200040068003000a004c0004005800200141ca878924e606d40008271000a003c098807d00b2031c2a3805f1a1e18941a54003819200060028001004a007c0164001800a000402280070022025c0499371012a009c014804100060014211860f270e00c40a180610072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34983 : (runProg 6 (evenMask 217) (s34983,get4 s34983 0) p34983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h70 h76 h88 h90 h96 h102 h104 h108 h114 h116 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7157 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4512,(R (R Z7762 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5202,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6012 u44 44) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z188 u76 76),Z3858,(R (R Z7285 u44 44) u108 108),(R Z188 u76 76)⟩,⟨Z1051,(R Z4770 u90 90),Z1051,Z1051⟩,⟨(R u38 Z1930 38),(R Z5333 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2956 113),(R Z6350 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),(R (R Z7463 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1273,(R Z4917 u76 76),Z1273,Z1273⟩,⟨Z2169,Z5483,Z2169,Z2169⟩,⟨Z3177,(R (R Z6584 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z695 u6 6),Z4296,(R (R Z7626 u44 44) u108 108),(R Z695 u6 6)⟩,⟨Z1408,Z5066,Z1408,Z1408⟩,⟨Z2377,Z5770,Z2377,Z2377⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6830,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7194,(R u65 Z30 65)⟩,⟨Z926,Z4628,(R (R Z7808 u44 44) u108 108),Z926⟩,⟨(R Z1760 u102 102),(R Z5225 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6142 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3882,Z7332,(R u65 Z238 65)⟩,⟨Z1083,Z4797,Z1083,Z1083⟩,⟨(R Z2025 u104 104),Z5359,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3003,Z6402,Z3003,Z3003⟩⟩,⟨⟨Z485,Z4142,(R Z7506 u88 88),Z485⟩,⟨Z1296,(R Z4940 u76 76),Z1296,Z1296⟩,⟨(R Z2214 u44 44),(R Z5522 u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3213,(R (R Z6655 u44 44) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4344,(R (R Z7662 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R Z1471 u31 31),Z5092,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5824,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,Z7042,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,(R Z7220 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z969,Z4678,(R (R Z7844 u44 44) u108 108),Z969⟩,⟨Z1809,Z5272,Z1809,Z1809⟩,⟨(R u38 Z2773 38),Z6190,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u15 Z308 15)⟩,⟨(R u70 Z1121 70),Z4828,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2086,Z5402,Z2086,Z2086⟩,⟨(R u127 Z3056 127),(R Z6466 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4192,(R Z7527 u88 88),(R u79 Z555 79)⟩,⟨Z1343,(R (R Z4966 u76 76) u90 90),Z1343,Z1343⟩,⟨Z2327,(R Z5575 u90 90),Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R Z6741 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4392 u90 90),Z7696,(R u79 Z748 79)⟩,⟨(R u32 Z1504 32),Z5136,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2503 u108 108),Z5849,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3460,(R Z7094 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R (R Z7252 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u116 Z1005 116),(R (R Z4737 u76 76) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5312,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R (R Z6276 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z374 u6 6),(R Z4056 u76 76),Z7423,(R Z374 u6 6)⟩,⟨(R u32 Z1184 32),Z4878,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2134,(R Z5429 u90 90),Z2134,Z2134⟩,⟨(R u116 Z3112 116),Z6538,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4258 u90 90),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z645 79)⟩,⟨Z1390,(R Z5030 u76 76),Z1390,Z1390⟩,⟨Z2354,Z5671,Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R Z6795 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4450,(R (R Z7726 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1535,Z5174,Z1535,Z1535⟩,⟨(R u113 Z2535 113),Z5951,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3528,Z7124,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R (R Z7166 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z885,Z4568,(R (R Z7771 u44 44) u108 108),Z885⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5208 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6114 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3863,(R (R Z7302 u44 44) u108 108),(R Z192 u76 76)⟩,⟨Z1064,Z4777,Z1064,Z1064⟩,⟨(R u38 Z1938 38),(R Z5339 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2976,(R Z6360 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z4116 u76 76),(R (R Z7481 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),(R (R Z4923 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2179,Z5489,Z2179,Z2179⟩,⟨Z3195,(R (R Z6612 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z703,Z4308,(R (R Z7638 u44 44) u108 108),Z703⟩,⟨(R u32 Z1413 32),Z5072,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2384,Z5775,Z2384,Z2384⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z6843 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R Z7203 u88 88),(R u1 Z37 1)⟩,⟨Z939,Z4636,Z7814,Z939⟩,⟨Z1770,(R Z5231 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 Z281 70),(R Z3976 u76 76),Z7341,(R u70 Z281 70)⟩,⟨Z1091,Z4805,Z1091,Z1091⟩,⟨(R u38 Z2031 38),Z5375,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6410,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R Z507 u76 76),Z4158,(R Z7511 u88 88),(R Z507 u76 76)⟩,⟨Z1300,(R Z4946 u76 76),Z1300,Z1300⟩,⟨(R Z2236 u108 108),(R Z5531 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3218,(R (R Z6674 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z731 15),Z4356,(R Z7672 u104 104),(R u15 Z731 15)⟩,⟨Z1482,Z5098,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5830,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,Z7052,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7231 u104 104),Z88⟩,⟨Z973,Z4696,Z973,Z973⟩,⟨Z1815,Z5288,Z1815,Z1815⟩,⟨(R u120 Z2794 120),Z6202,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4026,(R (R Z7390 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1130,Z4836,Z1130,Z1130⟩,⟨Z2108,Z5407,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z6476 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z568,Z4202,(R (R Z7539 u88 88) u104 104),Z568⟩,⟨(R Z1362 u31 31),(R (R Z4973 u76 76) u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2339,(R Z5583 u90 90),Z2339,Z2339⟩,⟨(R u63 Z3239 63),(R (R Z6759 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4402 u90 90),Z7706,(R u79 Z752 79)⟩,⟨(R u32 Z1511 32),Z5151,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2510 49),Z5858,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,Z7106,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3774,(R (R Z7260 u44 44) u108 108),Z158⟩,⟨(R u116 Z1012 116),(R Z4746 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1891,Z5317,Z1891,Z1891⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),(R Z6294 u88 88),(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z379 u6 6),(R (R Z4066 u76 76) u90 90),(R (R Z7429 u44 44) u108 108),(R Z379 u6 6)⟩,⟨(R u32 Z1190 32),Z4883,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2142,Z5439,Z2142,Z2142⟩,⟨(R u63 Z3127 63),Z6547,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4264,(R Z7571 u104 104),(R u79 Z656 79)⟩,⟨(R u32 Z1395 32),(R Z5035 u76 76),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2358,Z5692,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z6800 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4462,Z7740,(R u79 Z786 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5181,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2539 113),(R Z5974 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3542,(R (R Z7132 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7177,(R u65 Z22 65)⟩,⟨Z889,Z4576,(R (R Z7789 u44 44) u108 108),Z889⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5214,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6126,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R Z7310 u88 88),(R u1 Z213 1)⟩,⟨Z1072,Z4783,Z1072,Z1072⟩,⟨Z1978,Z5347,Z1978,Z1978⟩,⟨Z2984,(R (R Z6376 u88 88) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z471,Z4126,(R Z7490 u88 88),Z471⟩,⟨Z1287,(R Z4930 u76 76),Z1287,Z1287⟩,⟨(R Z2183 u108 108),Z5505,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3200,Z6624,Z3200,Z3200⟩⟩,⟨⟨Z709,(R Z4316 u90 90),Z7646,Z709⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5076,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2393,Z5782,Z2393,Z2393⟩,⟨Z3325,(R Z6867 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R (R Z7208 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z949,Z4648,(R (R (R Z7825 u44 44) u104 104) u108 108),Z949⟩,⟨Z1787,Z5239,Z1787,Z1787⟩,⟨(R u113 Z2739 113),Z6163,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3990,Z7345,(R u70 Z290 70)⟩,⟨(R Z1102 u6 6),Z4809,(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨Z2037,Z5381,Z2037,Z2037⟩,⟨(R u63 Z3023 63),(R (R Z6432 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4170,(R (R Z7515 u88 88) u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1304,(R Z4951 u76 76),Z1304,Z1304⟩,⟨Z2241,(R Z5550 u90 90),Z2241,Z2241⟩,⟨Z3223,(R (R Z6683 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z737 15),Z4368,(R (R Z7680 u44 44) u108 108),(R u15 Z737 15)⟩,⟨Z1495,(R Z5103 u90 90),Z1495,Z1495⟩,⟨Z2454,Z5837,Z2454,Z2454⟩,⟨Z3434,Z7074,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z7238,(R u65 Z115 65)⟩,⟨Z981,Z4716,Z981,Z981⟩,⟨Z1822,Z5297,Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z6218,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4036,(R Z7401 u88 88),(R u79 Z340 79)⟩,⟨(R Z1154 u31 31),Z4861,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2115,Z5414,Z2115,Z2115⟩,⟨(R Z3094 u44 44),Z6494,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4228,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R Z589 u44 44)⟩,⟨Z1369,(R Z4981 u76 76),Z1369,Z1369⟩,⟨Z2345,Z5615,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z6769,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4414 u90 90),(R Z7712 u104 104),(R u79 Z757 79)⟩,⟨(R u32 Z1515 32),Z5156,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,(R Z7111 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3817,Z7270,Z162⟩,⟨Z1025,Z4752,Z1025,Z1025⟩,⟨(R Z1918 u102 102),Z5322,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z6311,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,(R Z4076 u76 76),Z7435,Z406⟩,⟨(R Z1205 u56 56),Z4890,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2146,Z5465,Z2146,Z2146⟩,⟨(R u127 Z3152 127),(R (R Z6552 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4276,Z7587,(R u79 Z660 79)⟩,⟨(R u32 Z1399 32),(R Z5043 u76 76),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2362 38),Z5761,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3264,(R Z6805 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z811,Z4482,Z7747,Z811⟩,⟨(R (R Z1552 u90 90) u96 96),Z5189,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z5991,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3555,Z7146,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7188 u88 88),(R u65 Z26 65)⟩,⟨Z917,Z4588,(R Z7801 u104 104),Z917⟩,⟨(R u38 Z1723 38),Z5220,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u116 Z2692 116) 120),Z6132,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3878,(R Z7318 u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1077,Z4789,Z1077,Z1077⟩,⟨Z2016,Z5353,Z2016,Z2016⟩,⟨Z2991,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z480,(R Z4134 u90 90),(R Z7502 u88 88),Z480⟩,⟨Z1292,(R Z4936 u76 76),Z1292,Z1292⟩,⟨Z2187,(R Z5516 u90 90),Z2187,Z2187⟩,⟨Z3209,(R (R (R Z6636 u44 44) u104 104) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u70 Z715 70),Z4332,Z7651,(R u70 Z715 70)⟩,⟨Z1452,Z5084,Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z5818,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3357,(R (R Z6877 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3704,(R Z7214 u88 88),(R u65 Z64 65)⟩,⟨Z961,Z4660,(R Z7832 u104 104),Z961⟩,⟨Z1798,Z5248,Z1798,Z1798⟩,⟨Z2750,(R Z6178 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),Z3998,Z7352,(R (R u70 Z297 70) u102 102)⟩,⟨Z1111,(R Z4816 u90 90),Z1111,Z1111⟩,⟨(R u38 Z2045 38),Z5396,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3045 127),Z6448,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4184,(R Z7521 u88 88),(R u15 Z519 15)⟩,⟨Z1308,(R Z4958 u76 76),Z1308,Z1308⟩,⟨Z2318,(R Z5568 u90 90),Z2318,Z2318⟩,⟨Z3227,(R (R Z6688 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z744 79),(R Z4376 u90 90),Z7689,(R u79 Z744 79)⟩,⟨Z1500,(R Z5113 u90 90),Z1500,Z1500⟩,⟨Z2478,Z5842,Z2478,Z2478⟩,⟨Z3452,(R Z7084 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7244,(R u65 Z126 65)⟩,⟨(R Z996 u52 52),(R Z4733 u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 Z1847 116),Z5305,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6244,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4048,(R Z7407 u88 88),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z4866,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,(R Z5421 u90 90),Z2128,Z2128⟩,⟨(R u116 Z3099 116),Z6519,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4248,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z619 15)⟩,⟨Z1382,(R Z5015 u76 76),Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z5633,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3252 127),(R Z6779 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4420 u90 90),(R Z7717 u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨(R u113 Z2531 113),Z5911,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,Z7120,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z174,Z3847,(R Z7276 u104 104),Z174⟩,⟨Z1037,Z4766,Z1037,Z1037⟩,⟨(R u38 Z1925 38),(R Z5327 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2947 113),Z6334,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4092 u76 76),(R (R Z7439 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1248,Z4903,Z1248,Z1248⟩,⟨Z2156,Z5469,Z2156,Z2156⟩,⟨(R u127 Z3163 127),Z6566,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4288,(R (R Z7600 u44 44) u108 108),Z690⟩,⟨Z1404,(R Z5053 u76 76),Z1404,Z1404⟩,⟨(R u38 Z2366 38),Z5766,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3270 63),Z6819,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4498,(R (R Z7754 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u32 Z1617 32),Z5196,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2610 49),(R Z6002 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,(R Z7152 u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R (R Z7158 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z864,Z4560,Z7764,Z864⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5204,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6102,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3859,(R (R Z7286 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z1052,Z4772,Z1052,Z1052⟩,⟨(R u38 Z1932 38),(R Z5335 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2958 113),(R Z6354 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u76 76),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u65 Z446 65)⟩,⟨Z1274,(R Z4919 u76 76),Z1274,Z1274⟩,⟨Z2170,Z5484,Z2170,Z2170⟩,⟨Z3187,(R Z6604 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z696 u6 6),Z4298,Z7633,(R Z696 u6 6)⟩,⟨Z1410,Z5068,Z1410,Z1410⟩,⟨Z2378,Z5772,Z2378,Z2378⟩,⟨(R u127 Z3293 127),(R Z6832 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7195 u104 104),(R u65 Z31 65)⟩,⟨Z934,Z4630,(R (R Z7810 u44 44) u108 108),Z934⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5227 u90 90),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2707 49),Z6146,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7333,(R u65 Z239 65)⟩,⟨Z1085,Z4798,Z1085,Z1085⟩,⟨(R Z2027 u104 104),Z5361,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u114 114),Z6404,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z492,Z4144,(R (R (R Z7507 u44 44) u88 88) u108 108),Z492⟩,⟨Z1297,(R Z4942 u76 76),Z1297,Z1297⟩,⟨Z2229,(R Z5525 u90 90),Z2229,Z2229⟩,⟨Z3215,(R (R Z6656 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4350,(R (R (R Z7668 u44 44) u104 104) u108 108),(R u15 Z727 15)⟩,⟨Z1478,Z5094,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5826,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,Z7043,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R (R Z7222 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z970,Z4680,(R (R Z7845 u44 44) u108 108),Z970⟩,⟨Z1812,Z5273,Z1812,Z1812⟩,⟨(R Z2775 u56 56),Z6192,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u15 Z309 15),Z4020,(R Z7382 u104 104),(R u15 Z309 15)⟩,⟨(R u70 Z1122 70),Z4831,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2095,Z5403,Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z6470,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4194,(R Z7529 u88 88),(R u79 Z556 79)⟩,⟨Z1355,(R (R Z4969 u76 76) u90 90),Z1355,Z1355⟩,⟨Z2329,(R Z5577 u90 90),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R (R Z6743 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4396 u90 90),(R Z7698 u104 104),(R u79 Z749 79)⟩,⟨Z1506,Z5137,Z1506,Z1506⟩,⟨(R Z2504 u104 104),Z5853,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,Z7096,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z7253,Z139⟩,⟨(R u116 Z1006 116),(R Z4738 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1871,(R Z5313 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z6279,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4058 u76 76),Z7424,(R Z375 u6 6)⟩,⟨Z1185,Z4879,Z1185,Z1185⟩,⟨Z2135,(R Z5430 u90 90),Z2135,Z2135⟩,⟨(R u116 Z3115 116),Z6539,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4259 u90 90),(R Z7562 u88 88),(R u79 Z646 79)⟩,⟨Z1392,(R Z5031 u76 76),Z1392,Z1392⟩,⟨Z2355,Z5683,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z6796 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4452,Z7728,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1536,Z5177,Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z5958,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3531,Z7127,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7169,(R u65 Z19 65)⟩,⟨Z886,Z4570,(R (R (R Z7777 u44 44) u104 104) u108 108),Z886⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5209,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6118,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3864,(R Z7307 u88 88),(R Z193 u76 76)⟩,⟨Z1069,Z4778,Z1069,Z1069⟩,⟨(R u38 Z1941 38),Z5342,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2977,(R Z6362 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R Z4118 u76 76),(R (R Z7482 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R Z1283 u90 90),(R Z4924 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2180,Z5490,Z2180,Z2180⟩,⟨Z3196,Z6615,Z3196,Z3196⟩⟩,⟨⟨(R u70 Z705 70),Z4310,Z7642,(R u70 Z705 70)⟩,⟨Z1429,Z5073,Z1429,Z1429⟩,⟨Z2386,Z5778,Z2386,Z2386⟩,⟨Z3317,(R (R Z6851 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7204 u88 88),(R u1 Z38 1)⟩,⟨Z940,Z4642,(R (R (R Z7818 u44 44) u104 104) u108 108),Z940⟩,⟨Z1773,(R Z5233 u90 90),Z1773,Z1773⟩,⟨(R u113 Z2732 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3982,Z7342,(R u70 Z284 70)⟩,⟨Z1094,Z4806,Z1094,Z1094⟩,⟨(R u38 Z2032 38),Z5376,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z3017 u90 90) u114 114),Z6412,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4160,(R Z7512 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1301,(R Z4947 u76 76),Z1301,Z1301⟩,⟨(R Z2237 u108 108),(R Z5544 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,(R (R Z6675 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z4362,(R (R Z7673 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1490,Z5100,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5831,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,Z7057,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R (R Z7233 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z975,Z4704,Z975,Z975⟩,⟨Z1817,Z5290,Z1817,Z1817⟩,⟨(R (R Z2804 u102 102) u114 114),Z6210,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R (R Z7391 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1141,Z4837,Z1141,Z1141⟩,⟨Z2110,Z5408,Z2110,Z2110⟩,⟨Z3068,Z6486,Z3068,Z3068⟩⟩,⟨⟨Z579,Z4206,(R (R (R Z7541 u44 44) u88 88) u108 108),Z579⟩,⟨(R Z1363 u31 31),(R (R Z4974 u76 76) u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2342,(R Z5586 u90 90),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z6760,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4404 u90 90),(R (R Z7707 u44 44) u108 108),(R u79 Z753 79)⟩,⟨(R u32 Z1512 32),Z5152,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2511 49),Z5859,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,Z7107,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3810,(R Z7265 u104 104),Z159⟩,⟨(R u116 Z1016 116),(R Z4747 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1911,Z5319,Z1911,Z1911⟩,⟨Z2912,Z6298,Z2912,Z2912⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4068 u76 76) u90 90),Z7432,(R u70 Z380 70)⟩,⟨(R u32 Z1193 32),Z4884,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2143,Z5441,Z2143,Z2143⟩,⟨(R u63 Z3128 63),Z6548,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4266,Z7577,(R u79 Z657 79)⟩,⟨Z1396,(R Z5036 u76 76),Z1396,Z1396⟩,⟨(R u38 Z2359 38),Z5694,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3261 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4466,(R Z7741 u104 104),(R u79 Z788 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5183,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R u113 Z2540 113) u114 114),Z5978,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3546,Z7136,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7181 u104 104),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),Z4582,(R (R Z7790 u44 44) u108 108),(R Z913 u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5215,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2681 116),Z6128,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3874,(R Z7312 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1074,Z4784,Z1074,Z1074⟩,⟨Z2001,Z5348,Z2001,Z2001⟩,⟨Z2987,(R Z6378 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z472,Z4128,(R (R Z7494 u88 88) u104 104),Z472⟩,⟨Z1289,(R Z4932 u76 76),Z1289,Z1289⟩,⟨(R Z2184 u108 108),Z5508,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3201,(R Z6630 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u70 Z711 70),Z4322,(R (R Z7647 u44 44) u108 108),(R u70 Z711 70)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5078,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2395 u102 102),Z5784,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3327,(R Z6868 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u1 Z45 1)⟩,⟨Z951,Z4652,(R (R (R Z7826 u44 44) u104 104) u108 108),Z951⟩,⟨Z1788,Z5240,Z1788,Z1788⟩,⟨(R u113 Z2743 113),Z6166,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 Z294 70),Z3992,(R Z7346 u104 104),(R u70 Z294 70)⟩,⟨Z1107,Z4811,Z1107,Z1107⟩,⟨Z2039,Z5390,Z2039,Z2039⟩,⟨(R u63 Z3024 63),Z6434,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4174,(R (R (R Z7517 u44 44) u88 88) u108 108),Z512⟩,⟨Z1305,(R (R Z4952 u76 76) u90 90),Z1305,Z1305⟩,⟨Z2295,(R Z5561 u90 90),Z2295,Z2295⟩,⟨Z3224,(R (R Z6684 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4370 u90 90),(R (R Z7681 u44 44) u108 108),(R (R u15 Z741 15) u31 31)⟩,⟨Z1496,(R Z5105 u90 90),Z1496,Z1496⟩,⟨(R Z2475 u44 44),Z5838,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3437,(R (R Z7077 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,Z7240,(R u65 Z116 65)⟩,⟨Z982,Z4718,Z982,Z982⟩,⟨Z1825,Z5298,Z1825,Z1825⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6226,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4042,(R Z7403 u88 88),(R u79 Z341 79)⟩,⟨Z1167,Z4862,Z1167,Z1167⟩,⟨Z2116,Z5417,Z2116,Z2116⟩,⟨(R (R Z3095 u44 44) u52 52),Z6510,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z590 u44 44),Z4234,(R (R Z7548 u88 88) u104 104),(R Z590 u44 44)⟩,⟨Z1370,(R Z4984 u76 76),Z1370,Z1370⟩,⟨Z2347,Z5627,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6772 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z758,(R Z4416 u90 90),(R (R (R Z7713 u44 44) u104 104) u108 108),Z758⟩,⟨(R u32 Z1516 32),Z5165,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2518 49),Z5883,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,Z7112,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7272 u104 104),Z164⟩,⟨Z1027,Z4753,Z1027,Z1027⟩,⟨(R Z1919 u102 102),Z5323,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z6326,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4082 u76 76),Z7436,(R u1 Z414 1)⟩,⟨Z1235,Z4894,Z1235,Z1235⟩,⟨Z2153,Z5466,Z2153,Z2153⟩,⟨(R u127 Z3153 127),Z6555,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4282,Z7589,Z671⟩,⟨(R u32 Z1400 32),(R Z5045 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u38 Z2363 38),Z5762,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3265 63),(R Z6811 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4484,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5193,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z5992,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,(R (R Z7147 u44 44) u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7190,(R u65 Z27 65)⟩,⟨Z922,Z4622,(R (R Z7803 u44 44) u108 108),Z922⟩,⟨Z1736,Z5221,Z1736,Z1736⟩,⟨(R u116 Z2693 116),Z6134,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R Z7319 u88 88),(R u65 Z232 65)⟩,⟨Z1078,Z4791,Z1078,Z1078⟩,⟨Z2019,Z5355,Z2019,Z2019⟩,⟨Z2992,(R Z6387 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z482,(R Z4136 u90 90),(R Z7503 u88 88),Z482⟩,⟨Z1293,(R Z4937 u76 76),Z1293,Z1293⟩,⟨(R Z2188 u108 108),(R Z5517 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3210,(R Z6648 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z716,Z4338,(R Z7653 u104 104),Z716⟩,⟨Z1464,Z5086,Z1464,Z1464⟩,⟨(R Z2399 u102 102),Z5819,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3392,(R Z7039 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,Z7215,(R u65 Z65 65)⟩,⟨Z965,Z4668,(R (R Z7833 u44 44) u108 108),Z965⟩,⟨Z1799,Z5254,Z1799,Z1799⟩,⟨Z2753,Z6184,Z2753,Z2753⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4002,Z7354,(R (R u70 Z298 70) u102 102)⟩,⟨(R u70 Z1112 70),(R Z4819 u90 90),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2048,Z5398,Z2048,Z2048⟩,⟨(R u127 Z3049 127),Z6450,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4186,(R Z7523 u88 88),(R u15 Z531 15)⟩,⟨Z1311,(R Z4960 u76 76),Z1311,Z1311⟩,⟨Z2319,(R Z5570 u90 90),Z2319,Z2319⟩,⟨Z3228,Z6695,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z745 79),(R Z4382 u90 90),(R Z7690 u104 104),(R u79 Z745 79)⟩,⟨(R u32 Z1501 32),(R Z5114 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2479 u44 44),Z5843,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3454,(R (R Z7088 u88 88) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z7246,(R u65 Z127 65)⟩,⟨Z999,(R Z4734 u76 76),Z999,Z999⟩,⟨Z1848,Z5306,Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6252,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,(R Z4050 u76 76),(R Z7409 u88 88),Z349⟩,⟨(R Z1179 u88 88),Z4867,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R Z5424 u90 90),Z2130,Z2130⟩,⟨Z3101,Z6526,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4250,(R Z7556 u88 88),(R u15 Z621 15)⟩,⟨Z1387,(R Z5016 u76 76),Z1387,Z1387⟩,⟨Z2351,Z5639,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R (R Z6788 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4432,(R (R Z7718 u44 44) u108 108),(R u15 Z762 15)⟩,⟨Z1520,Z5170,Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z5915,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,(R Z7121 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z179,Z3848,(R Z7277 u104 104),Z179⟩,⟨Z1038,Z4767,Z1038,Z1038⟩,⟨(R u38 Z1926 38),(R Z5328 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2952 113),Z6335,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u76 76),Z7442,(R u65 Z434 65)⟩,⟨Z1259,(R Z4904 u76 76),Z1259,Z1259⟩,⟨(R Z2158 u44 44),Z5471,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3164 127),Z6568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4290,(R (R (R Z7613 u44 44) u104 104) u108 108),(R Z692 u6 6)⟩,⟨(R u32 Z1405 32),Z5057,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2367,Z5767,Z2367,Z2367⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6822 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4500,Z7758,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u32 Z1624 32),Z5198,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6006,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3572,(R (R (R Z7153 u44 44) u104 104) u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R (R Z7163 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z875,Z4564,Z7765,Z875⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5206,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z190,Z3860,Z7288,Z190⟩,⟨Z1053,Z4774,Z1053,Z1053⟩,⟨(R u38 Z1935 38),(R Z5336 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,(R Z6358 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u76 76),(R Z7472 u104 104),(R u65 Z447 65)⟩,⟨Z1277,(R Z4921 u76 76),Z1277,Z1277⟩,⟨Z2171,Z5486,Z2171,Z2171⟩,⟨Z3188,Z6607,Z3188,Z3188⟩⟩,⟨⟨(R Z697 u6 6),Z4300,Z7634,(R Z697 u6 6)⟩,⟨(R u32 Z1411 32),Z5069,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2380,Z5773,Z2380,Z2380⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z6834 u44 44) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R (R Z7197 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z935,Z4632,(R (R Z7811 u44 44) u108 108),Z935⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5229 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2719 49),Z6147,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u70 Z275 70),(R Z3919 u90 90),(R Z7336 u104 104),(R u70 Z275 70)⟩,⟨Z1087,(R Z4799 u90 90),Z1087,Z1087⟩,⟨(R Z2028 u104 104),Z5362,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6406,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z503,Z4150,(R Z7508 u88 88),Z503⟩,⟨Z1298,(R Z4944 u76 76),Z1298,Z1298⟩,⟨Z2230,(R Z5528 u90 90),Z2230,Z2230⟩,⟨Z3216,Z6670,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z728 15),Z4352,(R Z7669 u104 104),(R u15 Z728 15)⟩,⟨Z1480,Z5095,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5827,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3413,(R Z7046 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,Z7226,(R u65 Z70 65)⟩,⟨Z971,Z4692,(R (R Z7848 u44 44) u108 108),Z971⟩,⟨Z1813,Z5276,Z1813,Z1813⟩,⟨(R u120 Z2781 120),Z6194,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u15 Z314 15),Z4022,(R (R Z7383 u44 44) u108 108),(R u15 Z314 15)⟩,⟨(R Z1124 u88 88),Z4832,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2104,Z5404,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R (R Z6474 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4198 u90 90),(R Z7530 u88 88),(R u79 Z557 79)⟩,⟨Z1356,(R (R Z4971 u76 76) u90 90),Z1356,Z1356⟩,⟨Z2330,(R Z5579 u90 90),Z2330,Z2330⟩,⟨(R u63 Z3235 63),(R Z6750 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4398 u90 90),(R (R Z7700 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1507,Z5149,Z1507,Z1507⟩,⟨(R (R Z2505 u104 104) u108 108),Z5855,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z7255,Z141⟩,⟨Z1010,(R Z4741 u76 76),Z1010,Z1010⟩,⟨(R u38 Z1873 38),Z5314,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6287,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R Z377 u6 6),(R Z4060 u76 76),Z7426,(R Z377 u6 6)⟩,⟨(R u32 Z1187 32),Z4881,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2136,Z5431,Z2136,Z2136⟩,⟨(R Z3120 u108 108),(R Z6542 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4260 u90 90),(R Z7566 u88 88),(R u79 Z647 79)⟩,⟨Z1393,(R Z5032 u76 76),Z1393,Z1393⟩,⟨(R u38 Z2356 38),Z5685,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3258 127),(R Z6798 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4454,Z7729,(R u15 Z767 15)⟩,⟨Z1546,Z5178,Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z5960,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7174 u88 88),(R u65 Z20 65)⟩,⟨Z887,Z4572,(R (R Z7782 u44 44) u108 108),Z887⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5210,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6122,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨Z194,Z3866,(R Z7308 u88 88),Z194⟩,⟨Z1070,Z4780,Z1070,Z1070⟩,⟨(R u38 (R Z1948 u6 6) 38),Z5344,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2978,(R Z6363 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4120 u76 76),Z7484,Z455⟩,⟨(R Z1285 u90 90),(R Z4927 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2181,Z5499,Z2181,Z2181⟩,⟨Z3198,Z6622,Z3198,Z3198⟩⟩,⟨⟨(R u70 Z706 70),Z4312,Z7643,(R u70 Z706 70)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5074 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2387,Z5779,Z2387,Z2387⟩,⟨Z3318,(R (R Z6858 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7205 u88 88),(R u1 Z39 1)⟩,⟨Z941,Z4644,(R Z7822 u104 104),Z941⟩,⟨Z1774,(R Z5234 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2733 113),Z6154,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3984,Z7343,(R u70 Z285 70)⟩,⟨(R Z1097 u6 6),Z4807,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R u38 Z2034 38),Z5378,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3018,Z6418,Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4164,(R Z7513 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1302,(R Z4948 u76 76),Z1302,Z1302⟩,⟨(R Z2238 u108 108),(R Z5547 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3221,(R (R Z6676 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z734 15),Z4364,Z7677,(R u15 Z734 15)⟩,⟨Z1491,Z5101,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5833,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R (R Z7063 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z7236,(R u1 Z92 1)⟩,⟨Z976,Z4708,Z976,Z976⟩,⟨Z1818,Z5294,Z1818,Z1818⟩,⟨Z2806,(R (R Z6214 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z4032,(R Z7399 u88 88),(R u79 Z334 79)⟩,⟨Z1142,Z4839,Z1142,Z1142⟩,⟨Z2112,Z5410,Z2112,Z2112⟩,⟨Z3071,Z6490,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),Z4214,(R Z7542 u88 88),(R Z587 u44 44)⟩,⟨(R Z1364 u31 31),(R (R Z4975 u76 76) u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2343,Z5591,Z2343,Z2343⟩,⟨(R u63 Z3242 63),(R Z6765 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4406 u90 90),Z7708,(R u79 Z754 79)⟩,⟨(R u32 Z1513 32),Z5153,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2513 49),Z5862,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3493,Z7108,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3813,(R (R Z7267 u44 44) u108 108),Z160⟩,⟨(R Z1017 u88 88),(R Z4749 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1912,Z5320,Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z6306,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4070 u76 76),Z7433,(R u70 Z390 70)⟩,⟨(R u32 Z1196 32),Z4885,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2144,Z5447,Z2144,Z2144⟩,⟨(R u63 Z3140 63),(R (R Z6550 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4268,(R Z7581 u104 104),(R u79 Z658 79)⟩,⟨Z1397,(R Z5037 u76 76),Z1397,Z1397⟩,⟨Z2360,Z5703,Z2360,Z2360⟩,⟨(R u127 Z3262 127),(R Z6802 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4468,(R (R Z7743 u44 44) u108 108),(R u79 Z793 79)⟩,⟨(R Z1550 u96 96),Z5186,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2546 49),Z5982,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R (R Z7140 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R Z7183 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z4584,(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R Z914 u90 90) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5216,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u116 Z2690 116) 120),Z6130,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3875,(R (R Z7313 u88 88) u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1075,(R Z4785 u90 90),Z1075,Z1075⟩,⟨Z2002,Z5350,Z2002,Z2002⟩,⟨Z2989,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z475,Z4130,(R (R (R Z7496 u44 44) u88 88) u108 108),Z475⟩,⟨Z1290,(R Z4933 u76 76),Z1290,Z1290⟩,⟨(R Z2185 u108 108),(R Z5509 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3202,(R (R (R Z6634 u44 44) u104 104) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u70 Z712 70),Z4324,Z7648,(R u70 Z712 70)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5081,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z5785,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3351,(R (R Z6874 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3697,(R Z7211 u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4656,(R Z7828 u104 104),Z952⟩,⟨Z1796,Z5243,Z1796,Z1796⟩,⟨(R u113 Z2744 113),Z6168,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z3994 u90 90),Z7347,(R (R u70 Z295 70) u102 102)⟩,⟨(R u70 Z1108 70),Z4812,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u38 Z2041 38),Z5393,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3025 63),Z6442,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4176,(R Z7518 u88 88),(R u15 Z513 15)⟩,⟨Z1306,(R Z4953 u76 76),Z1306,Z1306⟩,⟨Z2300,(R Z5562 u90 90),Z2300,Z2300⟩,⟨Z3225,(R (R Z6686 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z742 79),(R Z4372 u90 90),Z7683,(R u79 Z742 79)⟩,⟨Z1497,(R Z5108 u90 90),Z1497,Z1497⟩,⟨(R Z2476 u44 44),Z5839,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3439,(R Z7082 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R Z7241 u104 104),(R u65 Z117 65)⟩,⟨Z984,Z4720,Z984,Z984⟩,⟨Z1831,Z5299,Z1831,Z1831⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6230,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4044,(R (R Z7404 u88 88) u104 104),(R u79 Z343 79)⟩,⟨Z1168,Z4863,Z1168,Z1168⟩,⟨Z2121,(R Z5418 u90 90),Z2121,Z2121⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z6514 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z591 u44 44),Z4238,(R (R Z7550 u88 88) u104 104),(R Z591 u44 44)⟩,⟨Z1371,(R Z4989 u76 76),Z1371,Z1371⟩,⟨Z2348,Z5628,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4418 u90 90),(R Z7714 u104 104),(R u15 Z759 15)⟩,⟨Z1517,Z5166,Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z5899 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R (R Z7113 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3830,(R (R (R Z7273 u44 44) u104 104) u108 108),Z165⟩,⟨Z1031,(R Z4754 u90 90),Z1031,Z1031⟩,⟨(R Z1920 u102 102),Z5325,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4084 u76 76),(R Z7437 u104 104),(R u1 Z415 1)⟩,⟨Z1236,Z4896,Z1236,Z1236⟩,⟨Z2154,Z5467,Z2154,Z2154⟩,⟨(R u127 Z3154 127),Z6562,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4284,(R (R Z7592 u44 44) u108 108),Z677⟩,⟨(R u32 Z1401 32),(R Z5047 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2364,Z5763,Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R (R Z6813 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4488,(R Z7752 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5194 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z5994,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3561,Z7148,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7191,(R u65 Z28 65)⟩,⟨Z924,Z4624,Z7804,Z924⟩,⟨Z1753,(R Z5222 u90 90),Z1753,Z1753⟩,⟨(R u116 (R Z2697 u114 114) 116),Z6138,(R u116 (R Z2697 u114 114) 116),(R u116 (R Z2697 u114 114) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7320,(R u65 Z233 65)⟩,⟨Z1080,Z4792,Z1080,Z1080⟩,⟨Z2022,Z5356,Z2022,Z2022⟩,⟨Z2994,(R Z6394 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z483,Z4138,(R Z7504 u88 88),Z483⟩,⟨Z1294,(R (R Z4938 u76 76) u90 90),Z1294,Z1294⟩,⟨(R Z2210 u44 44),(R Z5519 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,(R Z6650 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u70 Z717 70),Z4340,(R (R Z7655 u44 44) u108 108),(R u70 Z717 70)⟩,⟨(R Z1469 u31 31),Z5087,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2400 u102 102),Z5822,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3393,Z7040,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3710,Z7216,(R u70 (R u65 Z66 65) 70)⟩,⟨Z966,Z4672,(R (R Z7835 u44 44) u108 108),Z966⟩,⟨Z1800,Z5257,Z1800,Z1800⟩,⟨Z2762,Z6186,Z2762,Z2762⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z4010,(R (R Z7357 u44 44) u108 108),(R (R u70 Z299 70) u102 102)⟩,⟨(R u70 Z1119 70),(R Z4824 u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2083,Z5399,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6452,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4188,(R (R Z7524 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1314,(R Z4962 u76 76),Z1314,Z1314⟩,⟨Z2321,(R Z5571 u90 90),Z2321,Z2321⟩,⟨Z3229,Z6698,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z746 79),(R Z4384 u90 90),(R (R Z7692 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u32 Z1502 32),Z5128,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5845,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3456,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z7247,(R u65 Z128 65)⟩,⟨(R u116 Z1000 116),(R Z4735 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u116 Z1854 116),Z5308,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2847 127),Z6255,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,(R Z4052 u76 76),Z7411,Z353⟩,⟨(R Z1180 u88 88),Z4876,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R Z5426 u90 90),Z2131,Z2131⟩,⟨(R u116 Z3106 116),Z6530,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4254,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z622 15)⟩,⟨Z1388,(R Z5017 u76 76),Z1388,Z1388⟩,⟨Z2352,Z5643,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z6793 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4440,(R (R Z7723 u44 44) u108 108),(R u15 Z763 15)⟩,⟨Z1525,Z5171,Z1525,Z1525⟩,⟨(R u113 Z2533 113),(R (R Z5935 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3519,Z7122,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z180,Z3849,(R (R Z7278 u44 44) u108 108),Z180⟩,⟨Z1046,Z4768,Z1046,Z1046⟩,⟨(R u38 Z1927 38),(R Z5330 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2953 113),Z6342,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),Z7443,(R u65 Z437 65)⟩,⟨Z1260,(R Z4905 u76 76),Z1260,Z1260⟩,⟨Z2167,Z5472,Z2167,Z2167⟩,⟨(R u127 Z3165 127),(R (R Z6582 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4292,(R Z7617 u104 104),(R Z693 u6 6)⟩,⟨(R u32 Z1406 32),(R Z5059 u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u38 Z2368 38),Z5768,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6824 u44 44) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4508,(R (R Z7759 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5200,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6010 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3575,(R Z7154 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7165 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z877,Z4566,Z7768,Z877⟩,⟨Z1659,Z5207,Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6110,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3861,(R Z7293 u88 88),(R Z191 u76 76)⟩,⟨Z1058,Z4776,Z1058,Z1058⟩,⟨(R u38 Z1936 38),(R Z5338 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,(R Z6359 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4114 u76 76),(R (R Z7479 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1280,(R Z4922 u76 76),Z1280,Z1280⟩,⟨Z2172,Z5487,Z2172,Z2172⟩,⟨Z3194,(R (R Z6610 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u70 Z702 70),Z4306,(R Z7636 u104 104),(R u70 Z702 70)⟩,⟨(R u32 Z1412 32),Z5071,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2381,Z5774,Z2381,Z2381⟩,⟨(R u127 Z3296 127),Z6840,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R Z7202 u88 88),(R u65 Z34 65)⟩,⟨Z938,Z4634,Z7813,Z938⟩,⟨Z1765,(R Z5230 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 Z276 70),(R Z3974 u76 76),(R (R Z7338 u44 44) u108 108),(R u70 Z276 70)⟩,⟨Z1089,Z4803,Z1089,Z1089⟩,⟨Z2029,Z5374,Z2029,Z2029⟩,⟨(R (R Z3015 u90 90) u114 114),Z6408,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4152,(R Z7510 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1299,(R Z4945 u76 76),Z1299,Z1299⟩,⟨Z2235,(R Z5530 u90 90),Z2235,Z2235⟩,⟨Z3217,Z6672,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z730 15),Z4354,(R Z7671 u104 104),(R u15 Z730 15)⟩,⟨Z1481,Z5097,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5828,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,(R (R Z7048 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7227,(R u65 Z71 65)⟩,⟨Z972,Z4694,Z7851,Z972⟩,⟨Z1814,Z5285,Z1814,Z1814⟩,⟨(R u120 Z2783 120),Z6198,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4024,(R (R Z7388 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1129,Z4833,Z1129,Z1129⟩,⟨Z2107,Z5406,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R (R Z6475 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4200 u90 90),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z562 u76 76)⟩,⟨Z1357,(R (R Z4972 u76 76) u90 90),Z1357,Z1357⟩,⟨Z2338,(R Z5582 u90 90),Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z6757 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4400 u90 90),(R Z7705 u104 104),(R u79 Z751 79)⟩,⟨Z1510,Z5150,Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z5856,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R (R Z7102 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3773,Z7256,Z150⟩,⟨(R u116 Z1011 116),(R Z4745 u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1886,Z5315,Z1886,Z1886⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6292,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨Z378,(R Z4062 u76 76),(R Z7427 u104 104),Z378⟩,⟨Z1188,Z4882,Z1188,Z1188⟩,⟨Z2141,Z5436,Z2141,Z2141⟩,⟨Z3124,Z6546,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4262,Z7567,(R u79 Z648 79)⟩,⟨Z1394,(R Z5034 u76 76),Z1394,Z1394⟩,⟨(R u38 Z2357 38),Z5688,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3259 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4456,(R (R Z7736 u44 44) u108 108),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5179,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z5962,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3538,(R Z7130 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7176,(R u65 Z21 65)⟩,⟨Z888,Z4574,(R (R Z7787 u44 44) u108 108),Z888⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u116 Z2679 116) 120),Z6123,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R Z7309 u88 88),(R u1 Z207 1)⟩,⟨Z1071,Z4782,Z1071,Z1071⟩,⟨(R u38 (R Z1950 u6 6) 38),Z5345,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2981,(R (R Z6374 u88 88) u104 104),Z2981,Z2981⟩⟩,⟨⟨Z459,Z4122,(R Z7489 u88 88),Z459⟩,⟨(R Z1286 u90 90),(R Z4929 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2182,Z5504,Z2182,Z2182⟩,⟨Z3199,Z6623,Z3199,Z3199⟩⟩,⟨⟨(R u70 Z708 70),(R Z4314 u90 90),(R Z7645 u104 104),(R u70 Z708 70)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5075,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2390,Z5781,Z2390,Z2390⟩,⟨Z3324,(R (R (R Z6864 u44 44) u104 104) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R Z7207 u88 88),(R u1 Z43 1)⟩,⟨Z948,Z4646,(R (R (R Z7823 u44 44) u104 104) u108 108),Z948⟩,⟨Z1785,Z5237,Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6162,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 Z287 70),Z3986,Z7344,(R u70 Z287 70)⟩,⟨(R Z1100 u6 6),Z4808,(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z2035,Z5380,Z2035,Z2035⟩,⟨(R u63 Z3019 63),(R (R Z6430 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4168,(R Z7514 u88 88),(R Z510 u90 90)⟩,⟨Z1303,(R Z4950 u76 76),Z1303,Z1303⟩,⟨(R Z2240 u108 108),(R Z5549 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,(R (R Z6682 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z735 15),Z4366,(R (R Z7678 u44 44) u108 108),(R u15 Z735 15)⟩,⟨Z1494,(R Z5102 u90 90),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3433,Z7071,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7237,(R u1 Z104 1)⟩,⟨Z978,Z4714,Z978,Z978⟩,⟨Z1819,Z5296,Z1819,Z1819⟩,⟨(R u63 Z2824 63),(R (R Z6216 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,(R Z7400 u88 88),(R u79 Z335 79)⟩,⟨(R Z1153 u31 31),Z4860,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2113,Z5413,Z2113,Z2113⟩,⟨(R Z3093 u52 52),Z6492,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z588 u44 44),Z4216,(R Z7544 u88 88),(R Z588 u44 44)⟩,⟨(R Z1366 u31 31),(R (R Z4977 u76 76) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2344,Z5613,Z2344,Z2344⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6767,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4408 u90 90),Z7711,(R u79 Z755 79)⟩,⟨(R u32 Z1514 32),Z5155,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2514 49),Z5864,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,Z7110,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3816,Z7268,Z161⟩,⟨Z1023,Z4751,Z1023,Z1023⟩,⟨Z1917,Z5321,Z1917,Z1917⟩,⟨(R u49 Z2921 49),Z6310,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4072 u76 76),Z7434,(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1199 32),Z4889,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2145,Z5450,Z2145,Z2145⟩,⟨(R u127 Z3151 127),(R (R Z6551 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4274,(R (R Z7583 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1398,(R Z5042 u76 76),Z1398,Z1398⟩,⟨Z2361,Z5704,Z2361,Z2361⟩,⟨(R u127 Z3263 127),(R Z6804 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4476,Z7744,(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1551 u90 90),Z5188,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2547 49),Z5990,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R Z7145 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7184,(R u65 Z25 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4586,(R Z7799 u104 104),(R (R Z915 u90 90) u114 114)⟩,⟨Z1712,Z5218,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6131,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3876,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1076,Z4786,Z1076,Z1076⟩,⟨Z2015,Z5351,Z2015,Z2015⟩,⟨Z2990,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z478,Z4132,(R Z7501 u88 88),Z478⟩,⟨Z1291,(R Z4935 u76 76),Z1291,Z1291⟩,⟨(R Z2186 u108 108),(R Z5514 u90 90),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3203,(R (R (R Z6635 u44 44) u104 104) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z714 70),Z4330,Z7650,(R u70 Z714 70)⟩,⟨Z1447,Z5082,Z1447,Z1447⟩,⟨Z2397,Z5817,Z2397,Z2397⟩,⟨Z3352,(R (R Z6876 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R Z7213 u88 88),(R u65 Z63 65)⟩,⟨Z960,Z4658,(R Z7829 u104 104),Z960⟩,⟨Z1797,Z5245,Z1797,Z1797⟩,⟨(R u113 Z2745 113),Z6174,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z3996 u90 90),(R (R Z7348 u44 44) u108 108),(R (R u70 Z296 70) u102 102)⟩,⟨(R u70 Z1110 70),(R Z4813 u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u38 Z2043 38),Z5395,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3037 63),Z6446,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4182,(R Z7520 u88 88),(R u15 Z518 15)⟩,⟨Z1307,(R Z4956 u76 76),Z1307,Z1307⟩,⟨Z2316,(R Z5564 u90 90),Z2316,Z2316⟩,⟨Z3226,(R (R Z6687 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z743 79),(R Z4374 u90 90),Z7688,(R u79 Z743 79)⟩,⟨Z1499,(R Z5111 u90 90),Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z5841,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3451,(R Z7083 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z7243 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z987,Z4732,Z987,Z987⟩,⟨(R (R Z1843 u44 44) u52 52),Z5303,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6232,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4046,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z4864,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,(R Z5419 u90 90),Z2122,Z2122⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6516 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z618,Z4246,(R (R Z7551 u88 88) u104 104),Z618⟩,⟨Z1375,(R Z5013 u76 76),Z1375,Z1375⟩,⟨Z2349,Z5630,Z2349,Z2349⟩,⟨(R u127 Z3251 127),Z6775,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4419 u90 90),(R Z7716 u104 104),(R u15 Z760 15)⟩,⟨Z1518,Z5167,Z1518,Z1518⟩,⟨(R u113 Z2530 113),Z5907,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3501,Z7117,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z173,Z3842,(R Z7274 u104 104),Z173⟩,⟨Z1032,Z4755,Z1032,Z1032⟩,⟨(R Z1922 u102 102),Z5326,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4090 u76 76),Z7438,(R u1 Z420 1)⟩,⟨Z1247,Z4899,Z1247,Z1247⟩,⟨Z2155,Z5468,Z2155,Z2155⟩,⟨(R u127 Z3162 127),Z6563,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z683,Z4286,Z7596,Z683⟩,⟨Z1402,(R Z5052 u76 76),Z1402,Z1402⟩,⟨(R u38 Z2365 38),Z5764,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6818,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4494,(R Z7753 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5195,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z5999,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3564,Z7151,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,Z7192,(R u65 Z29 65)⟩,⟨Z925,Z4626,Z7807,Z925⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5223 u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2700,Z6139,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7321,(R u65 Z237 65)⟩,⟨Z1081,Z4795,Z1081,Z1081⟩,⟨(R Z2024 u104 104),Z5358,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2997,(R Z6398 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z484,Z4140,(R (R Z7505 u88 88) u104 104),Z484⟩,⟨Z1295,(R Z4939 u76 76),Z1295,Z1295⟩,⟨(R Z2212 u44 44),(R Z5520 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3212,(R (R Z6654 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z720,Z4342,(R Z7660 u104 104),Z720⟩,⟨(R Z1470 u31 31),(R Z5088 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2401,Z5823,Z2401,Z2401⟩,⟨Z3395,Z7041,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3716,Z7217,(R u70 (R u65 Z67 65) 70)⟩,⟨Z967,Z4676,(R (R Z7836 u44 44) u108 108),Z967⟩,⟨Z1808,Z5269,Z1808,Z1808⟩,⟨(R u38 Z2770 38),Z6188,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z300,Z4012,(R Z7370 u104 104),Z300⟩,⟨Z1120,(R Z4825 u90 90),Z1120,Z1120⟩,⟨Z2084,Z5401,Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z6454,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4190,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1341,(R Z4964 u76 76),Z1341,Z1341⟩,⟨Z2326,(R Z5573 u90 90),Z2326,Z2326⟩,⟨(R u63 Z3232 63),Z6710,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4390 u90 90),Z7693,(R u79 Z747 79)⟩,⟨(R u32 Z1503 32),Z5134,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5848,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3458,(R Z7093 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7249,(R u65 Z129 65)⟩,⟨Z1004,(R Z4736 u76 76),Z1004,Z1004⟩,⟨(R u116 Z1860 116),Z5309,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2849 127),(R (R Z6274 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z372,(R Z4054 u76 76),Z7412,Z372⟩,⟨Z1181,Z4877,Z1181,Z1181⟩,⟨Z2133,(R Z5427 u90 90),Z2133,Z2133⟩,⟨(R u116 Z3108 116),Z6532,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4256,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z634 15)⟩,⟨Z1389,(R Z5019 u76 76),Z1389,Z1389⟩,⟨(R u38 Z2353 38),Z5670,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3255 127),(R Z6794 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4444,(R (R Z7725 u44 44) u108 108),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1534,Z5172,Z1534,Z1534⟩,⟨(R u113 Z2534 113),Z5947,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3527,(R (R Z7123 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z186,Z3854,(R (R Z7283 u44 44) u108 108),Z186⟩,⟨Z1048,Z4769,Z1048,Z1048⟩,⟨(R u38 Z1929 38),(R Z5332 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2955 113),Z6346,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R (R Z7448 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1261,(R Z4906 u76 76),Z1261,Z1261⟩,⟨Z2168,Z5481,Z2168,Z2168⟩,⟨(R u127 Z3166 127),(R (R Z6583 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4294,(R (R Z7625 u44 44) u108 108),Z694⟩,⟨(R u32 Z1407 32),Z5063,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2375,Z5769,Z2375,Z2375⟩,⟨(R u127 Z3291 127),Z6829,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4510,(R (R Z7761 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5201,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6011 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3589,(R Z7156 u104 104),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34983 ok34983)
