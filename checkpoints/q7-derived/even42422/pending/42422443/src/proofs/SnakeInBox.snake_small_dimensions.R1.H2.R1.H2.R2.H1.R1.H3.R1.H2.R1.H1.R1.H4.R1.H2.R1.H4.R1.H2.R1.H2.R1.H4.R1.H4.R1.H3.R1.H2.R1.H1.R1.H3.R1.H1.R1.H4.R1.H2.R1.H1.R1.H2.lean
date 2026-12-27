import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s34404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 990899679288590344) (lf 57349)) (node (lf 417827) (lf 1080977173353726030) (lf 9002947960054632546364) (lf 417827)) (node (lf 1053962173196812426) (lf 8855392010868080934952) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642313) (lf 860285394489851912) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 1098986070614114316) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 1116988373152940048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 589888) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 990873288258060308) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 117660831105040) (lf 9002920916466635718676) (lf 14161436819)) (node (lf 133603213598867) (lf 1135024762163740688) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711868629) (lf 9150593966940080570422) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 122608701341752) (lf 16712016057) (lf 16712016057))) (node (node (lf 33537050976269) (lf 14228676692) (lf 990899681301856294) (lf 33537050976269)) (node (lf 516143) (lf 9298113862040845713436) (lf 516143) (lf 516143)) (node (lf 1135030266232520860) (lf 1117005965339246668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 1044957723861254236) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597575) (lf 3506491) (lf 8560235080896750436360) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 1008926174237950042) (lf 1098989372907094090) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 116559910174766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266891) (lf 860268902083624972) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3309923) (lf 6789140490831622602772) (lf 11476885643)) (node (lf 12684976293) (lf 100060658843664) (lf 12684976293) (lf 12684976293)) (node (lf 133605092909203) (lf 16107044936) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329300565) (lf 1004411579561197604) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954848892909928580) (lf 927848736091652124) (lf 7748434241857140441124) (lf 954848892909928580)) (node (lf 135801968418983) (lf 8043537106642709839900) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 116553870311488) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 114362363281471) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 1080971125167358006) (lf 8117504234619358806058) (lf 103914654638221)) (node (lf 1728707) (lf 11274813480) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 1135030259721961548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 6124985639985762959368) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 6936714439023520940044) (lf 11074084997)) (node (lf 2751782949) (lf 783712100156669968) (lf 8117513257211776352326) (lf 2751782949)) (node (lf 1712209) (lf 1135002771931004974) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 891817738975625228) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3408249) (lf 7674647256766074994708) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 131948912050192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916741) (lf 136353267253326) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 860290894061338662) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515671) (lf 107213658587176) (lf 990899681167638564) (lf 1515671)) (node (lf 136351858475176) (lf 117658213859356) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 1135026961187029056) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050845) (lf 134155385471092) (lf 17249050845) (lf 17249050845))) (node (node (lf 221207) (lf 123158389325888) (lf 9003056040948131495986) (lf 221207)) (node (lf 98531217821735768159698950) (lf 837761894499958824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 8265123246295321624660) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 882795696045195272) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 7674674273965792755724) (lf 9597689991)) (node (lf 3825541129) (lf 927833887449874448) (lf 9003002015344788996178) (lf 3825541129)) (node (lf 62127843418129) (lf 12214403126) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 1004393986301149204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 3506559) (lf 8117414150532183326740) (lf 2214731785)) (node (lf 4362412049) (lf 123151745384464) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206549) (lf 136355548954736) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 107763548807210) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107127819) (lf 927848737299611694) (lf 8560235096289913225252) (lf 6107127819)) (node (lf 1548349) (lf 927827290380369948) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1008919572671742024) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 1044957722653294666) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 116561319460940) (lf 8560280143281303289912) (lf 1826967)) (node (lf 1477237857751474184) (lf 954855485617012776) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 6912794663) (lf 105015306608690) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 882803392626704392) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 7674737322161552801800) (lf 90119)) (node (lf 1466531) (lf 981901280086278228) (lf 9003002003250161090620) (lf 1466531)) (node (lf 51132458688525) (lf 9298140890235679752232) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751456828358694338600) (lf 122608700948488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11342520455) (lf 3539291) (lf 7748542315054057996300) (lf 11342520455)) (node (lf 1400875) (lf 524304) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 14362001472) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 1044957719029415956) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 131952334995472) (lf 9002947938064399990804) (lf 10182981046450943836164)) (node (lf 1089973376418857106) (lf 1117015860944044048) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2040023) (lf 1008908577555447866) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 107764958855228) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 16107724912) (lf 8560226090190170095654) (lf 85835946946058649289785356)) (node (lf 4362575929) (lf 95668786282536) (lf 4362575929) (lf 4362575929)) (node (lf 794719) (lf 1008922871206674508) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 1099005867393450088) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3350935) (lf 6051198665889813790732) (lf 1335443)) (node (lf 96218610196615) (lf 1117012567442522202) (lf 1098992671441977424) (lf 96218610196615)) (node (lf 131405666967751) (lf 136351119769646) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925323) (lf 738667311078342668) (lf 1925323) (lf 1925323))) (node (node (lf 42332338626571) (lf 3260777) (lf 7674584206371291693076) (lf 42332338626571)) (node (lf 1548459) (lf 102258876825616) (lf 1548459) (lf 1548459)) (node (lf 8929188018558074372242) (lf 14227767372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 936838888822538276) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237127) (lf 1080953531236483100) (lf 7674674287159932289060) (lf 1237127)) (node (lf 9076653869361651826838) (lf 9297915703657241051164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 131948912148544) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 115461875818578) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 927848738104918074) (lf 882808893003497522) (lf 121506572181645)) (node (lf 116561454579844) (lf 116559507521576) (lf 116561454579844) (lf 116561454579844)) (node (lf 15101304993) (lf 8265096221399022469198) (lf 15101304993) (lf 15101304993)) (node (lf 3326211) (lf 6936642379230459625480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 8117306059743079727116) (lf 13221601413)) (node (lf 3825541159) (lf 85766739034128) (lf 7748569370736682729546) (lf 3825541159)) (node (lf 44535523155985) (lf 927837185985052718) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927759) (lf 1004413776973873164) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 3219847) (lf 882806691966943252) (lf 5301985295)) (node (lf 131403384938639) (lf 113254932742160) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 136353669906516) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 122608701194278) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220745) (lf 963877533915988008) (lf 7748524313849688014884) (lf 1220745)) (node (lf 94905178124558541550665754) (lf 136349911810076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 1117024657037197376) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 1004417079401119814) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614215221262) (lf 13086851144) (lf 909834889216999480) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 92363809095720) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925315) (lf 9298167936022699835476) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 7748371176069194350600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 9002839847275296391180) (lf 11208351879)) (node (lf 101716168335525) (lf 1080956277062172688) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192721) (lf 131953610063926) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 107764958527508) (lf 7584161873) (lf 7584161873))) (node (node (lf 3422724115) (lf 107213658325008) (lf 936856484565352468) (lf 3422724115)) (node (lf 1369129474180055056) (lf 954876376337989648) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 65426781003847) (lf 100060390490166) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 107764958773298) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 9003056033251550101540) (lf 12550643867)) (node (lf 68723839311901) (lf 1134992876326420508) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218715) (lf 981902372551442504) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 1004423677142073424) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 123156241842252) (lf 936856487249707068) (lf 2214830097)) (node (lf 58829979623499) (lf 1080956277062434856) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257831) (lf 122608834625599) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 7674674271766769500168) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 7748542312855034740744) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1117009268907638868) (lf 945864786552963142) (lf 10773348921001831055364)) (node (lf 12249052440094493458444) (lf 9150666016837537234984) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803241) (lf 945830694914506760) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033271307) (lf 3408225) (lf 8560226075896518934540) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 14227767312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 16643981376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 765702102982148132) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521843716) (lf 878297595318222876) (lf 9003056024455457079316) (lf 1243039678521843716)) (node (lf 31339772796951) (lf 6420223628153316507676) (lf 31339772796951) (lf 31339772796951)) (node (lf 2040033) (lf 8265096210403906191418) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 1004423675799896124) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 107214598045750) (lf 882806693443338282) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 783718698971414568) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843423) (lf 1008923970718318668) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 6936606350433440595976) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3506497) (lf 882786900220477452) (lf 872488965)) (node (lf 100617059360903) (lf 1117015865977405536) (lf 1044956072983199836) (lf 100617059360903)) (node (lf 113813078204559) (lf 8855256906177794457646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1004393985764278284) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9002749779680795328532) (lf 9887580933094851559428)) (node (lf 1351821) (lf 1135009369000722448) (lf 1351821) (lf 1351821)) (node (lf 64327672045651) (lf 16107044940) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 1004423674189283364) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642899) (lf 878297596123529256) (lf 7453331372673524531236) (lf 14429642899)) (node (lf 66524816023607) (lf 8855220867485170778140) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1080980466318344256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675216444) (lf 120959433957468) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117288054694580748428) (lf 1135014320964337722) (lf 990899682107162674) (lf 8117288054694580748428)) (node (lf 56630687899719) (lf 131952670539816) (lf 56630687899719) (lf 56630687899719)) (node (lf 843877) (lf 9298122896727891165262) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 7674512142180183867400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 8117315066942334484492) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 1134992876326060048) (lf 9003056054142271029322) (lf 57728185999399)) (node (lf 62128917192783) (lf 8265105211006091182126) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1044940126306500620) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3416479) (lf 8117396136133673811988) (lf 13892706439)) (node (lf 1071961176664227982) (lf 123151745351696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 136353804124246) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 945860936248999974) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515681) (lf 1135014319756378152) (lf 8117477209723059650596) (lf 1515681)) (node (lf 138001394393243) (lf 9150404801462079504412) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767885) (lf 117653516157000) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056879) (lf 1004423676470984774) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 119859854393416) (lf 1044942878038360120) (lf 1564833)) (node (lf 8486466157489704943750) (lf 963862685005905960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1089999768120737954) (lf 8855446079352376918102) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3375389) (lf 6789149491433807593480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 8117414146134136815628) (lf 13356032135)) (node (lf 128105521160359) (lf 819750793317302288) (lf 128105521160359) (lf 128105521160359)) (node (lf 101553901350691461298454544) (lf 12482838586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952553) (lf 1004411578487455764) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 107214597963792) (lf 1098986071150985236) (lf 10134659219)) (node (lf 1369155863667081232) (lf 981901273039798288) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 12618104422856248573974) (lf 1008906378532094006) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283625) (lf 909832140035276850) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 7674674288259443916838) (lf 12550627467)) (node (lf 16980091067) (lf 1008892084881031196) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766813) (lf 1008926169741606984) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 1004423677276291154) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 136352529055820) (lf 1098986073835339836) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 954855485617045544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 666607515869544456) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 7305757404690416893960) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8117504215927661133832) (lf 1597573)) (node (lf 92370051022980) (lf 1080981569252753494) (lf 936859786321461322) (lf 92370051022980)) (node (lf 61028331806791) (lf 11677466670) (lf 61028331806791) (lf 61028331806791)) (node (lf 136355080093864) (lf 1004423672310235144) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11476770955) (lf 3514795) (lf 9002956940865608237068) (lf 11476770955)) (node (lf 12550758539) (lf 16107044880) (lf 12550758539) (lf 12550758539)) (node (lf 133605361361107) (lf 14227767368) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 107764958658596) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 107212853215260) (lf 7674593222366639472676) (lf 10537312389)) (node (lf 135802102669491) (lf 756690504137375772) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 131948912115776) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 122608835657798) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 963877534855512118) (lf 936856486041747498) (lf 121506572230797)) (node (lf 680003) (lf 8855220874082240544808) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1008926169741606988) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 8117197971152999383048) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 8117234002149041668108) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1117024662070427760) (lf 7748569368537659473990) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 963865983540789294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974507) (lf 860288693293219852) (lf 1974507) (lf 1974507))) (node (node (lf 9887797112474236461060) (lf 3277173) (lf 9002758786880050085908) (lf 9887797112474236461060)) (node (lf 3154468903) (lf 116553870213136) (lf 3154468903) (lf 3154468903)) (node (lf 1531287651155091538) (lf 117661569302606) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 138555110105300) (lf 860285396503117862) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 10134659209) (lf 13087604776) (lf 891820489365307428) (lf 10134659209)) (node (lf 12416639145) (lf 10469572636) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 1080981565829988416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 127556503011423) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117414157133615890572) (lf 116561319460928) (lf 9002920932959310135346) (lf 8117414157133615890572)) (node (lf 98531217821735768226848834) (lf 7896026211044618059816) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942183) (lf 8855446074954330406990) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 6125057697579801018376) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 7748434228663000907788) (lf 2617368583)) (node (lf 7046766629) (lf 837761893560287248) (lf 8560280156475442823248) (lf 7046766629)) (node (lf 62127843418185) (lf 9150593962542034059310) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 860277698713649172) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 3539325) (lf 7305757411287486660628) (lf 1140957193)) (node (lf 7583686697) (lf 113254932774928) (lf 7583686697) (lf 7583686697)) (node (lf 14295802005) (lf 138553095848026) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 1098983323579875366) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 878304193596047406) (lf 8117504231320823922724) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 1080949679992602652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 136347495530568) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007711) (lf 936859785985917002) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 131954482479176) (lf 7748569360841078079544) (lf 1564827)) (node (lf 57729796874249) (lf 1116985074618204200) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 8855446081551400173658) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8117315064743311228936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133315338245) (lf 3408215) (lf 936856484028481548) (lf 40133315338245)) (node (lf 128104447385737) (lf 954858784151683088) (lf 128104447385737) (lf 128104447385737)) (node (lf 16107839694) (lf 123157785346106) (lf 16107839694) (lf 16107839694)) (node (lf 1990771) (lf 936853735786283028) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 13086851088) (lf 7674755343157132083220) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 981902372551442448) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650887) (lf 1008906378532192310) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 1004423675128807474) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 1597504) (lf 8560136018197622521894) (lf 1286173)) (node (lf 1564735) (lf 7896134290838605381660) (lf 1564735) (lf 1564735)) (node (lf 139103053717661) (lf 963883575726948428) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 1098993765584724050) (lf 1958079) (lf 1958079))) (node (node (lf 1843361) (lf 981897981551394894) (lf 8117477222917199183932) (lf 1843361)) (node (lf 120410416439435) (lf 1134999473396219944) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642343) (lf 860277697908342792) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 9002857859474782650376) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 1044942874817134600) (lf 90117)) (node (lf 1351843) (lf 1117005970372755534) (lf 8117513251714218213436) (lf 1351843)) (node (lf 8634058124478159274122) (lf 9150539916047970631720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 1004403881100640264) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740205152082650513412) (lf 3391835) (lf 7674737324360576057356) (lf 9740205152082650513412)) (node (lf 8560118005452542083208) (lf 1135002771930857488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033618231379) (lf 622656) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1004423673115541524) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 119859854393360) (lf 7748569341049868779540) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 1008926169741606928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761493) (lf 102259682181178) (lf 1761493) (lf 1761493)) (node (lf 9445854497302812360888) (lf 1004411580903374904) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237020685) (lf 14362894422) (lf 1044942876830400550) (lf 51129237020685)) (node (lf 1564859) (lf 8265123215508996046876) (lf 1564859) (lf 1564859)) (node (lf 1135028616763703452) (lf 1135020364117164108) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067521) (lf 1098999263142862940) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8560280116893024223240) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1008926176385433690) (lf 945870284111102032) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 117659421818926) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 666609717040283660) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3342691) (lf 6936714443421567451156) (lf 13624369291)) (node (lf 11476967565) (lf 1008906378532012048) (lf 11476967565) (lf 11476967565)) (node (lf 133605361344659) (lf 16643981384) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 909832139095752740) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 963877533110681628) (lf 9002812838871671652388) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8264898035527627112476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 117653516156992) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 114362364190800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 1135014320695902262) (lf 8560226092389193351210) (lf 121506840682637)) (node (lf 14228693186) (lf 11274879016) (lf 14228693186) (lf 14228693186)) (node (lf 12987084341976450596896) (lf 1135043453861691468) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260675) (lf 6272559592575707807752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 882795696313630732) (lf 13221568645)) (node (lf 31338833174565) (lf 10469212176) (lf 8560235114981610897478) (lf 31338833174565)) (node (lf 44535523156041) (lf 95662612480046) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211051) (lf 891789698409218060) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3424633) (lf 8117369114535909539860) (lf 1140973575)) (node (lf 96218744414351) (lf 136347495432208) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 119860995244116) (lf 16443416787) (lf 16443416787)) (node (lf 7986667575) (lf 1004406082137194534) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805747849) (lf 107213658619944) (lf 1044942876696182820) (lf 10805747849)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 1080987063388209216) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050813) (lf 909835989198389318) (lf 17249050813) (lf 17249050813))) (node (node (lf 221199) (lf 131954482479168) (lf 882808893406150712) (lf 221199)) (node (lf 127008023109831) (lf 837761894768394280) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 9298140914424935563348) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 7305649318299359805448) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 7748461250260765179916) (lf 10134560903)) (node (lf 7046897705) (lf 954855485616750608) (lf 9003056058540317540434) (lf 7046897705)) (node (lf 62128917192777) (lf 12214435894) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1004396185324437524) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1597475) (lf 8560136008302017871892) (lf 5435957257)) (node (lf 7583834153) (lf 131948912148496) (lf 7583834153) (lf 7583834153)) (node (lf 134704470204565) (lf 138554572243056) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515448) (lf 909832139498405930) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107389979) (lf 954870335063883822) (lf 9002956954059747770404) (lf 6107389979)) (node (lf 35738222026781) (lf 963856087936204828) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 1080977167783411784) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 1098989367538212938) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 117658683621452) (lf 9003002001051137835064) (lf 1564815)) (node (lf 1663051) (lf 963862685005971496) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 105015709261880) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 9002812823478508863496) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3326257) (lf 7748524298456525225992) (lf 155655)) (node (lf 1351717) (lf 1008922875703066708) (lf 9003056046445689634876) (lf 1351717)) (node (lf 51132727140365) (lf 8855446054063609479208) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803303) (lf 1004411577682149384) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520453) (lf 3342685) (lf 8117477196528920117260) (lf 11342520453)) (node (lf 58827831861259) (lf 589840) (lf 58827831861259) (lf 58827831861259)) (node (lf 63228026216531) (lf 14630469696) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 1098959680724262932) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678521843730) (lf 131954482479120) (lf 8117513229723985657876) (lf 1243039678521843730)) (node (lf 8929061901273685835922) (lf 1135030259721961488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950549) (lf 1080966172667117626) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 107764756766780) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 16644333688) (lf 8560280133385698639910) (lf 85837127663781805736280084)) (node (lf 4362575905) (lf 6715398561528040243240) (lf 4362575905) (lf 4362575905)) (node (lf 778331) (lf 1080980466318344268) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 5460866824533992112136) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3375425) (lf 6272559594774731063308) (lf 1597587)) (node (lf 127005338443943) (lf 1135026965952036954) (lf 990907379896516690) (lf 127005338443943)) (node (lf 114912858267791) (lf 138550143057966) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925291) (lf 1004392886252634124) (lf 1925291) (lf 1925291))) (node (node (lf 42333143932939) (lf 3309929) (lf 7748371182666264117268) (lf 42333143932939)) (node (lf 1400973) (lf 102259413696528) (lf 1400973) (lf 1400973)) (node (lf 8929206032956583854226) (lf 14362001484) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 1004418176631062564) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1499287) (lf 1080971123422527516) (lf 7748461263454904713252) (lf 1499287)) (node (lf 9076653868811560468630) (lf 95667980976156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 136347495530560) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 115461875032146) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121508719730837) (lf 1008913531397734458) (lf 891820490304831538) (lf 121508719730837)) (node (lf 1630279) (lf 117659019165736) (lf 1630279) (lf 1630279)) (node (lf 17248821457) (lf 8855392031758801862734) (lf 17248821457) (lf 17248821457)) (node (lf 3350935) (lf 882786899952041992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 8560027917512914272268) (lf 11074183301)) (node (lf 2751782921) (lf 85767007469584) (lf 8117504252211544850506) (lf 2751782921)) (node (lf 53331750412361) (lf 1008901980485681198) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 1004417075508805644) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 3244411) (lf 7305739396888977145876) (lf 11745222795)) (node (lf 855780147877691534) (lf 116553870278672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 138552693194836) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 1004411579695415334) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515669) (lf 981891932425502760) (lf 8560181053094384680996) (lf 1515669)) (node (lf 94905178124558541550600218) (lf 138548935098396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1135039055815114816) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980353213) (lf 945864786217418822) (lf 16980353213) (lf 16980353213))) (node (node (lf 1319067) (lf 113262784528456) (lf 936856486981271608) (lf 1319067)) (node (lf 963883583311200390) (lf 92364077531176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925283) (lf 8265123247394833252438) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 8117306057544056471560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 882808890453360652) (lf 13355835527)) (node (lf 92919941079177) (lf 1116985074618007568) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487368) (lf 136351656640566) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13577380161132323209296) (lf 107762072412180) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570207763) (lf 107214061027344) (lf 945863683820109844) (lf 5570207763)) (node (lf 1369155863667130408) (lf 963883575726948368) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 47834326425623) (lf 100060658925622) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 107764085678130) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 9002812839971183280166) (lf 14698127515)) (node (lf 1423172670715281436) (lf 954848888547278876) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 123709890977949) (lf 1008923970718318664) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 1098992671106433104) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 123158389325900) (lf 945863686504464444) (lf 4362346525)) (node (lf 50032947060747) (lf 1116985074618269736) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040911047) (lf 127556167467103) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 7748461248061741924360) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 8560199052099731406856) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1135023667417153620) (lf 990900782826750022) (lf 10773348921001831055364)) (node (lf 1495245659191222284) (lf 9298239969427482083368) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136355549880550) (lf 1004418174752014344) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5033517067) (lf 3440993) (lf 9002947933666353479692) (lf 5033517067)) (node (lf 12550791339) (lf 14362001424) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 16912449600) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 860288694903832612) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 13087506460) (lf 6789149506826970382372) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 92369446043676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983060) (lf 9150539925943575281722) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599019) (lf 1098981670956818492) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 107214598144054) (lf 7305739408983605051434) (lf 103914386186389)) (node (lf 1597507) (lf 783718699239850024) (lf 1597507) (lf 1597507)) (node (lf 1827035) (lf 1080981565829988428) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 882782501905465352) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 7453151215494289850380) (lf 1409359877)) (node (lf 127005875364007) (lf 1135030262339436640) (lf 1098999268511744092) (lf 127005875364007)) (node (lf 131405532717199) (lf 95662343979054) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 860280996711710732) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 882796796362145812) (lf 9887797105876965343236)) (node (lf 1548429) (lf 4832362512) (lf 1548429) (lf 1548429)) (node (lf 51132995624981) (lf 16643981388) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105330) (lf 1098968476817285156) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159239) (lf 11274616867) (lf 7674692301558441803812) (lf 12282159239)) (node (lf 66524279136297) (lf 9297942725255005323292) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 1117009263874179136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 120959433171036) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615939732) (lf 13086818368) (lf 1044942877635706930) (lf 8117414157133615939732)) (node (lf 47833655336967) (lf 136350717116456) (lf 47833655336967) (lf 47833655336967)) (node (lf 876645) (lf 8265123242996786741326) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 8117233999950018412552) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3375437) (lf 9002758782482003574796) (lf 1105927)) (node (lf 57727112241161) (lf 783718697226534928) (lf 8117513262709334491216) (lf 57727112241161)) (node (lf 53331750412305) (lf 8855401021365870575662) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 1044912086343999500) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3441021) (lf 8560117993903508357140) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 131948912115728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482325) (lf 123159932829786) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515657) (lf 11678277678) (lf 8560199067492894195748) (lf 1515657)) (node (lf 102816351084699) (lf 85767007764508) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 119852807848008) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 1044943978019749958) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 123156241842248) (lf 1098986073566904376) (lf 1826977)) (node (lf 57729796874311) (lf 981877083783823400) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 9298167937122211463254) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 6936723444023752441864) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 9002857861673805905932) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 95661806960656) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353743) (lf 12482871354) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175145169) (lf 909832138022010900) (lf 16175145169) (lf 16175145169))) (node (node (lf 10403094675) (lf 107214866432016) (lf 7674737328758622568468) (lf 10403094675)) (node (lf 1466419) (lf 1008922871206674448) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 1080963973643763766) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 936853737799548978) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111115) (lf 13087719478) (lf 8560118003799113007142) (lf 14698111115)) (node (lf 139100906021021) (lf 1080949679992700956) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218709) (lf 1080987063388209224) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023647) (lf 1044950575089516626) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 138551552344140) (lf 7674737350748855124028) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 981877083783921704) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 860268901815189512) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 7674692286165279014920) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 8560226073697495678984) (lf 1138823)) (node (lf 1368103) (lf 1080981571400237142) (lf 945866985576218698) (lf 1368103)) (node (lf 61028197556295) (lf 11677532206) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549880488) (lf 1044940126038065160) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 13624254603) (lf 3539297) (lf 8560280119092047478796) (lf 13624254603)) (node (lf 15772115115) (lf 16643981328) (lf 15772115115) (lf 15772115115)) (node (lf 120410819158163) (lf 14362001480) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867123) (lf 107763146154020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295474325) (lf 89620667236380) (lf 7748380198661611896868) (lf 14295474325)) (node (lf 101717107859607) (lf 756690504405811228) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 136347495497792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 111063829307466) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 981891933365026870) (lf 1044942877098836010) (lf 121508719730843)) (node (lf 1614019) (lf 9297942731852075089960) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695248) (lf 1135026961187029068) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1157563659344281824) (lf 8559919828922833928200) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 8559955859918876213260) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1135039058432458864) (lf 8117504250012521594950) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 1008901980485582894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072811) (lf 107764958461964) (lf 2072811) (lf 2072811))) (node (node (lf 10537246859) (lf 3309941) (lf 6936741465019331723284) (lf 10537246859)) (node (lf 7449468971) (lf 117653516058640) (lf 7449468971) (lf 7449468971)) (node (lf 1531274456545771540) (lf 119860592590926) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2023543) (lf 1004400584578973734) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 878301994170105896) (lf 909834887874822180) (lf 1237141)) (node (lf 136901614297257) (lf 10469605404) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 1135024762163740736) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 127558315704424) (lf 16980598973) (lf 16980598973))) (node (node (lf 270359) (lf 117660831105088) (lf 9002947954557074407474) (lf 270359)) (node (lf 98530627489893313900199942) (lf 8264961092519480180776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942187) (lf 9298167932724164952142) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 6272631650169745866760) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 9002812825677532119052) (lf 2617434119)) (node (lf 31338833158153) (lf 92363272028176) (lf 9003002014245277368400) (lf 31338833158153)) (node (lf 44535388905489) (lf 9150666020136072118318) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 738671709124853780) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 3359103) (lf 7453331363877431509012) (lf 44531361882121)) (node (lf 4362461201) (lf 116553870311440) (lf 4362461201) (lf 4362461201)) (node (lf 16443416725) (lf 131956428636256) (lf 16443416725) (lf 16443416725)) (node (lf 66528440393833) (lf 1098969576328912934) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 107214061174830) (lf 8560226089090658467876) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1116978477548437532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 954876376337989704) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 1004417079669555274) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 136352529055816) (lf 8117504242315940200504) (lf 1826971)) (node (lf 1477237857751474246) (lf 1134999473396121640) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7449944167) (lf 9298167939321234718810) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 8560036922513145774088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 945863683283238924) (lf 40134926016521)) (node (lf 128105521160329) (lf 963865983540641808) (lf 128105521160329) (lf 128105521160329)) (node (lf 131956429430990) (lf 131953878499386) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679251) (lf 1004417076045676564) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 113260637044752) (lf 7748542319452104507412) (lf 14161207443)) (node (lf 102816619585683) (lf 1008923970718318608) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430036119) (lf 1116992771199696950) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 1098983324385181746) (lf 17249018089) (lf 17249018089))) (node (node (lf 33537051025421) (lf 1597512) (lf 909834888009039910) (lf 33537051025421)) (node (lf 532543) (lf 8043735265026314502172) (lf 532543) (lf 532543)) (node (lf 1135030266232520916) (lf 981897974504865868) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 1099000918718709842) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 1008919577168183374) (lf 9002920938456868274236) (lf 303139)) (node (lf 1053962173398212802) (lf 8855364989270316662824) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500755017) (lf 1004392885984198664) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 891820487486259208) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 1098986070345678856) (lf 155653)) (node (lf 1368227) (lf 1135020368882270286) (lf 9002956967253887303740) (lf 1368227)) (node (lf 51132727140427) (lf 9298113868637915480104) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205487820840) (lf 107764958429192) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152083120300038) (lf 3473755) (lf 8117459182130410602508) (lf 9740205152083120300038)) (node (lf 1044936279962468488) (lf 12214255632) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63227757764691) (lf 13825065024) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 1044940126843371540) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 123156241842192) (lf 8117504222524730900500) (lf 1220629)) (node (lf 1089973376620322978) (lf 1135026961187029008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711950551) (lf 1008908577555349562) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 936853738202202168) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 14631329882) (lf 1098986072358944806) (lf 51131384569877)) (node (lf 1564855) (lf 9298140883638609985564) (lf 1564855) (lf 1564855)) (node (lf 1135030266232471708) (lf 963886874261880908) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034801) (lf 1099000919389798492) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3277117) (lf 9003001974662858768392) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1080983768276009050) (lf 990906280384888912) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 123156980039726) (lf 131405666967755) (lf 131405666967755)) (node (lf 1958123) (lf 1004384090159480844) (lf 1958123) (lf 1958123))) (node (node (lf 13624500363) (lf 3178857) (lf 882795696850501652) (lf 13624500363)) (node (lf 1400997) (lf 1080963973643681808) (lf 1400997) (lf 1400997)) (node (lf 8929206034056162730178) (lf 16912449608) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 909817291058266148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 6936804524210208047140) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8855193845887406506012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 119852807848000) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 114362363404368) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 107214866481210) (lf 9002947950159027896362) (lf 121508719763613)) (node (lf 13222035588) (lf 11274911784) (lf 13222035588) (lf 13222035588)) (node (lf 15101305041) (lf 7896161339924160348238) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 6567707497755597504520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 7674584201973245181964) (lf 10000375941)) (node (lf 22542605918217) (lf 837755296490422288) (lf 9003002008747719229510) (lf 22542605918217)) (node (lf 53331750412365) (lf 1008901980485648430) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 1004411577950584844) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3449251) (lf 9002812830075578630164) (lf 3154255887)) (node (lf 131403384971431) (lf 138546787123216) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 123159530176596) (lf 14295916693) (lf 14295916693)) (node (lf 16712130803) (lf 107764958674982) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319061) (lf 927848736896958504) (lf 1098986072224727076) (lf 1319061)) (node (lf 33539064487979) (lf 123155772080156) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 1117015860944044096) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980549853) (lf 1004413780866187334) (lf 16980549853) (lf 16980549853))) (node (node (lf 188431) (lf 136352529055808) (lf 8117414170323392626744) (lf 188431)) (node (lf 118211393151111) (lf 7822257249148155150376) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 8855446078252865290324) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7453223270889304653832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 8117396131735627300876) (lf 11208302727)) (node (lf 7046766601) (lf 963862685005709328) (lf 9003056064037875679324) (lf 7046766601)) (node (lf 53331750363153) (lf 116560447045686) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211049) (lf 1004403881905946644) (lf 7584211049) (lf 7584211049))) (node (node (lf 82209907356971112272592904) (lf 119859854393379) (lf 891820488291565588) (lf 82209907356971112272592904)) (node (lf 7583637521) (lf 136347495530512) (lf 7583637521) (lf 7583637521)) (node (lf 9003002017000365523092) (lf 138555109113976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259417144) (lf 936853737262678058) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 8560280132286187012132) (lf 10537361555)) (node (lf 68723839311931) (lf 981870486714122268) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983196) (lf 963886874261880904) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105567) (lf 945870277333106768) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 117660831105100) (lf 891820490975920188) (lf 1826959)) (node (lf 50033081294923) (lf 981877083783888936) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 105015977697340) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 6936804508817045258248) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 8117459179931387346952) (lf 155659)) (node (lf 1315073083908046852) (lf 1008922877850550356) (lf 909835989533933638) (lf 1315073083908046852)) (node (lf 1495245659191222346) (lf 9150593959243499175976) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 132506789404841) (lf 909832137216704520) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368171745412) (lf 3318163) (lf 7748569336651822268428) (lf 92368171745412)) (node (lf 10994520702000933650442) (lf 622608) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222141603906) (lf 15033172032) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 860278799299035172) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039678052057092) (lf 136352529055760) (lf 8560280123490093989908) (lf 1243039678052057092)) (node (lf 1499191) (lf 1117024657037197328) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 1116994970222952506) (lf 1843413) (lf 1843413)) (node (lf 8255135803) (lf 122608701374524) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 16644595832) (lf 9003056034351061729318) (lf 85837127663781805736280076)) (node (lf 4362543137) (lf 6862972514117985091624) (lf 4362543137) (lf 4362543137)) (node (lf 778327) (lf 1135023662652096588) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 6051162634893771505672) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 6789068428839538032652) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1080987066810892384) (lf 1044950575425060946) (lf 100616656707719)) (node (lf 131405666967695) (lf 6863008546213539004462) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 860278797688422412) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626565) (lf 3342697) (lf 8117306064141126238228) (lf 42332338626565)) (node (lf 12684927117) (lf 102259682131984) (lf 12684927117) (lf 12684927117)) (node (lf 8929206034056095482002) (lf 14630469708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 990896932388569124) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1761431) (lf 1116999920441557020) (lf 8117396144929766834212) (lf 1761431)) (node (lf 1515577) (lf 6862972507520915324956) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 138546787221568) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 122609640964178) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 1080966176089964602) (lf 936856486578618418) (lf 121508719730829)) (node (lf 47834058006599) (lf 119858042454056) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101206689) (lf 8043744299713359953998) (lf 15101206689) (lf 15101206689)) (node (lf 3457287) (lf 7305577260705321746440) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 9002749775282748817420) (lf 13221666949)) (node (lf 7046766631) (lf 1008892084880637968) (lf 8117513259410799607882) (lf 7046766631)) (node (lf 62127843434569) (lf 1080959575597350958) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 945832893937762316) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3375485) (lf 7453313349478921994260) (lf 13892706443)) (node (lf 1071961176664260774) (lf 117653516124176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1004413778718703654) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416458889) (lf 1008913530189774888) (lf 7674755351953225105444) (lf 12416458889)) (node (lf 103916399648939) (lf 819740898383806492) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 113254932774984) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345000124) (lf 1004418178912763974) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319063) (lf 116561319460936) (lf 945863686236028984) (lf 1319063)) (node (lf 1035941177349128326) (lf 927833887450071080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990851) (lf 8855419057754612645974) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 8560027915313891016712) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 7674692288364302270476) (lf 11208417415)) (node (lf 128104447402149) (lf 1134999473395925008) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553310987325458780586000) (lf 138550679928886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194345) (lf 122608701046804) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570224147) (lf 1335312) (lf 990899680093896724) (lf 5570224147)) (node (lf 1369155862459121680) (lf 1008919572671741968) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12618104422856248672326) (lf 927841584031465526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775456441) (lf 891817741525762098) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 1080971124630487086) (lf 6936804525309719674918) (lf 12550627475)) (node (lf 1423205656265465884) (lf 963856087936237596) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053766869) (lf 1117010363385823304) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 1098992666073096272) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 131952334995532) (lf 990899682778251324) (lf 6509830173)) (node (lf 58829979639883) (lf 1134999473396187176) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 860264503768612872) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 8560117987306438590472) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 9002920909869565952008) (lf 1204357)) (node (lf 1315106069256880132) (lf 981902379597906006) (lf 1044943978355294278) (lf 1315106069256880132)) (node (lf 1695823) (lf 100067235512366) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465768) (lf 990896930509520904) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9597722763) (lf 3473761) (lf 8117513225325939146764) (lf 9597722763)) (node (lf 11745452171) (lf 14630469648) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 622664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 1004403882979688484) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 878301993364799516) (lf 6936723459416915230756) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 6715371533333206204444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 5100863552) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 108864806051910) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 927848737836482614) (lf 7674692304856976687146) (lf 121506572230805)) (node (lf 581699) (lf 7822203205952626606120) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1117010363385823308) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 7674476113383164837896) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 7674512144379207122956) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1135030264486920288) (lf 1099005865581510760) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 95662612414510) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 765688908842614796) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797112474236461066) (lf 3506545) (lf 7453232284685629177876) (lf 9887797112474236461066)) (node (lf 103365502861452) (lf 5100797968) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327135158293) (lf 16912449612) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498580) (lf 1099000915631702052) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14429642887) (lf 11275624488) (lf 8117414159328276348964) (lf 14429642887)) (node (lf 66524816023593) (lf 102265050841116) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 1135023662652096576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 122610312052828) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414157133615939724) (lf 13086851136) (lf 1098986073164251186) (lf 8117414157133615939724)) (node (lf 56630687948871) (lf 138549740404776) (lf 56630687948871) (lf 56630687948871)) (node (lf 942181) (lf 9150566958536455831630) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 8559955857719852957704) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 7748398199865981878284) (lf 2617319431)) (node (lf 3825541157) (lf 11274616848) (lf 8560235120479169036368) (lf 3825541157)) (node (lf 62127843434513) (lf 8265123225404600696878) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 1044957718492545036) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190347636870) (lf 3473789) (lf 9002839851673342902292) (lf 927837190347636870)) (node (lf 4362461225) (lf 136347495497744) (lf 4362461225) (lf 4362461225)) (node (lf 14832803989) (lf 131956025983066) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 1004423674323501094) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302433935496) (lf 13087653934) (lf 9002920925262728740900) (lf 828750302433935496)) (node (lf 138001260109995) (lf 981870486714056732) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 123151745384520) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 1098987168514957382) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 123158389325896) (lf 7674737348549831868472) (lf 1269911)) (node (lf 44535120453641) (lf 1008898681950699560) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 9150666042126304673878) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 882796795556839432) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3424597) (lf 891820487754694668) (lf 1122313)) (node (lf 101716168319113) (lf 95662343831568) (lf 101716168319113) (lf 101716168319113)) (node (lf 131956429430990) (lf 116560715481146) (lf 131956429430990) (lf 131956429430990)) (node (lf 17248952529) (lf 909808494965243924) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013707411) (lf 13086752784) (lf 8117459186528457113620) (lf 12013707411)) (node (lf 32439284424723) (lf 1080980466318344208) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 100060658991158) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 945860937054306354) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698373275) (lf 13087752250) (lf 7674692302657953431590) (lf 14698373275)) (node (lf 16980091037) (lf 1116978477548535836) (lf 16980091037) (lf 16980091037)) (node (lf 123709890928797) (lf 1135030259721961544) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 1044950569250971730) (lf 2023615) (lf 2023615))) (node (node (lf 1319069) (lf 954876383787122766) (lf 8560181066288524214332) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 1008898681950797864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 666607518017028104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 8117414143935113560072) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 9002947931467330224136) (lf 1204359)) (node (lf 30239724199943) (lf 1117010368419266646) (lf 990902981850005578) (lf 30239724199943)) (node (lf 100948774286038799349235726) (lf 11677564974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 1098953083654496264) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3162467) (lf 9003001976861882023948) (lf 11476787339)) (node (lf 102816082649227) (lf 16912449552) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 14630469704) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 122608701177892) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295408773) (lf 107212853280796) (lf 8117315080136474017828) (lf 14295408773)) (node (lf 135802102669479) (lf 7600815248872875294748) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 138546787188800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 111063828521034) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 1008913531129298998) (lf 1098986072627380266) (lf 88521223348365)) (node (lf 1630403) (lf 100066832859176) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 1080987063388209228) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 9002641686692668473352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9002677717688710758412) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1135043458626453624) (lf 8560226107782356140102) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 1080959575597252654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072817) (lf 107761535541260) (lf 2072817) (lf 2072817))) (node (node (lf 10537246853) (lf 3342709) (lf 7453250299084138692628) (lf 10537246853)) (node (lf 7449468967) (lf 119852807749648) (lf 7449468967) (lf 7449468967)) (node (lf 1531287651155091476) (lf 123159127523406) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 8121147495) (lf 860288695038050342) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376969) (lf 878304193193394216) (lf 936856485639094308) (lf 12416376969)) (node (lf 16711622839) (lf 113260167282716) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 1008926169741606976) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050869) (lf 134153573490804) (lf 17249050869) (lf 17249050869))) (node (node (lf 270351) (lf 119859854393408) (lf 9002956961756329164850) (lf 270351)) (node (lf 98531217785703672605851654) (lf 8855256902879259574312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 8265105231896812109908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 6789140484234552836104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 6936804511016068513804) (lf 4765048839)) (node (lf 57728185999397) (lf 92363808899088) (lf 9003056057440805912656) (lf 57728185999397)) (node (lf 62128917192781) (lf 9298239972726016966702) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 1004392886789505044) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 3383707) (lf 7674692292762348781588) (lf 2214731789)) (node (lf 7583834159) (lf 117653516156944) (lf 7583834159) (lf 7583834159)) (node (lf 134705007206597) (lf 136354475212896) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926621122665) (lf 1099000915765919782) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107144219) (lf 107214061240366) (lf 9002947946860493013028) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 1134992876326354972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 963883575726948424) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457138689183988937637950) (lf 945866978798223434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 138551552344136) (lf 9002947957855609290808) (lf 1237135)) (node (lf 1477224663142154248) (lf 92364077596712) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7047274567) (lf 122606687084582) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 882798994580127752) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061023700435124228) (lf 3473751) (lf 990899679557025804) (lf 9740061023700435124228)) (node (lf 828755251310133384) (lf 1008901980485435408) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429430990) (lf 136351925076026) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679219) (lf 1004418175557320724) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 113262784528400) (lf 8117477200926966628372) (lf 12013756563)) (node (lf 133603213631667) (lf 1080981565829988368) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1135007169977614390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 107764958822456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 1597516) (lf 936856485773312038) (lf 18143888187405)) (node (lf 516155) (lf 8265096193911231774748) (lf 516155) (lf 516155)) (node (lf 1008927827197329564) (lf 1008919572671742028) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 1044956072647655516) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 1008919579315667022) (lf 8117504244514963456060) (lf 319523)) (node (lf 981897982089117834) (lf 9298086847040151207976) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642341) (lf 860278797419986952) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 936856483760046088) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 7453376393276635529224) (lf 286725)) (node (lf 1400995) (lf 963886881576763476) (lf 8560280145480326545468) (lf 1400995)) (node (lf 44535388921869) (lf 8265123222106065813544) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 107761267105800) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9740205152083120300036) (lf 3490139) (lf 7674755338759085572108) (lf 9740205152083120300036)) (node (lf 1044936279962452104) (lf 12482723856) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 47834460741651) (lf 14227767360) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846332147) (lf 1044916484390510612) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243008891726479364) (lf 123158389325840) (lf 8560226080294565445652) (lf 1243008891726479364)) (node (lf 1089971177395601554) (lf 1080987063388209168) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843415) (lf 102259682246714) (lf 1843415) (lf 1843415)) (node (lf 8389615723) (lf 1098979471933562936) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 15033983072) (lf 8117504232420335550502) (lf 51131384569869)) (node (lf 1564847) (lf 9298167905236374257692) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 981901273039798348) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 1099005860212703327) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3326269) (lf 9003056017858387312648) (lf 1597579)) (node (lf 100617059377319) (lf 1080983770423492698) (lf 1044949475913433168) (lf 100617059377319)) (node (lf 114912858300559) (lf 131953073193006) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056427) (lf 860277698176778252) (lf 2056427) (lf 2056427))) (node (node (lf 1155085) (lf 3211625) (lf 7453223277486374420500) (lf 1155085)) (node (lf 12684976269) (lf 1116992771199516688) (lf 12684976269) (lf 12684976269)) (node (lf 8043744303020015894674) (lf 13825065036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 936853736860024868) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 882806693040685092) (lf 1237139)) (node (lf 9076653869361651925142) (lf 9150341751067296202780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 123151745384512) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084797) (lf 122609506746448) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914386137229) (lf 107214866546746) (lf 9003056036550084984874) (lf 103914386137229)) (node (lf 116561454579844) (lf 113260972589096) (lf 116561454579844) (lf 116561454579844)) (node (lf 17248821469) (lf 8043735292514105196622) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 6789068426640514777096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 7748371178268217606156) (lf 11074117765)) (node (lf 57727112241189) (lf 85766202163216) (lf 9003056051943247773766) (lf 57727112241189)) (node (lf 62127843434573) (lf 1135002771931070510) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 909832137485139980) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3187075) (lf 6936804515414115024916) (lf 5301739535)) (node (lf 131403384971407) (lf 5100863504) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 131955623329876) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 107763280371750) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 954870334661230632) (lf 7674737337554715590692) (lf 12416360585)) (node (lf 33539064487963) (lf 131951865233436) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605909) (lf 1135030259721961536) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549821) (lf 936857580520210502) (lf 16980549821) (lf 16980549821))) (node (node (lf 516119) (lf 138551552344128) (lf 891820490707484728) (lf 516119)) (node (lf 127007486173319) (lf 8264979106917989695528) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990891) (lf 9150593983432754987092) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 7674584199774221926408) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 8560117989505461846028) (lf 13355786375)) (node (lf 57728185999369) (lf 1008898681950502928) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843385361) (lf 123157516910646) (lf 62127843385361) (lf 62127843385361)) (node (lf 8657969257) (lf 1004406080929234964) (lf 8657969257) (lf 8657969257))) (node (node (lf 1204243) (lf 107212852920336) (lf 909834886801080340) (lf 1204243)) (node (lf 7583834129) (lf 138546787221520) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 837769591349788726) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098971775352168490) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 981891932828155950) (lf 9003001990056021557284) (lf 10537361547)) (node (lf 68723570860061) (lf 1008892084880998428) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 1008922871206674504) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105535) (lf 990906280049344592) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 119859854393420) (lf 909834889485434940) (lf 8191210140627507527822)) (node (lf 58829174317131) (lf 1008898681950765096) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257863) (lf 13154902111) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 882806691161636872) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 9002902895471056437256) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 1080980471888609364) (lf 936857587298205766) (lf 1315106069458231330)) (node (lf 12249052440094493458444) (lf 9298167911833444024360) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835915945) (lf 945860934235734024) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3375457) (lf 8117504218126684389388) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 13825064976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 16107044928) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 1004393987374891044) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 138551552344080) (lf 9003001981259928535060) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 1135039055815114768) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040021) (lf 7896134307331279798330) (lf 2040021) (lf 2040021)) (node (lf 114248065300118170422165562) (lf 1004411581171810364) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 9002812842170206535722) (lf 85837127663781805736230924)) (node (lf 8657575993) (lf 783718698434543656) (lf 8657575993) (lf 8657575993)) (node (lf 778319) (lf 981902372551442508) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 6789032397843495747592) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3440961) (lf 6936642381429482881036) (lf 1089541)) (node (lf 127005875314855) (lf 1080987068958376032) (lf 1098993770953605202) (lf 127005875314855)) (node (lf 131405532717255) (lf 819750793988456494) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 747674510333100044) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 3285391) (lf 8560027921910960783380) (lf 42333143965709)) (node (lf 1548453) (lf 1008908577555300368) (lf 1548453) (lf 1548453)) (node (lf 1744981) (lf 15033172044) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 990882084351082532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 8560118002699601379364) (lf 12282159251)) (node (lf 35737953558569) (lf 783712101364776988) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 1008922871206674496) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227422780) (lf 120959433146431) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6936696433977169445004) (lf 1116999922454822970) (lf 945863685833375794) (lf 6936696433977169445004)) (node (lf 56630151028807) (lf 123156577386536) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397716005126304) (lf 8265105228598277226574) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211529) (lf 7453151213295266594824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 882796795825274892) (lf 13221798021)) (node (lf 31338833174537) (lf 1080949679992307728) (lf 8560235117180634153034) (lf 31338833174537)) (node (lf 44535523123217) (lf 8855392014166615818286) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194347) (lf 1004423672578670604) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3391869) (lf 7674674278363839266836) (lf 11745222791)) (node (lf 1071961176664260750) (lf 119852807815184) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 131955757547606) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 1004417077253636134) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319049) (lf 1080971124227833896) (lf 7748542328248197529636) (lf 1319049)) (node (lf 138001394393267) (lf 819740899189112860) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 116553870311496) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 990900782491205702) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 117660831105096) (lf 990899682509815864) (lf 1319055)) (node (lf 1035945575395639430) (lf 954855485616947240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 9150566962934502342742) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 9002749773083725561864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 7748479264659274694668) (lf 13355901063)) (node (lf 101716168335497) (lf 11677319184) (lf 101716168335497) (lf 101716168335497)) (node (lf 101553901350691461298487312) (lf 12482773050) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194321) (lf 891817739512496148) (lf 16175194321) (lf 16175194321))) (node (node (lf 5570453523) (lf 1597456) (lf 1044942875622440980) (lf 5570453523)) (node (lf 1369155863667130384) (lf 963886874261880848) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 12618104422856248672278) (lf 981884780365217846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 1004411580500721714) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 882806693174902822) (lf 14698111123)) (node (lf 12685107357) (lf 981870486714155036) (lf 12685107357) (lf 12685107357)) (node (lf 121510733455517) (lf 1135024762163740744) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 990907373118521426) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 131954482479180) (lf 1044942878306795580) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 927833887450169384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 630578720997998600) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 882808890184925192) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 7748569334452799012872) (lf 1335429)) (node (lf 11342749829) (lf 1008923977362178134) (lf 1098987173883838534) (lf 11342749829)) (node (lf 44535523139655) (lf 102266258800686) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957033582760) (lf 990866691188293640) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10403029131) (lf 3490145) (lf 8560235083095773691916) (lf 10403029131)) (node (lf 15772016811) (lf 15033171984) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 13825065032) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 846766896274964516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 878304192388087836) (lf 882796797435887652) (lf 117108525670547)) (node (lf 101717107957927) (lf 756690503600504860) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 123151745351744) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 108864805265478) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 954870335600754742) (lf 891820489767960618) (lf 103914386186381)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1135024762163740748) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 7748263089678137262088) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 7748299120674179547148) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 1117024659922944112) (lf 7748542346939895201862) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 954858784151830574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517099) (lf 860285394758287372) (lf 16980517099) (lf 16980517099))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 8117315071340380995604) (lf 9887797112474035109892)) (node (lf 1433647) (lf 113254932676624) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 116562057658446) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754132) (lf 860280998456541222) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14429905047) (lf 11274838056) (lf 8560136017098110894116) (lf 14429905047)) (node (lf 1405189058262908968) (lf 10469507100) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9224371956933029609626) (lf 1008923970718318656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 127556503724136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414155484147122316) (lf 113262784528448) (lf 9002902918560800620594) (lf 8117414155484147122316)) (node (lf 56630687883271) (lf 819747495990444072) (lf 56630687883271) (lf 56630687883271)) (node (lf 876647) (lf 9298140911126400680014) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 9002677715489687502856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 9002776796880513089548) (lf 4764803079)) (node (lf 2751766537) (lf 819747494782369808) (lf 9002956978249003581520) (lf 2751766537)) (node (lf 53331750395977) (lf 8855446057362144362542) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 1098955282677751820) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973577) (lf 3506557) (lf 882808890990231572) (lf 1140973577)) (node (lf 3154452497) (lf 138546787188752) (lf 3154452497) (lf 3154452497)) (node (lf 16443416773) (lf 136354072559706) (lf 16443416773) (lf 16443416773)) (node (lf 9150697582724241866934) (lf 1044940128051331110) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 878301994572759086) (lf 7748569349845961801764) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1008892084880932892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057741) (lf 131948912148552) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007727) (lf 1099000917913403462) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 131952334995528) (lf 8117459206319666413624) (lf 1269903)) (node (lf 57729259986953) (lf 1080956277062369320) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 9298239994716249522262) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 7674593206973476683784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 909834886264209420) (lf 40133315338247)) (node (lf 128105521160357) (lf 95662612267024) (lf 128105521160357) (lf 128105521160357)) (node (lf 15034097870) (lf 117660227125306) (lf 15034097870) (lf 15034097870)) (node (lf 1153054011731804368) (lf 1004413777510744084) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161191059) (lf 13086818320) (lf 9002902902068126203924) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 1135023662652096528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430134423) (lf 1116992771199664182) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238713) (lf 1004418177570586674) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 1335360) (lf 8117414160427787976742) (lf 8043618171440365453450)) (node (lf 138551150198940) (lf 1134992876326453276) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218653) (lf 954876376337989708) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 1044957723190165586) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 963883583041880142) (lf 7674755365147364638780) (lf 15100813469)) (node (lf 129207314800843) (lf 1080956277062467624) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 1004384089891045384) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 8560136001704948105224) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 8117513223126915891208) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1135024766928781398) (lf 1044946177378549834) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 113261375242286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 1099000913752653832) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 3228003) (lf 9003056020057410568204) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 100059853537296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 15033172040) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 891817740586237988) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670533) (lf 107212853313564) (lf 8560036937906308562980) (lf 117108525670533)) (node (lf 100617327796375) (lf 7822176177757792567324) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 113254932774976) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 122609104093258) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 1080963977066709046) (lf 9002920928561263624234) (lf 121506840682645)) (node (lf 1663171) (lf 102265856147496) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 1117015860944044108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 6051198663690790535176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 6789140486433576091660) (lf 10000343173)) (node (lf 1384489) (lf 756690501989793808) (lf 9002947965552190685254) (lf 1384489)) (node (lf 8781650092016033906830) (lf 1116988373153087534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913400042) (lf 122608700981260) (lf 16913400042) (lf 16913400042))) (node (node (lf 85771370446980) (lf 3252619) (lf 8117333085738890510356) (lf 85771370446980)) (node (lf 25841409253391) (lf 123151745286160) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832804051) (lf 131955220676686) (lf 14832804051) (lf 14832804051)) (node (lf 8121147479) (lf 1004403883113906214) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237129) (lf 107213658521640) (lf 945863684893851684) (lf 1237129)) (node (lf 16711622825) (lf 116558702215196) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817037) (lf 1080983764853276736) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 134153572876383) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 123156241842240) (lf 9003001997752602951730) (lf 778273)) (node (lf 98531217821732469624815622) (lf 837761893963087912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 8855401042256591503444) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 6936714436824497684488) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79187223900077411688054791) (lf 3457359) (lf 882806691430072332) (lf 79187223900077411688054791)) (node (lf 57727112224777) (lf 92364077334544) (lf 8560280157574954451026) (lf 57727112224777)) (node (lf 53331750395921) (lf 12214337590) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 860278798225293332) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957261) (lf 3408255) (lf 7748479269057321205780) (lf 5435957261)) (node (lf 7583686673) (lf 119852807847952) (lf 7583686673) (lf 7583686673)) (node (lf 121510330671253) (lf 138553498501216) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 107764958707754) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644171) (lf 107214061273134) (lf 8117513238520078680100) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 85767007830044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 981897974504865864) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 1004423676739420234) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 113262784528460) (lf 8117513249515194957880) (lf 1564823)) (node (lf 12101532530700077023240) (lf 927833887450136616) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274535) (lf 105014769737770) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9002776794681489833992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 1044942875085570060) (lf 9740205138888510980100)) (node (lf 1044936279962468516) (lf 1080959575597105168) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16107962577) (lf 138550948364346) (lf 16107962577) (lf 16107962577)) (node (lf 7986896979) (lf 990873288056496148) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161240211) (lf 116561319460880) (lf 8560199058696801173524) (lf 14161240211)) (node (lf 133602945163411) (lf 1117010363385823248) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101255893) (lf 8265096208204882935862) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 107764488331320) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537319477261) (lf 13826023502) (lf 945863685028069414) (lf 33537319477261)) (node (lf 516151) (lf 9150539909450900865052) (lf 516151) (lf 516151)) (node (lf 9298167940976811344028) (lf 1080977167783411788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067577) (lf 1044956066809110620) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 1080977171206242382) (lf 8560226102284798001212) (lf 352291)) (node (lf 1053955576127045770) (lf 8265096200508301541416) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500738633) (lf 1004393985495842824) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244331) (lf 945863683014803464) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p34404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a2221cc597087110de2cb8436887b165c21e4325870a0c92194c38506510cae1c2832a894b0e84252435f87060d7a1acc38306b10d5e1c183568477081411d4237840a08da11ec20504790c0e1048302860f082418344ad874212b2253c3a1094d08d61028234879f0e741e744fd8b2a13f2191c38506450c9e1c2832686170824185430584120c12184c20906110a7e103829e87a30e741e843cd873a0f321e4c39d07910f2e1ce83ca87ff0e7c1ff4401873e1002255c3a1095514e62c985388a6b164c29a45338b2614ca29bc5930a6d4a061cf92808b5f16442d7536b873a4daa9b2c33d26c94cee1d0933aa627080c98952d184124b4295fc385257d4e1602492968637081418d44e3809a138a9c1c6550ced4bf607482f725fa043a9c0c19303cd4dfe26d86b8a6fb1704359487f9036226443f4819918a20629bdc06903cd4de61498356a6ef05a40d75185846a004410c50b3a16646129bac7cd11754dce034936904714dc631b85d0a6df05cc954536d8ef60b240f3536b80e217cc1e85369819e032c01653678b86008411c5365870a1b2c0958326a6c716243c6859ea4f705c493d517f8e2a15c43a644a9874212a2859d17f096a42ca0c5c1eb06c6056c0c55361896a48aa9afc4b524594d763c3858d26b6120c440888311ba234444788790b3e06ec27747d9906a1f629adc1630e1a120c28d5359a27e429425991408b4716242d143a780860e9a9abc5950b22144a9aac5e90c31193e328864f0ba14d4e1c2812b06454d460b2802ca69f16243c3859f0dc24d3644988c3918a230a9a5cff71f3606047da44a98d2a12a28bbc167017606ba254c1010951414685b9051030245da1adc38306b54d260e581d502a920064148800a68f074c0f081548753013c1d453459a264d0e0fa81d503654d0607b84aaa67f4ce499ec06504754cee2c9859509494ce62f885ed0ef534ce149835885ef080417b4d1383ea055261fc2df187d2dfe5bf8d1306c634ca99bc3a101ee12a299ac71706b534ae6958b7506c63432999c3a109514cc62ee80570c12020c997c8ab0f6b22343da532d82560ca2995c39d0bce0f32994d2172442105c9145327840a17a411b435d87060d72992c3830e2e0d72991c16903690b461c382d0a64307fc047828ca63f0b3432cc65d0cb2174298ec1ff011e0a4298dc40b080e487298cc0df01c63e3a98bc3830d0e1a2c1ac531583fe024c1485313809e0862988c0eb007612d495b930fa55e04323e6c88d0f994c363a4930b89a61ae23e7c8290f9d4c262df85c10e454a2e2f9928aa60f17a438853058f060e42981c5890f1611a42d0530181760674034802ca5ff1fec3f152fd901a1f1a97dc7110f1e1dea97cc39d0b2e16541e846ed8dda1bf43bd52f781260a3a97ac295052e1002406c8c710194bce101804b04314bc616c82e314e5445e12b824b222d4bbe2e886ab0c7d4bb608084ac86270dfc18952eb806241e2974c31725154b9e016929105fe0c9a972c16b02ce0ff2971c595252600b40b281e69007237440147d391221c4e46887d28e231c4c38885d0a5c318b43304239840a08e296fc09b07fd4a2e102928aa5bb057428e443b8b2e034c21d52db8136100296cc719093214d296bc831112f226444b52d587061c7c327877aa5a7164c1c187210ef54b4634a8101060d06e634285d10d8e1ad20dbc1b7039606e2109c5d504254b3e2f0805d077d4b3610892cb81024b263f287af91921eba963c05701054b1638b877aa587097c10852c184b2084295fc6d5026e0c9a95ec66308f10e96013801307494aee338866d0ef54ae625a80eb021d4ade2eb8214a56b07b40e4859f0fb6237444752b3873219ec0758492a563043c957c7e90f9722bc3e5484b9096231c3dc46e78dce1bc43bd52ad8e4a18ec35186790ba14aae32a82d0a5531c5429a52a78dd64a8e37d877a81e70e7c079431b8bd209c418d806d047503ce31a80a507fd03c607980f103cd1fbe95187ee8877197c21d42cf870e0b3a938c5970cbe10fa0cec191033a02ec0f380f1040a02fc0168191033a49c2943c209250d4a962cb843a8ff34a3c0f347ab8f561fe241fc7f7111a20fa41bc8c710951e7e3cf8836800f001c00085df04454a8e46388a490af22cc42b44e38736138a3fdc8c70ff521b609681e68f4b1e9443648a78bba0ef23d0c7a1114d204e3d2881290731e8441c480f909a22fc43547f18fe2232440752a191921fc2271c4e3074d0b2e1c382caa53f1fc446487fca53b136494dc39b074d4a6646387eea52f0e6c1d2481190221ffe45f87fea52b22543e2c8b30f894a4e098813500594a46099812f00594a3e094812700594a3638a816b0a694a2e038823aa51303d4183528781ea1a2c1835285839a07540da5283a39e10248e4528182ce05ac200527f839e075c0da421183f6084293ec2050b820bf411e527b8ece1d7c14c835c92b749d44e188f505be256a93ad27512da0b6c4854d739ae649dc93d8d5508d22b1a93dc463089a35f26b9cd731b3a2b8c2328d569ae749e46b9845f15a549e622b845b08862bb293bc45908ba111c6b0527585ba0b9c475527380d249c603681e6a4df0b741738a80a4db01241d4526b808a0482934d26924d600c401a9028a4d749a47cf80391f1549a6019803700763e32933c1f30721) (ReplayFast.packedGroup 6 0xd8c0c653cf83d24fbc1b393cea7eb1f1444a859ca7e332cc5a48cdd0ab22a6c05781e908fe32443c685a105b630a49f893f38c7a33929f8c8910e2607a40c78369279e063463e815702ba0a4c66b872106b94fbe2ad87810b414fb6149875f0ec60d740eb93c2a5534aa49689334a7bb0a4c9dcd3c30ed60d729c5c70b06954db63cc85ae99933304659856b0aea335c1fe929b27b9328e0f9878d0b4521b62ca886c831f2a6c9dd8a9b2782063c9dc879903ee324465185af276214ec2b58ce51966332466b4cd1914620b2664c7090f064f040c7836106de31f40b182db18521954154872f059e235c069884927b23302651cc91031e328c3c18cc89947063c6518cc986ea3392651d3c108e64fb49b6832d27824e2c6608ca3196614342838cc919a215741d693ef055e09fc1d1936b24254fbe30683a30792484a9b6c361192207bc45f818f19660dbc63e870b105a228c9b653eda78211cc6608cb3031e14ec2b58cd707ca0dbc63e93eb82c64f64442885708194ee654d93b919b94fa64238894a773063c648837519ca0dbc63e870b0f1a07c41b093b919654f9e08c811300594f96113832903ba4aaa9f1c56f0a254f8643d84f0a6db4db439753df85ce32429ddd3bb1965063e0c7863d27814f761f29218a7b707740aa53d98e1a0f9428e53d7a5220ca29eac0c908414f2e0fc85aea77f1c8429c418fa77e33845a48ce5279633742ad878103da0d8454d8c9106ee32cc22f80af0b420b6c4488895113630a438987c5106619540c6818f117e4f0c0e18105065a073c0ee80e500ea05529e9c3ad27a31b0c09284f0a79f1c2c2ad8781267d4f360958326a7974f043cc8591271626344c58c9106ee2a6c16d8c290caa4f269e181cf0caa4f0c0ee81d705260b3411586390ba21c6c95b868f06bd4f1e02280bea78b1c6c0b6830106bd4f0e14982cea78333849dfcc9105ce2a6a9dec8810fa1236639787d98fb223629ddc45b19454ee62ab93b7a67e16829dad32d10594ece2f48238a76307dc2bb85aea75f05ac29b53ad8c8a107a9d5c4b524454ea62f983cea74f1c2428e53a59092235a9d1c1f5023606c29d0c1750e4214da9cfc34b05120b3a9b6c55d26d94e7641888970b451f4e3e9818ca7374b5c2d05399831a1f4c2d053978e2a14da9cac04104314e4e385872ea7230eb41ef538f80c602329c5d38b19214e360ae87090906146a9c5d37317654e2632a82cea6f3197c167537385c22a6a9b6c50d19914d76384851aa6b74e1c99fc72f2663228c448532d91461cba98fc8010fbd4c4644e888e80c7018403181e68fbb1e9c3ee53078392227a982c6530879229e38488a6a603194c33b52f78caa0b3297ac82311354bc6080869506114b9e008801d02414b760229300a56f0e1c9b652b5870a4b9a933c589256934ce35f935c91c30e1499648df870e4c7a46ec3d72661236e102933e91a308149b9459f8f0e167a467c38326f1232e2c5935a91930e1c69948c785ca4bc2462c205260d22fe1bd9304917307ec98848b38c464bda458c39f25e9229e2c592dc91330e54453488d80764ada109c1fb0425221e2ea92c0841b07ec106429183fe0a42147c1ff051d0fd61cb83f48b4316242d043b9872a0ee21dfc395077d0c561bf8314844b07f4112422183fa0882111c1fd0445087e0fe821e87e30e5c1f842c187020b02107c1fb041d0a360ff828c842b07ec10a42f984020be241ac37b24cd0e461bd839089230e6424843bb872a0eea1dec39507790f061ca83c0891b0e64246449587321252247c399091d14762c5851c883f163c20f47ad906a1eb2419c8351065208e41a8822839322640e447d791321f5a424c899110d20a644c8848801f20a400748279052209a405c82910151fb641487ec8f8720a43e147b790521eda40bc829102d1e9e44687a68f8322343e0486f911a21ba02fc8b300bd22be45988b090bf22cc42f48479166211a43ac8c510e921ee462887a908b231442248a391a2233a441c8d1110521ce468887290ab234442a489d91ba22723d4c8dd0f51220646e888090ef237443b485991ba216240fc8dd103d228645788b8904b22bc412481d915e2072387c8bf0e1d218e45f8862909b22fc4264809917e20223dec8bf0f7921864648860900f232440347e1918e1f823cec8c70f39219e46388668ebb237c3ae489f91c21d7244ec8db0eb91c3e465870e8b7b227c2de47e1913a16f23efc8a30b791f7645085bc83931f7c0e447db8fba07223d6c7e103911ea63ed81c880bf1eb402f400f8f52003a3d3c7a7001d1e8e3d1800e8f3b1e7400744df809a137c94d434986fa0d221a5c37d0695146e2c5851a89db163427644ef8b1a13ba278c58d09e110762c7841c8843163c21043ef872e0fba1f9c39707e5124e1cc8492a70f16242cf459b8b12166a2cec5890b394dbe2c9936ea6c707cc9b143a787360e9a954c59325514cf6102933ca4db0e6c93643a987360ea299ac38326694d061d09340a5d317cc974530383e24c0a98ac62326294b961cf92e4a5db1a5497652db873e4b6a96fc39f25bd4b3e1ca92cea5b3164c96c52ab870e4aaa946c57125194a76026929c859b0e1c16642d3870e0b4a10cc203043110fe2cb843e8a63164c29843a387360e8a201c39f08050ff61cf83fc87f70e7c1fd52898412)) (q (ReplayFast.packedGroup 6 0x6bc59b887f1d1a0ac472f81d103b20e1c7608eb9035e2cac31e82dd168d3ae643f8e8d03020ac47164c7f86c631fa75bc3850706506c75c887f1d1a0e1c7688eb7055e3b041a28c6f291f305c16d8a869da321fc1528e8c9d8b0e246374dfd8b4a161246ec7bd0fcd21fe43f8ed1291e09ec6fe80351d8a052c72f88dd292e1fac3e6810d293312bc1d15497a91e3b4443f827b1bfa00d411f820ca91f523c762526b835249aaa4ac7450d71524e34494918e8a1ada59acb37166a0d945a5548f90fe082c75e8280a8f3043495782129db30f5c2ee8057077d3b4643f823f1d8a51e425784c109ae13647688ed91cbe51fe075947ea91b00eca3e547983be0744a3c548b829209f2a44c4f3290f179c1e754858d0603bc248548398360b74650548189ae0e9aa3fc03b0bae51f69878210a8f708543528ed791421fa243fc87f070a0e1c76b5475802a086276bcc5f173a0b5460a4ebd80864a5a46ec383070a039c07483031d7121fea3d832d28ea3a3475e86d902961c040a985091cbe3b5c6fe803b0baa097c46e8bab0d86049418a887f09e151ee75e81df03a2143c7629479a5360e9c0268154a6831a249a0547797120b6c52a5475a6263b1275ec385031e0d0475e833106662e82a39c14b0e0551c61c2838700ca08d2a37c37d0e162272a36cc8106ca31c2a35c5c1079a1282a34c207040a0b32250c4a109f9500e3499402a8cf169423b5379805a4da49bc546580760832a31c0af03d20632a30c2cf05a20a5c11585d0a8bf1afc370545d8c5618faa0fc1f1018e507c2d1487d818e21f443b885f111e10843a89452a8b7020ca2cd2c90421515e0ba87210a6950663c09418a8ab14fc1f284452495514e0f884650b450c563618125062951462b188d8a89f1fb43ef48d986ce2362a26d44d04ca095c897544d9fda09647de544b9126225446188af0dca1d6c33547d383da05742a187d3270d512609b84fca88f1c249db54458d7e1b8aa21c0ff01f6079aa20c49b0b0150fe2ab85590a7e2e12a1ec5570ab215445c0543b870605a40f354398ad616baa1bc16906b950d638d871f0ba150ce32f80d30879503e092940e8ff30dcc3fc5431888a117c22b8ac8a66b05a499a542f8d161ad2788c1691e2122c632f8cdd01a60b44458822904560f3c21f542d819e08c41684115822a0474016542b823606caa14c4792827197ca09542799ba11e2a12c2cb03ba0caaa11c4790b5d50860978322a83f107ca0ec85f1129506e07a8302a8334e1c998872ca76f1e049db5417a6d20b42a0ac3a1073e14caa09c0d305a1503e3618312a7c34f8442e540d82de079aa05c75f0ec614dca02c1d725491f663ec818ca7f71f5c41048d982b61c2c46c818c8fbb01542ef87dca7771f643965379852a0b3a1a4c37d103e1ea41a4812305e60c9a9b9c15d0a354b960eb853699cb089c16682cb0ee207741944ce18526337606993789537195415582ce831f063c54d4cc983ee4db2659c71f05360d72648c383280931f69989386831f4eec0c74c2982d615ac0da4bb38b8e1ad25a4c29925c9263643d8892931707d40da419d910622420c7cc9115364fec0ce818f131a262c5a4937305ce0b6c5d98ce1185218f4672940d017a02eca058c7d06ca32cc66e81f70f3216bc2b5863925b610ec664540b8caa05a49f6829306ba19dc38d871f0c1a1742659cc91033a18f467287831966502c0c791fd03320aaca0787050e160d7463e540d833a0b9c67082db185218f4672878327f6063c4c6898b281a31f41b2870b1966503c66e81f70f3216bc2ba83a323d1503ea0593b6a7631e4c9d853f383ea06ba5a4cc91153606740c78b4905ce338431e8ce506d24fcc9c291e8a7e7067431e8ce5031e0da465980af20d94f063b593c2a7174f4c43b9351911e168a992c12d09f94b9617d802c9e230a4c9924c6b82b631aa660c16502ce00b2635c3672715216e441885a8ff305a4992419d98d62a6c0c7898d13161fe42c881f719220b8417382db17663384614863d08e633942d28cc1017a06740eb936919af044c0d9419d817602f41c392ab033a08a49a881b299833304659818f131a262ca0681b518fa05ac972836519ae152c1f291f88ff34f049f98cdd031e31ac9e08c910f1a2a6c9fd82db185232cca0585a11122228c4c6898b282602f43fc8f1118fa4f740e7940e9e2331ac9e08a9b031e324416d8c2919ba1e349fd8cb32816168444888a3111e207ca0987f9017a19541c3898d0e160d94788847701a64aac167819d051207d40d9815706951fe605d80bd131a262c0cc81a3070e11dc2cb80d30ff1504e66e8cb32816063c648898d13165034a098c7ca81b4f740e7940ca8271e34a08c70b06ca1cbaa07c169119e4f740d980f526d150360b488cf05264f740d780f5056a012c9b4540b8aae4fcaa04c6cd0ef5501e1f2864d083d501638d835b28071a3c3bd54018c124ffe3d087e4a7fb4a0421f53dd82d24f729fdc1ef19214fc638f835ca7bf1e749e4c7e3042931ae6598b4915364f7c670863d19ca158c54d8b4919664fc49ef8ce1192211cc66082db185219541708bb3018e163c3cc8591015e07a44c6898b18d64f2463e4c6b86d20dec0ad870b27ee1f44389881f0f5220b41a4834b117e0c441448c6b044e0b329fcc2932786075c99253f782b6) (ReplayFast.packedGroup 6 0x1fc41104f53a53220347a954d3856638eaa68cedf0572069aa67c7a910554c3637c930ca99b13cc21e530f81d24c3aa63c0ef0d06124a707cf091c763b0477481a707060e1c70794c71dbd532e00682f8a9931fac3e68106a98f0d1415c8c16a98b1f3c08654c38b8e1ac2a60c51709253d4e11085b905ed3b067608f531d3152fe21194669e534a641114ec1a97a39a47608f2911720bcc70a54bd87060e14a0d54bb8dbe1a92a5cc015004602faa5bc42308f1383e1c183870c56383aa58c51707e550063348606a58f38140188e3a9efb17743034f738f7220dc1f848ab8d124cca43fc0eb021907261c183872579069e43f81c91156069c1c283870bd24c9c11f827304da52c478a8e991c0a3cf401a820d0fd61ed496383d51ee63c8a0d3c385070e4c9c13882731c5a3df41c283870bd208f400d805300224c9c11f827304da3a6470285d7006a08443f587b5034e01f406c8e3b035202fa0d3c5d71c0a00d410887e9104a006c0088f31296e02fc0bc81a728023c22a5bc5d71c0a00d410887eb0f6a014c71d94b581b201f2a41c08f01223b7c6f98f1aa8030e24394836ca63f19cc23f52bd856a18ac14f518581b20e245444f7d870a0e1c99382711df93dce37a8e338ce6184a455c1c910fe38cc455918504d23bf272cc623263e4c52455cf371ee652c478a8e0500ae0f5c13391851efa38844558ee90f6a396471d8e73806239ca72cc2ad05463c2472c8edea30b08141c2838723093df6a588f151ee638141eb85dd04d23bf411f92bd0c121b7c7be52bd9e6e3dcca5885d31e2a38141eb8f7d855e0a947848edf1cb238527b9c26b28e13d4e1588e3a9c6707247198f4f9e6e175474c4e33839238cc43f4f4b8b7e18fa7a1c6b11deb171c31f4ef185ce0b7c61b4eed8c524b7a720c7450d6138ce74c94b11c8238cc78a4e6f80ae39ba771d483190138ce3b387751e6e3cf47288e051c663bf4768c7031d5b1b7c0c74e41a9620e141c38e4100763c5479b8e510bba3814a3880651c6608fc11e8efd042216fc2e087e90fca20943d08ed10e4a1d1c3a28f091d5a3cc2768c63f0d66198c36c86049d5b0614751c38906d93a7e3a2930a9d0b00ec12d945a9ce703640404e6f84be516a72cc383068a31c2720ce2129620e0c78a8f371dd239a472087250e8e1d147848f311ca23814a388e33047e3bf41c4820f18de1fa41a288251dbe0db415581871c75394612f803507ae015ca2d4e419e6e52c478a8e511c0a00d47204e51870a0e1c032823d0b82136c35b4e418bba097c1eb82110fca1e8430386090cc61b6471bc63f0b8e1aca719c26f28e138861c18385070e386e18283030b82007411e4e1587060e1479e8ed11dd1383e04c829e9c1b023c0594df98b4a11fa6f9c383070e37b631a80a5053d341e9ff8606839321fc1c28387039217a411e8cf580224a5a0e4c87f03920e141c3929d270a4a5c1d18011005e010c02784af0982134411a8e1b1be637b46fc8e0f1c2a08fc10980eb03064ac25b6c62307e1206e13492f2877f005494d43158b7e0ffa0e4cb6d0b1a01d41df887f29620e0c3bc81e306f207440ec8385070e4a749c29297074600440098015005e013c26084d1296608d411e81b1047e16fc2e085e9053e10041858e21087e383471b8e331a2a341c6218cf51aa62d7c6a686c3024a058c38681eb0c9a072440d889f071e0c5271bc1d103b206c47a78f4b1c6e38e628b8b6e9c670eb41eb8d7b1ee6145c7be4b6d80ea0efc43f94b103be07440ec929d270a0e8c0aa84d12966140c286832d0362363c6a88d911c662db471b854307ae3df271bce411cde060c7a74e33870a0e1c993938504e238e406c8adc877f21fc71983a3077e4a5a700c5d52802084a0e4c58f0192072244cc0e928f10efe25794b107060e141c3801100260054017804d0086013c0248235047a08fc2df85c10bb217a41858899077e3d4c7378e9f1dda175407482110fd61f34087818309a23d3a1dfc3bf1d0a39e46f98e590baa0f5c02b82110fc61f943cf87a1077a181c20a92bc877f0e0c1c2830b095e0efc6fc8e0101d208343f587cd021e060c2688e14877f0e0c1c2830b070e0a7ca5984011c1a10240488e51077e0f5c2688f7c877f07ec02b839507060e141858e370f3e1e741df80eb01d2139c2568ef49ca313447564e278fc61fac3ce87cd0156043a44cc383070e0a7c7288e411bda389c71083d700ae0ffc10984150fc61e7c44c4e4790de1faa71bc7e328c938cea5a83a29c1b39cc7a18ee31c1a3a8c778839503fe023c02b80e90f4e5192710ce511c42390471b8e471bda389c7198395040203a402b809304261e9e3d387eaa96b11040f18779296210f43b381d1286213442d75431a86249e46b0844915a152ce3b781d90982134429a54b1870a0e1ca57c5f300e208f2a56c03b28f152ae31492daa953006c05f54a7884603ca1dcc5dd0771529627994a380ce0f3aa50c4d12535527e3f488a10d4552762d2857ca9371a24358549789ba49b2760c383070a3ae6080869506153ade314863e9d1b1c9431f4e5f821a4dd4352487f9d6e21fa613cc8f05b6309a716c1df03a2055243fc87f1d1a0abc75c887f1d1a0ac47168e5f070607440ec8ec1035e060459a4ed18d160c1275cc87f1d1a0ac47168e5f055e3b040c081d103b2))) (q (q (ReplayFast.packedGroup 6 0x39b2265c4cb1d0639dc73e8e6c9cc316542cb85df0bba39849b58e709cfb10242ca85930b2e3e0473e851728e639c46c78d7b075a354aa39c5950b2e404a7abc4c12a09132e2658f5709b2361a7abc4cb099a3d047ab86df02963c029abc5950b2e177c2ee8f619d924dac78c4f578eca1dcca39818e9ccf16542cb8edd26d63d5a731c04d2535361e3b2877326ad1db676a936b1ea1132e2658e6309c63cd478f84091fbe029c3b6859103a6076c2c98f2d0a2e361c6cc85530aaa366c5b787470369398e73686bd874e3d82265c4cd09b639dc35e84cb1cd91af674180a703a6076c0d884090b2639f428b95171cba175435e8e67030e2dba35ec03905521af473155178b260abc7338187168554562ea951380720852a88c68b2a1f03d4184549784ea4e527e7d4970b22074c0ed859309c63f3aa86c7490af53b161a28ec4a99f533c1c852c58cf64b1495c550b80925282a84c5910b2e11da3d1c7a50f45541e9a686e4aa0313147e252f980ce4be29abc14b0e064d5a7c0c4c11eef164c2ca95049ec34d1c79dc6f926ad3a262ca85971f49395633b863e9c7332bc59d8543195913362668e55270a3cea266c4cd1e76135ca628fb51ec23e0420480a70b2a074c0ed85932536138c00a8e890362129c0c18e391eed53163a284d32a01137e3a285910b2613842bd44cd899a3e04a6284df1e755316a6280a71f5b16440e981db0b2615f47d681aeaa0b4a6c00a84a69f1313441d144cd9f123ed47b080910812541c2668e89030602dc3df87cb2a09541e01b8e89099b3cec7da8f89099a3ddc26c84b11ec21db46c344cd899a3f12a82c037030612dc08855038b8e12b2a80c5910b2615ea31ac5930b2e029431a8402a9ff1d242bf54fd8d160c22a62c4d11e7552c60279296a793164c2cb83fd00264a6a3a8c7510b414ea646186e49f7716542c98fbaa6eb16542c9859707920f2c2df801b08054b169ba86a6837706ec2d1501580620364a2c8086a02733d41e550078572088a7e2c5950b263f127efc68926753f3e0d7857c9f8b03dc2534fbb87424bb2722ce4526d638c27dac5930b2e3ebe31483fa9f5b16442c9874b0af53e9603383ca9f471c840ba835c9f430814101827e9f3f01c49d4459f8b12154c34f859f269a1b8a6fac79125890ed619c8328851b010c027804d005e004c1d184af1bea19ec1da828d1f3e03ac2688fcb03063e847e284010a2a1f6a7d0c04f008601347cf84d11f96060c075867b095e00bc7ef88710f9e0422146cdf511720a321f9c05d04450a361468df50bae0ed433d83a3095e010c026802f002608543f18867092614542008faf0a2e0fca146cdf50bae00bc14693c89c4f1c0430c464b8bd25392146cdf507460ed4026804301d6175c33d84af005e08543f488a10d4e0a3439483f2851b12bc33d85d7005e013402180eb042a1fa445086a70e4a1a943f587c1001a0a347d386df1f6a13447d9863f0ce63ec420580df01650a3600a804d008603ac0778fa50ff63ea4006828d008601347d484af0cf6175c01782150fd2228435387250026004424085c10d260aa47d1864b1f5e1004268886fa8ae14d40b58376851b0aa418483071f460d0c18b828d05723e821dacdf50746010c027804d005e187431483b501d63e7c7d783b70fc620dc80683f389a23eca1dbc5d704290ed61d18df50c5219ec2578043009e01340178011076a3e7c7d781fb0bae02449e485bf0c3a0e6443387e10f3a124427383b710dd0ed66fa83a3202a3eb42eb804f00863eec31485bf0c3a19ec257802f00220e6443888bd0fbe124435284e70db20f3c1f985dd076e0ed41d8888d0b7e1f8c713879d1a9a024432b84371c66404a1f9c0110b7e139c1e78629095e010c017900707e63f3a80ac02f095e53127d6c04f008618a430e867b1f8a3f7c435884d1f5a4036048840929613f7e2578043009e124c28b8fac9f7707ec0ff862b1f753f3e268900c9f5b13447e54df5808637d480a804f1f9e01347db80eb074612bc0178015002618a420085151f5a1fec4338493298e16ec2da86791fc653dc7fc82a91fbe4c741a183089f5b0e8c021804d1f6e03ac01787c7095e3eb40874df5808601347db83a3095e00bc6fa83f3812203ac0c184090a2e043c3e3883710ce0fcc996c5bb09251bb6339863f0b7e189c31286ed1c653eb60c18df589a240926f8c10f0f961efa3edcdf1021d017e02f87da9be3124c43387c690df0f3c7d6481590de2052683c2591a0d1af6311808f07e6214440087c30fda0a3c05982d70421192e311867b0bae07ec6f88df5073208543f187e90ff61f8435e88a1051e145c28c86a50c961a9a35ec399106e219c3f083f5091a10541da84e707a23eb2325c64b0efe1af4996875c9b0f120429d8d86a9f7060495c54f98e2a14c26c3c5310a2e10246c354f783024ac410a54f58c520ffaa79c5bf047153c631a8400a9df4ffc10854ed82a205040f354eb8af605ac2c254e98af616140b58538a9cf002c041434d869a0c221dec5dd07ae015c1de54e5862e08eaa71c5dd07ae1822a70d2ff0521537e18b8306a9bb531443854498daa5122a6dc01b07fd536601c80351f253d4e07782f91ea60852a6bc22305da20243f94e0fa9a6383aa6ac5d70cfa084417b8f53901a1f8a3f8cf530fc608442da85b105ee) (ReplayFast.packedGroup 6 0x86220bc7870fa50fb60be826504b2380c7308e9482fb3b242fb817d099638c431a83ed1d9217dc0be8cbb09b6132c9368e3087db17dc0be8cbb1fbe3a3c3b287731dba052c3818ebf04ba1b7c76484d9074e0a0c601417d82fa3b221dfc517265a40320bed509077e3b4c0be84d11daa017c76783ed1f6a3b321f6c5930b2e105c28b84051af505f60be805f0b2e542476783d327923b3420b8d5a877f3e0476441e583f6223497f88b282fb079401d85d502fa017c1df8e0907ae39ba1dfc4af03ca00ec2ea817d00be16442ca81531e02097410888990fca1e842ea8de90b22165c304860507a6198ca8d41e582fa079474e83bf095e16542c98ec91e5a09a4a3a84a6877f12bc08281e10b2a1dcc2c98ec91e5a0e84976933b268e0c9c2e0953083cb05f425784b3096a3a747648f411e6a3984a9486f9292905f625783a7095e017c2ca859302fa07949369505077e384c25a84dd1c3d0efe0829269095e0efc75584b50d7a3ad21dfc3d70baa39ba0f2c1e5095e041435e83bf1f0a12d47b843bf896e12cc7bd41e5895e3dda0bec4af0751017e6c38cd509823d34268839b1bba399c0be84af00be37fc2fb83bf0f923f7c019810526260794134934683cb07947658ed507da4dd43e38ecd10ce53026eeccd509ae361a1f6c1e5021206140c183ed055a39126c3c3bf0f920ea466a48998db2144a3e4c5950b2e39da1dfc8990f92399c1df8f4d00be37fc01a825f0baa17dc6c38cbb03ca12d4a3e489980be37fc01a85d525860efc7a687c91cce017c6ff80350bee1fac3e68cd509b2539465d47c980be37fc12f85f7113232ec3e4820b09b6052c1438ba89133041444c84af0d7a335244cc05f1bfe097c0f2803528f10efe2ca859307424bb47058ddd113212bc25383bf19a9226602f8dff04be00d444c4ddd8bee540465d4cd58b2a165c7b04ccf81ea04823e4c5950b2e1f249b58f190bee132c7228cbb095e3f147a685970b2a1f249b584e31cce12c47a8950b1e311f262fb84cb1c8a3b2431ac4af24d9079607580e903ca3d3434a8e0a87db16542cb8eba87cf4abc76140c384be1754a56800b1d09017e74495251d121f2478786690eca11042fb87770cee3b2c061805f0b7e37a47308ea10baa0f9c12c8e452a3a3d141f6863519750fb61cb81fb0b2a164c2cb951f1e9a32fc6678cd5041e0fb4245944e8f933a243348765088217dc3bb86770186017c2df85930f92132c65d8e452a3e53fca8e8f4d1ea23d1428b8cd48f933a247658e611d421d9422085f70eee19dc31ac03b0cd237a42c88597197e336c2258e7a87cf017c2e085f70baa132c0f2803b03020806a64821483cb16542c980e701d612b47a6417d8b2a164c33d867d1e9a4bb470540c39cce1d943b985f702a63b44781405f80be382c3e48f0325f21d943b985f71e325204a95405fa5f23b2c03280751bba37a43bb81e503c2161c3b9820105e6054c7818327047608f411f826b1d420b3c2ea86351e8a0e5c79d8e671eae03a401d82110fc61fac40687c11ce23d3434187e105ee0be415583111c8a02443ce83e7016e02cc0ad817d0186017a7abc5f709960aac7224f3b9e061d943b985f70d323b4273dc5d504b253bca0047c9a5f21f22730c26b2729382e2ca85971cc137a62ee85df0bee382c0a98dff2a4617742ef8f3b1cce4d5c2d885950b2600cc6f48e7b25861fac3e694e51eae3d32a72c0eb096a04326f4c5df0bba382c9ab85d92a4e37a476552c5830a1ca49624f3ba6ae382c26b8f3a9bd309a49894ddd8b2a165c6f4936b1bb93bbe76b82108f933b2c137806529c91ebe3d787c89d8700ec0864ebb9e1e4dac7614e619dde4dac75d4e0b9cc254a47054f4d8b2a165c769936b1e99382ea9685df0bba3c0c7308dff04ce382c2d885f71fbe32ec73d9287006a0c3410887e9103a0cdc2fd88acaa5b177c2ee8f030eca1dcc2fb952b9da2399aa94c105268d39867058fbb0bba3a247a681491cc254aca9480eb0bbe3c0c08687cd117654b4733948126ad54b62d885b9297554a6a94803b1cf554a62ef85dd0bee3f7c01b8e45270a4d5a705c5df0bba17640f08773064e54a4730952f1d9654b401d80331cf6382ca98c26b267954be2ec9526aa5b54a473081e10ee60c9c2ee85df0bb24d1c7448ecb1dde4cf411f826b1cf62264a95c4af074e4d5aa94c1e10ee60c9c2ef85dd1e0616c42ec85f7020a3f7c73d825d029237fc01a82110fd61ed4a938ecb2a520f64a9255298106014c143823aaa4f16542cb83c89bff16542cb8e0b26d637faa92d5091e913c0e2ca85971e064dac75f4e458b2a165c7225523829632ea73dc5950b2e39ea456ccbb1fbe22b42718e9caa431edc42048ad99761334a9086d90baa138c9ab82590c1222b43f6820eaa4332ec2c8859509b6144aa8fc4cf1f8938962718cbb899638949c28e6c87cf164c2cb83e907ce32eaa00c5d504b25002a8ec5930b2e026c2014fdf89963f7c1588e249fbf0ac494e8e3e9ce3130c7ef44cb9f6a132c73884d509be361aa8dc4751e4d54660a48e08aa2f177c02a8253044554362ea92c2a9ff06ac2c8859309c253fa7e7c6c1113939ee2ef85dd1cef3a3c9b58ea09ce339dc73895091cf539f62688fac89bb16442c984dd2a1a3f3a73dc4cd1cf6101c20b83d30b2e3532738ce7128e6)) (q (ReplayFast.packedGroup 6 0x55a63bc87772acf025c04a81e6aacb01ac1e64bf18ab22fc2ab1d3390479558624e84fca9ef053c0f3482ba9ee20aa0aec12502b9557e184832aaabb18b496f555b83ae0d7aaacc3ab09f94c4638593110b45499e2ab8541195905762a1815d24cd4e662ac93989a4b153c69255578d3e321aa22c56f2889541ea6086bf2a0d5096103820504125092aaac7711c164afc09b8e312a7213f2aa9cfd704ae446296ec5eb25b9507622583ad283a168a2f1c5e30c2d5076a0e93d4a7c3032422593e0aa0b54149145551893a1a5aaa7c1f108a6168aaa6c5c10b8e19823aec58f1e1a1c343ae554b864e0c940998238aa9308f41425547825a144aaa2c20504120c92aa1c8cd0e591d76441875caa83178c30946578cb6195a179c1f30f1a0cc42d182f3112554fe3bf869f0dc554f622793e0a88b126474242f391860bcc34c9444aa7708a4039553984120e8434a85d085e71b0c092876b0ee221ec40c82f28a371c340b1851aa73f1b0c9cf540f889e031c9f042f389de503c24082f30d2d3b267018ec8aa6f004411e552d8f0254b2a9ac16b036154ce1b2870b0d3e1cb2a98c0d503cd54be0f68a46aa5b155c2cd552b8a062eaaa94c4810a71549e786885b90b63c42a92c53903aa13f2a90c0c927c304949f048c18efe2302a8fd519031d32de6548443196d547634f8ba8aa331a7c6104c7d98fa4e4a9f0c3ad0d864f82a86c25904823f6aa82d23507a6485a460c69f280e2304a22550184ca092c12b911e90ef37ec43b8280a80f1dfc34f9406a9ff157420954fb8ae24ebaa7bc6c128dd53963298476a9831e1c2d154bb8046007406a53f5a7ea0392a56c559015e423aa4ac12509dd524e113827ea8fb5484040540d88c650329f0d3e1084151e62a283e5243951d62ad8369255d20a622687850c0219ac4149390816b0cc405a54718abe41f2a35d14304ae400a80dd01b04ca09647e3539b8a6e14c40b79332a037456c12b901a906b1e349cd8834a8c30eb435f84f09183228c46054598f16168aa27c5690a6d51361eb9138a88f04d411e540d8c025032a1cd45900f938062ee8e00a83f0d4c0f3540d8f1622bc2d154078aba1cca9fbc0fd03cd4fbe2f083c0a7d30ae40ff53dd82ea05b425553d989a24a74260910d01d6497a9e4c0351dba0f5c02b92caa75304dc1944f299e521f8a414c82911694e7e0928842a52b4a5407243f38bc20fca403c8070fca08429cec1eb06d222fa9c6c0391c1a4de646e8210a6eb4bfc038865f1c612ef65eb833117794dae1318249223d105e0c78a97152a105c521535780da08ea9a6d34d1fda09347e8534d84ca092c8b9534184c209247dc532d82ea0d7a97fc07104714be67dc824d1f994b0e06592c28fdf177ca8b87ef0c0d167e360859ea5db01bc27d83cea53f411406c8fc684474a7c11152dd885221de03883cc90870eb49c884f110ee210a96bd3e90b454b163c3928c905f0e449d4882ea587026416552b5875a13c2958c1f30e1d4abe9b192d710691c3e3c6939d106916f638785bc895b510c256528daa0e168a93cc227076902e621280f2816b1b0437240038172000c05a524380ce4caa90ad34d0b4522be44a88af0cd5468e380861aa3130b14330514b80ce0f3280ac0e907d940360b28102a017081496e4f538d063d4a72cc3971cb13feea3493789fbf1964a304fc58b9a4ad27c0c5d329751f4e29e87d29ef712cc9624f7784ae40527b0c03929ed167e3bf859e9eaf1504a23487d889e21f27a6c453283d236ea3888da9c8b178c7224ddd81fa37727a2c03b042137d61c18df49e7700dca7d4f118192501a787c36f27b93c360b193d89e0715249c644c98992524a75ac2731d69382e0998e0a9dbb00d4a8643b582560ed2250c6cd09413b561b88f109da707dca1c4c2983ee30a2459c1ed27dd07fe0ff88b2911b07ec44648358f1a20d2267c4cf26813b3e2c9928c9d9b468c15c91889d970f4c89c4ec9a89a09541318fcc9d7f147c2004ebb81e2048275ac6f526a93aae2f185e50ef53a862b58cc89d2b026404a82ce9d1f1684a0e84209d0b05ac29a4e7b8b86184a73bce7707b20f4c8054e77a4860f548104e7180de0f2a737c1d5039a06c2733c01d026251aa722c6250ba138c62f583cc9c4b01ac0f34e1fa4f2387c570844f1af9387e232844b15b1384e709846508c6115c5714e139c262c1c22c8ae09c27119c22d8d9c9c1708b41944e0384c251326fdce031c160f5c6fd4e0b9c063ff41e990029c073fec6fd83d9241d37fe8ad83d5229537ee91383d907aa48526f4c279272937760ed81d91b0f500c1844d7b86c62d125a0c3631681195e32b85d09ab716bc0e581cf0a6e1dac9524cd58d161ac2601c0a30a4a1002456c593281922660ab81d7273d1f4e465819d0b391f260f593f68d7b1e1ca2243ed8cfa0bda0bec05f0bee0fb40be8cbb115a0f5ca8c46358d161aca26ec03b256208420bec17d07da3a7401d805f1bd2542479383d31cf50fb626b83ed020a1af21f6c5f71c4905f62fb8fdf020a1f242fb8fdf07da05f402f8e611c120f5ca948fdf09ba09a402382af1c7e04140e981db1e1a06bc0c08b1887db05f41f686351cc209947044635847e4c4a1f6c63507da04143e482591d390fb62fb8cbb02960fb23e4c4d70d7918d612e82671d3a52046fd44dd84d2) (q (ReplayFast.packedGroup 6 0x21d427e84810a06321c34f84b88b3f167c2818c20a75f1dac320877103ea0dbc991816906b614ec96895591d1d3d360f887870b12194c3b586411912317c6428f4d0d7e04941bf80c707c6553c6418893111e0f9443d87a9191613bc0ab952885e7194c61882f30c9d4c4635f9310a74b1dc4abd84fca42b2a74542859f0a062a4260fc787242a1af2179c2db1846307c60a845305e52b164018ac49e9b30947a68c84a73310b406a52d78c5a10941fd4c5d8ef21ddc317829f25ae02740f34c4198ba0b9c620487790ee293a677c1f119dd4dee34f855328314ad63c183651e1a4e949c94ef191fa111447c4cef815e4e62488c91905b62442618c95516130b6c4bc4aa9a0c203647f44aa587ca421a551c20704060ad2522d2f1289125a602e822490ef29045234803948a291c1b38aa8829b15cc3a640c598622a92023c7770ee25644ad48653008e02f405d81f5018a0ce40958fa11c160354a1d9574818b031402381f5017656a4ac8866f05623324ad181991005031602381f5017602f4ad486530ca20314ac8876b0c822c2462289691de219bc15982ab056218f4a1b95a3100605940b5802d1546022443b4047ab220534095804703f233ba023d591029a1dc419c8e0b008e3e84ad48653018a311477882b1029e0a1a778c12b067255a4ad0414dab220ac40a695a29a8f15ac9d74969920a26fc16d8968988b241c4b582db138121de9c2887718892a8e62c8abf15da2c2c5708aa316062abc1bd8ef0984b323416d8c2498b31e246a34b0998b22c22788c03d017d3bc6360854b0eb934966928d2c9b87158c2a6855f1b8534ee3bf88d89a6b15143ae4a4586ca0da45224cefaad252a402380be99db48a42d29232808f011c04592b4989f3bc46278d3098bb310416d8c5c989f0b6c6274c498ac62b82160cab915ea0b7453c40c98c4a18fa062d5912b52194c0648417058207c40c78787014e168c44a87c5018a039403a95aa818b194c06380c5183d1c3e0f894c0882f117c2298c4905b6347a160c0c92b52063cac8863d03e21e1c2d1888f0ca60b040fa80bb06720cb42c486410e1e324c20b82b11005105e42c816b082e1b04a37816918dd200e19c86530ca21de43bb937b0502022409e95308e1f07c43b5870f2b4e200a55bcd350a0634ea160c2b1029b52a495a803d029a04f4160480590b255e46498c6f075651bca2486bf1911200e0f882db0e1e305c1b28c2a882f33ac6178ced1e2233ba160d569017d0326ad486530b324fbcad795a90ca6564406480bd01760ac40fa8fa10eee1dc414395a3011204ac9e68fc501aa4fdca1d8308837707cc2d140c9856256442cc818f2b5256bc3c3958d0b46223c42c88031f42194c331823f0c821dc4143827f2b46022410d93cd2af656b420b8a7305e22adc0dd88050192107ca2487fb05824bc41a19314882f04ac01e80a70c820e24477885d082e512424f814f2b3d56b6ad4863d2b5956bead495910562194c328859908ee4e14545815310ed56b6ac68a892a7a1c3aad5c2b1050d56a66138b0eab4f0d84ad2c2ab286d2a0e5418ac4ab470a1c13f80652ac533ce451872a986333cc1738c30ab431dc470593cd01aa4fdc0165581850e09fc044823ca6f71de43bb958126f608f294ad2950b41541e3c3950694830b745204abb820212aa0ddcac3156629cc55b8abf157603242258787037521760c78a9715122a2c5378a8f15261e1c42e559faad200b269ccd3918bd567660d8c1f1846503c60a559b85b656561988c1499e7565467955999512063c1988a84ab2f2a342218a8ea7df50c470f8ac69a970b7c5974c419a960b7c6204843889e210a417c6c1066220ba629c05d27dd2a9654f8c531549565616f8c2eab271e0474755918cda5502ac5c1f12b15563e2ba8cc89a7330646408c851a723222ac5c78708ca4a32ac3cc93191a167c643553d953a0da4521496f85b625ba69cc0c92a79345e0e585ae98b7257416d89b298630b6c6184c5385ba29c2587cb0f14dd30e61e28072984f309c17382df18312c3e54c82dd15112a0e54182dd161d2bf615c81e494f730e457e8a7a960f314c5834c3998720b7c16d8d3898a7316c173958e987330e41738c52960f562c5834afd95760b7457e4c459a2e0b6c622526f8a062bea62ccc5905b6351262dcd4305b6315a61fd587187e352416d8c5a987f49bc61f5587ab0e2c32ac7c2df187556360f9952eab1729f416e8abeab0f49bc5614025802e009405f55758ee23f1419395870c9d52a600894a8aae755ccaba89cb08ae277aa92c76b0ee254926a3c77f1a8d535e02e94d698fb156c63e53f78ef21ddc07c93f6aaff09d41358328a5af0284abf43dfa5ae0f7aac4c789072134165ab8d0506ce351aac3c02b06110f462f583d0ab07560c29c556daada323aac2c7870f12350a417c789105d560e29b849b0b094b3601a92cca59700d4965820cab0301b4ab1557f8c5e0a7aabec5eb079155ee0388e309f8b382c7e24d7b9af631e2abccc8527aa3062abbc69f246555d62258445139155ce4f589fd08862752ab8c5630a9e3662ab7cb2b06d230aaab6cb4706c631ea95ac7790ed61ddc3b192b4aac71de43b587770ec6558aab5c62d07fd4ad614382810672558a0ddc6bf037521760f9941c83770eb4210885d10b221ec44781bb2569) (ReplayFast.packedGroup 6 0x179c94b801100920f3c72b84f301b63de4ae89499091d57462c7858910d2218423786630c2614041d1448f8b161634075848e88d719a423555cd9e7e573473155cf81ee00b2ae6c4d91e7d0eee02b83baab971a0c17b55c9868a0ae4990483583e620d29f7d3ef286235542298d4cab8f18e42e855c58caa3ee2a78c0a529e149ce03895c4a337182c2e85197a4e608f27eed19723360f5c7ee544d9f8251348a14d3b974a29545da8b9f1626063c057856303d234eaae2c5f30799570e2df8618a7f7500c18253bd9e1a4ef4a314c6b82b631ac9fd9462ab833294add8c98a8f7175ca3d55bf9dae0852adec98f130256ee34f818eab6703ccad983feab731a44346877aab6f1b343bd869109f956d6a7a80f32b67032c16755b1898e0e8aad7d51504b21f9c40482eaab5b4cac2f3956500e24aaa403c80705d556ae2f4823aab4f1a1c342877aab471acc28586b6ab4309c49aa559f8d8e1b142e8559d8c761742acdc79526e21b143558702ab2f089c672958d854a09faac3c33d11c156163659278ab0711cc3298c4f8f3219da5ebc3f9087d2e6605381ae894706c40538e0e810f128c29c4085810e00040424a69aac22e6453482db17ad0b0662782c0aaf70f24abe95798bde1deaabaceab0c2554a6a94861aaad307dc0a481b0aac3558417382dd14a555865c782df14b555667cf82d10cbe55f2aabc11902260e1c9b481e702ce4f9a9afd469005a4da403282d0982348d49af90ee97b32f6453582e7182155563008bb0a2e7090412a9172aa770814169401f802e007c0465263811254ea928d25124ca145c931554f82560552aa3c03b29920842a94c27d0bd2184aa86c5c10c25540630086e49053191441454fb8b825592a6bc08d00c2019c21e540f8c8a503aa27c3cf00d64a92a22c06701194ebe31883faa753182c38853a582560caa0bec17d09993ee630881118f2a19da085c0d91f7201f2002c111000a042a9bac5e70c2d09160fd824500aa4dbe3d3820ca35f2c4459282dd162d3a3e07580e9235d351658b8bdb06ce2efa682cd7b1a09315e62b8d449a673a3c8e84cf18a7a34ca317c62f19e131663c38c58a66b1e14ac252ff8e2a513a733c6cd1ccd346e38c944499ef1c54a7d4ce98daa4ea2250c5f325fd04c609884a086e70dcc99a4beb97d633dc199833519d117b62f6937499ef33dc1978d1aa6a310a471852f98cda178a964c2e305ba2e4a685c04329412dce6948d0b06c62dca91cca1b144e120c507435381420d4c07e8176a317019c7184c4d85aa31328c4c065298142ce25a907a9cef39dc92a923907ae405a680c8610f753036606832f066a3402684c3631a11408e81190b304be09148c54d438bda08da62bcd4305aa0b8c62b4beb97922fac1988bb69a8b4d445ea48af8f1622bc2d04cf18bda4622606cd45066633c25ddcbd517760cc46064b6d81262db288fd36f29e9408e7ec8fcb048e408a859d16504a644727f6d0b3048a4e927edd5012a1a4be27dcd2c90419093e12b92ca8487093c1218fcd1f7209447de42439fda09741218fda9fdb4ebc7f6424fa9ae099c127825b223d535ea6b911304a644baa6bc25f048a45caa60c5ed04714ebe1238fd0a2f3474c25a91cca26f3eac80284b51ffd445633e86a69fa719ec3534fbfa22a3fdc7df82471fa544568bc913704a644528bcc24504be45e29d2d0b304a645a49af90aea27f44fc85284b52289350e6a182d918754d4660582dd172d4c965ee8be9088e2f7a988d3250a252ef65de8c10a5eb4bd422b846313d94bd64f4845914593f5e97a93111fae3f1a988c24f04b6446297ad171225209147f44fd784863f5a5f7c44d17dd4b867f791ef07b247a295ac42f25c12aee34a8abaa42b23741064fa183d620ba7a6d54702a93a3e8e583d3238d34e63bc877719ab510c2534c318d7e13b2613d1ed080a479a60ac29302d20dbc1ae4b0f8a964ad2459c0f70d2d217645992f518d50ed60b7958285e71784a6b40478ee2011c1798b0f06720ed49e6822f10ba194c336866f0c7a141c2cf92970792143466a818f182a541460dcc8105b6306a60acc1505b6555c6494c15aa3e30aa587c2f3008e190442e86530a0e4d4469c485d984e0bca402c15305010bce023877105e60ce41da93cd045e2c3c329866d0cde18f4283859f252e0f242868cd5031e105e54e8a8b15221a7ca8242f3808e190458786530a0e4eba023c85d184a56a40238339031e1dc41da86530256189432893cd2a724e94aa2885d0c7a105c179459f842e022c14342f383e2194c3208c310c9e0bf4402837b05b63052023c85d2b52011c0c78c250c7a19b4179959b19260cb47d08653082e194c7a69311025a3a3a179cc250c7a07c41798f4d18be140cac342f385b6254c2cf82f2952712642c2485dab52194c32886250c822a4c19c955510b92a4e0c795a92b322a5c32993ef0c7a194c3208a89152607cc90a53d589a20ea29d7ca8b2b2e2a4a9a8c64105b65672549ca8f150a29bc549952115154c463c381f10b12194c3208771186231bc62f8c8518323d34327837d0d82114c09685a3111e216444e93d50e1a0eacab08c8a900b1e1c2c4880526a130563c38589184630ac9888c168b3f566c16d81f1182a167c6154e8f83e21e1c3208771190a031c9d78b370ab622cc74788930756))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc27984f50a5250cc95d8b06916f3cac2588f0710ce22dc1588e9b1aca0acc7854d658bae12c43948fd2809f38f494b83a3005e013c25784c11c5239342eb8f071c8e08526aecc4f08d6357494e92971d020e8c02784af09823abc7b78f0710e21fb44464d5d989e3cca3cbc7971bd5278e9c28e528f2f16343cb89e30a1a35924f1c441189e1e5c4f18459279616343cc850d1b7d278e2c6850d1b091e5e5758c4f073e091c235858b0b0e163422084af1b4a35746eb89e31b1e36546a883f70f2e1bac2d781d115ba119c6c9865323361c643bd4dd78b1a35e622081f90a2216bc6b6879908b237526aec4410d3e07e42d787990f26365c6b784591bad2bae2c7858d1af235742c6858f08b62baa745c4b71e6536967bf84b71e72398c7434c4f989e162c2c68deb1b4a36ce6d98d8e9bd716342c48dbd9d1636426d2c51f1b7a313c235858f0b1a159c1d18deb1b4a357478b8f2b07aa12d476d8e069bd7313c6de856707464ab423585230b4e15a46f592c10ca61444aa052c18b0e1634220843d03c61dec3758aef1602116c6b7869f1ad92c06580869f15fd2bbe6b2845b15dd4ab61238f389bd716346554dbd989e162c2c685891b7a36446f58d8e9b7b313c2c685891b7a37ac745cd6b08b62bea6f5c5250a46313c12385870ace16a42d383a31d1610c42178deb25da379c0f34deb8b0e179c2f78deb0ef53a2e2c383c92af6179c6f54dbd989e162c2c68db39ad22be622d8af8989f091c2c585870b1211043148c4f1b7a0fec2008013013e4a5c79c8de71d1610f46d985a9254735c493bcd9908b62c0a745c58b0b0e16243b1876b0ca655d42828dd99ae2366422c8dd89b7b313c6dcc6291b6f028c2004db58ee210bc27e4db389f610c40f34da78b1e162c2c48db309fe369a6bbcdc508b2359a627c50708d636d46bb8db7189d35de6da846b048e147c6bb8f891e5612d47358de71e72148c314839f0b0e16241fc8dc71b7236f26e3d2f513a536f61cf8d83252613f42f3842f2546184a6dccde7048e3ce42358587002e00bc0258e9b0bae18fc3a095751d561b64adf92ac9b6f163c2c492771b7136d66bb84af0a4a148c28f8629048e11ac1d18f391e5612d47358db51bce0e7c2c48509028a05244368e0708624c4478b8d8307aa274a6dacde7073e163c2c3858913f64aec6c1c5e50d9a17426bbc5070a0616246c48d671a03116c5794c4f8b1e16246be84ff0ad214146bb8d830d3e3602432cdb50d3e36da236ce1f27dd0946a8a8e9a848f094423682469017195c21b843d0136034401646a98c4e18a429844718c521742236d49908d611b494b8043009e0e8c26884c11c2e3abc7b78edd1c8e3c1a236d29708d601242368f0708e2102c726866989820e8a238c5891a9e573427f8d5488db013c02495d710d2218443887ed0b1e162476e8e290816036c23643ed8b1e162c049862307e9091e128824707da0ac471e43ed87da39ac01b858f0b120a941578ee11e1619a406f808f030211c468080b087db163c2c4804b055e3c2c1528ee10cd2037c23888651016086411f82ed05e20ae41c48ec710363bfa123c2511d36091c7038edd1d36097c01a846b0ba616343f187eb0fca1e7c3da87a107723c5c1f68f2b09e635447cf8ec70bbe0154303846101010fb63f587b50fc6219c2c5858d0cf6125400580e30101091e74d825108d60fb47958c4f1cd636f43f1879f07723c5ca5286a90be612bc763824702a6577477f4dbd8076174c9604c4f898a1aa4a0043ed88d63a2c76d425188d60f4c1ec95d71e2e381c12883ec9153003405846a9a94a13cc2e085f309524cdc9998ec71dd639ac07382470076535418795d887db174c220866902a63bfc36f82630d5222a430288a5101a313c79594a509e617042f984a926663b1c77580e707d9313e25a8eda9153019c2ec83cf294a371a354c1531dfe17dc3548f2b0cf63c1c43388b71f011aa62c68589294a13cc2f58dbd189e36fa128c3d307b2575c78b8e0708d6174c25795db1e5612fc26294a51e6639ac2ec85f31d8e054c77f86df04a25774aea8e9b0cd2181445488a10d521ca41578f0aabbb1b7c2e987e90fca22843d08f810d5217642df85d30e4a1a6c31f86630c09576e257867b1e0e219c45b8f812bb3054c77f55d7a52e4e1475e83a31bde0a342608e10aba710c4ab255d1808a39aaa00cf170bba0ee43cf88a5280157362c68d50a59f163c2c595d287db0c3c1f64f078b16163433d848c9b8f3cac2c4814902a6142428185071cd63bfc25a86df1b8d3b6e0a48e6a9d1712d4075848f00765372235cf3f08d60e8c9c284d11cae102c7c1446b9e7e11ac75e8e1c88d757442c785892bae11ac78395d110ca1edc07182610109218e04a809b254911aeae881531c3a218c7c3846b1d1609945ee446b90c611ac7c34e8b847e218c7c381531c3a21943f68e8b1db609a476e8eb29d17574443287b72b9a3a2c0a98e1d00663cfc02a808101b64e1472b4863ab9a3a2c0a98e1d006657442c7858910c608fc1388edb01c6015423680810f6e2192431c1531c3a57442c78589259e20ec43195d781c611b2967d5d10b1a1c04ad086191db6179c9678f548773163c2c683b888d757442c4858f08d5575612e8f44aba702441f755d19e7e57347458ebd1c3a0f641ea8f871eaa) (ReplayFast.packedGroup 6 0x124a441c08f0447220c2d985b104460a3a441c21110c21f8c2db87fb051d21e62ea825f1dba4ffca7148619e520842407c4a101a649ca405c16b03ee15ac0d947d98a8e232a396c54926e51a1e44188788d0b0e1c32e877a8b0f193c33b44978bce0f22014c4970a0e00a4575417382e6312a24bc0290b1e1624a188d7c809f1f6439640298052013c24b86f30e7a203a24bc50d0b1a162421ac5031999091e123843c8053013c2c48029086a2bbc24b858713a6134c5804587809e125c21a80290b161624343804f092e134c027880b092e10d401485891b12161c3298d768b0f1a1434585870b12569c9698385034e37cc6ef8de11a2233fc1a2830f1bca4c346f1480b892e2bbc21a8029009e16242208d171016134c505865713c60fdc2e886d110c235ba405c3a1073e0e744054d17892e10d401489d3809e162c2c4868789a6370224bc435092e162c01485891b82140c577449795de110424b8d1709e6356a24bcaef086a125c0eb843310c21da427a8534892f2bbc21a804f0b1211046b784970d0e274c23844978b0e013c5778d85088235bc21a80290b1211c424b8a0a9b0b1a2429a81d503b236d4ad3449795de161c22084970a6a07540ec8db50ef613e421e4d5da8ca00ec9874aef9aba10d6027843509a61634014850715de361221ac441279500a62208029279610d43a2804e94431a1c3448e84886b10d436c8a20805300a46ae4d7982ea1c841ad44358b12163421a8029199935b69dd9462886b00a4257804f0b0e163421a83a31ada14446ca8d7908b2379c6ea86532b4e15a43584d6d8b1a14446b64d8f8bce528a21ac0290b1616346e78d690b1600a42c68441009e1bd49808dcd08b2363a014c5890b1600a42838d710052141c2c5858924ed00a601481cf095e013c22084350a0a16bc2b486b8886b00a421a886109ea10d401488610d921da40f18587009e569c0eb84af1c8214d2430c1e303ba161c220877b10c20e741e1858913a61c72430c4fd0a5210da21ac7710052077421a84fd009e1a241d085070ca616247098d550ca6162432b8a2d08c22412014c4411ade013c0968861005210e421e8db50f771a242384029809e00a43dd844109e613e46c8842f0e8a345a6c8c715009e161c3bd874503b214d2430c4af074600a43dd87150a0e161c2c484411b8e194c21e8de710c11eee2838029088235bc02787bb07ee364437a8e5507ee0e7c02785890ca6371c9774d91809e12bc1d18d910ca63d0a6c8c4af009e161c3588de72b4d1eee22087bb25492886257880f8d72013a014c44100524a9428386530b1616246ec4029873e203c22084af144212ac27980290cae10f2510c507144135be32d83c30879288640785890b162884220812d1b6a10f41e18470901f203c0278689095e161c0968db52b4e0e8c6f3480f809e1a24345867929323c747758d6f101e101c71e480f8b16163478e8f2b1c7a03bc24a880f259d35be2c5858d05564e1478e8f2b1dc203bc24a880f07d911c61cf8470989705bc0164aff8f2a18443bd801f0e3928ce0eb84310a710e469da839088d7194c9d4877a809f11ac2c58589009e4a8a4f4c43708721dc4123c1dd09f9013e625804f08d6091c4f48653074216246f58dc715fd27a62c68589088210dc2798dbc848f27a4625846b009e16242208d6f10160e7412392a513c6075c5198af98e2a14e2123cc4b009e11ac4f48d6f15f212bc123865307463ce428495409adf11042c685891ba635ac38a85391b22075c22c92a50ca637426aec58d0b1233326adc43708721dac9724d178a6214cc3b59404989f05d49df4c4b88d616242c78cbc95f311ac027858f0b1a16246258c4f15f236bc6d48dbb092e15b4a7c4af995f2313c235804f0b12140c580c4411416359c50689e30ca62c02627c46b0b1616342c48dcb0a063702625c46b0b16162466989e988d6163c2c48cbd0882013c2358af90b12312c21b839d13c6274e4e9890508b627a2625c7250f752c066e284591b112bfe24e865695f316342c48dbd08d7144423545678f26312a235c50708d616346278af90ad2159c68b8aef15fe11ac34f8b0095ff16346b6845b15fd2c06235858d1ade116c5804d179b2a365c34f8d8495f3162c2c68d691b1e16342c58af8989f141c2c5858d1b66013c2208c4f2816356a627c50715d521962c7858b10c9312e2b48d1725fd22de45b95bb1b45278e21b92a509e60f0c0eb871d0a7122de34f8cb490c313e43bd480baa4a10da38ec7190e3a17423ddc65301911e5e32992a4809f1e5c2838247009e3ce4027824713c6313c123804f1efe11ac2c4840b0f763dd42608d89253612dc0268e868f7716246278247009e3dfc205879708d612c42818d88809f1e5c027846f8a060e8a027c04f0f2e313c1cf846b08823ccc2378e3d116e163c2c48d7d0b1636644f484f3093e125c24e8d8910163a2cae8446f888211ac1cf8c4f0f2e013c2c785891afa162c6cc83f71aba163c2c48d7d08d60abc1548e9b19ba3b842eb803901be312c706938d0f760b64430846e9abb379c799858913d2360c2c78d7d0b1636642c38f0b0e52368438a874d25761d8c6ce8d271aba38f40c38b711d0a49fca664d5d8b1e16246be82ab19ba0b74625404f8f2e11ac2c3858908823574205804f01364e146f394ab29ea)) (q (ReplayFast.packedGroup 6 0x462a5e5c6250c4e1dea5c9cbcb05b62e4a6f2d475147d378eab395309bc351dc5d04ddf8cc634a41738a5e9b8319546e04bd99bbe323c5ec8a989bbf377c54482e51741377e17182e714a92ae61718ab89bb319642e8862b059d0c7e18f941e9baf1d7c34b4dd3a82655ac6e94dd585c60b845714d29956a34a45e54a4f949e0b6c5984dd381e60b326a4ccdb08be2a625ecc2e117612c365ec8b0d05ca0b8c5614b0d961a0b846a44d3195ea34c46004dd1a82603ca698c2e11a61373e17282e7179d37369f49198986f1e542c34a7994f20b5c16a8ab894f330dc1708a789b3b51042c24ac1876a1602059c091016529fe2e38d9c918f231c5608a7e9a530b946944a7785c20b5453b4ac185ae0b545604a7f94fe0b8461e4dc78cfa0be26e2cdbf222609348974dc18f2219da6dfc25922e536f632a804694af296c1988a569b771d843b886769b6b0d14a6582909b671d1431f43d18ca60f426d4c33318bd11ae3c7846a9b4b04ac9ab4d9d852e237a6ccc4011b2253ca6cbc6310a4610026c9c42324e53646a788cdd07f9363624093109b0b148c9d74d7d84764c9c03482ce862b108c94b801100260c541e64d77882a0ef26b7c6cb2b0d356e35f95009a2f143c35b418d82b60d9c0c64d118ca60f1421e4a45948a4afa67fc5c70d6d33be1738a90989b097c9e44c2f94da0b9c5ed40b78122061c20480b6985b19cc31f4c178572545a5c6c17d2b4d22162ca940890bf170430c430ba8060c2a0dec3e50e1a058c786819d110a06f442f841e971719ec0758e5e96d705bc24d8532966703c4090813b27011f6e139959105a116d60758f610b6a1f6a596c03f2b9d21ce9c384bd10e62242595c53f07ca06762d0819d0a3905763c3815c9503117c6774a73a2f24322538d51d176922de45b8ca894a703bcae548878baa083a415d13d080e44ea3fec77123120ca23f8c6290801172e8f791e907a647921bcc60f0ba10bd63b484fc851f417c8e58407239109d613a8bcb186a0b646944275a59231345fb42458b9618fa111c5c90c7d08862df8612843f081ca9d421d870e1e6432a877a828f1b2c19340e9998206ba06ec4731991016e06c80b280b300d403e4007800e0d840e881d9070e016415282b11dbe534471d805b1dd252f473481af03022caa02dce3b06c2069c1c181d103b20e141c383452b9230b43fe830f25423bf402d92f31cd206bc0c08b2c80b7069c13a82771c0a545c79b4059800e0e0c1c3805929a218ac155829f1c76016c74c80390046069c120820d0fc61fac3e082211dd203740a38e0500aa042a06ec387070653446f68f1b01220e5c1b081a703fa07441c28e6922ee060407480b10f3a0b6c10e8b4c80b70e0c1c3805929a218ac14f82ab1c76001c1b081d11dfa0e2402d8e6922ee060459b405b834e3a641208039000e3bf410687eb0f820e241c1838729a237b478d809100b602c40598179030e101c7988f23043e0374774421f8ede0e0c0ec83851d7214e426a949c81bb069c1c2830f18bd016e06c81491c0901660d38e990482001c10d8383070e016476f8ded0c560aac78d829f1c760e5c048805b01ba3bf41c4948b171d016e01c81a704820d841c181d1070e39a48bb8181041a2cbc596836500b62ccc173863d1661037671d80390046069c12082211dd2037410687f10fc6002c94c821e84430e0c1c2830281bb38ec1c18387182e069c01c82f5048a051c702405b8fce20243f587c105d20d8c058405986c20e0c1c38289056a029c7608ee9068a305a003c1a71e120aa476f94d1000e381402a824b05660abc71d92c711063a62003cf09000e0aa4a688edf034e1de40f182b3055e38ec74c8a71290600e41208f1b044607fc02e87fd0ff63c5495087e32486179c10892a50b62175c71982211e7a385437b830f1df9001e78482a929a23b7c0d3821b1bce0de479b824d000e0acc1578e3b1d3209fca4180392a2a0cb411187e30fd61f9c02e805b00b21fec3e088091e2a07fc14793211e36187406e863d10560ba417680b10cce07ac0ad94ce9057037ca5b8f2281bb38eca41838303b20ddc0bc80b101be3c8c211847707f615acab440079e12534c0d38f37049a3c2415494d11dbe037478d81ff0ffa1fec15792a10fc63a64003888681bb520c0d38f37049a177c7848de707060e141c38df31dbe53445c68b8b055e3a647a78039110e1f8c3f287fb0f420a3c30f8b8f14d2294cab0863d01ba18145cd83310f1220acac44a719be63a6401c9483034e0e1ca6882410446017478a924314e2108c77e8f2304f6037c52942239dbe069ca688241044529c66f994d1070a0e1c92185e700ce108c1e78f2314e6383c06f8a71066214245404a73834e0e141c38c2f14e60c3c06f8ec11dd12c0637a861895df1934a904a0b96d636342ad8d88874b3cd41d294b11d611db62ca8597092d0e965778f35074a3af470c43a58eda3d7c79a85930b2e0e941fe476d96023e142eb8e4f04ae02441cb876d007207ec10887e31e6a1e74505929d1d052c06727803903f616442cb80d916023d441ca8fb51ebe024479a8cff0166101c23b8f6899ff1db43dc879d1416138c7414c4b8572220a580d4731e691db62ca859700aa015c3b64aefa70a3cd2575c5d71dde3f4a505c0eb01d23be47dd8f7093c703ac25a89d38cf6) (q (ReplayFast.packedGroup 6 0xf940c68567083e02bc48c81f7182a0dbc0b482931c761da41ab82cd056a206c10c93e5060d159e49889b708f6106c4e080e5134a06344da83a1073e313c4de83e5004e0e6c00c839d017e4f0c2ba8c1503ba26e43b484fd1376120c90d441f873e169484340e588f6039431e89c6831b0634286891c831b26d447a8027073600640bc80af017e51c428689b881cb039420d89c111ea24c44db89b5004e00641cf870b083e246405f81e9015e158c1b3818d21161f441f2881f113250544de441f87360e7c77789bd07ca152c90e40e58836270447a8931136e26d4224839b073e107c4e380e503d2246477789bd07ca169490c441f91ea26d4013839b00320e7c2bb8569123202fc4de80af07ca41da072c53b06fa24c44db8449018e163c1ce839f07421c2c20f8919015e056c1b38c6b031a0a243e887d5103e22043d487c51e1a048c07289bd11320b3429c876909fa26ec0928991044e24fc03d89b2883f14ec49889b708923bbc4de83e527d5106e47a8931136e26d4224839f074207c42b3853b0ea226f462789a510a6271c3c0870b0b42224438988a3083627140c689190ade26e434f872a831b02bc0c6441b883e24c44db89c30836166447a89b5089211ec0108019073a3c5430889b308ee24fc046807b20113c5623d879512621664781c4770ced270e2b3853b11ea24c44db89b5089207c442989c70f02168444783a1073e1d444de8c4f134a031c2c7959328de270c4dd83ad1365270e4e185091389270e1ce83a10d821afc4c894491375214e31e847a883f24c44db88f5018e26d422481f10ace14ec20f47518ace14ec47a81f1126226dc4da8449018e0f9420fc40d10a6215c42c88950ea2107a2b3c599126226dc23b88f5136a11240138019073e51544de8e83123202fca56447b938623d449889b70c8a11544da8567138211ec3c58f03044624c44db83a11d9e3b544de89a51e1314fc0de4f0391ea26d422a80270736006448c8ef9817e2a9605790788acf23d44db89c308aa11e411189b511ea009c00c839f2762159c48c80bf137a02bc5524eef8ad63a0a76fc367272524c632f89309d830eb443e93d292630e741cf80d3087d249649282e105aa23aa492c8e905b624c2473c91d1302239c492863d1d823b7c72a839b20020e6c1ce921307aa19cc9124ee9873648ca76fc39b2466052476dc39b074248ac25a90ec9d83173435b4927873a0e7c329843e924b3a0c4928a230a8a27aa492ce830aa214f44f348e7923a26041cf83a1124e239c2a9853d125e53e449249118ca610da473c91d124e239c0f884650b3a223c1cd839d073e0e849159213243a3cbc76089210ca610fc06989109d83249c2c4839d073e0e841d6841b124651242848915125a4c443c386c10ed22274298851912493ac63b49310923b260406e891d0a0e248a48ec91d0f32009c1cd8019073a0e7c0fc85af08e6247c05f8921075a41d4909840924193abe241922a81bb037475789df13923ac475cc50713c93ac674189e707360e741d08483075a4842757ce8301ba3a1c75789f91d6218f472f4eb187360e7490983ad0a0e2852757c39b073e0e842a2922b243a120c1f28e938a0e27da743c39f0742272c4e8854507ca49342418507139d3a0e0b594149cbf15742a28a2a9cab0e6c1ce8e4fa46240046ccc3d7242534ee4b182df141d281e0699270932f265ca248a069a5f436c870851721bd31fe3848f030efe1a7c440954296ff49b473181b095ff4a2ca094ab783ea50ea407c80f059d1df61b48b34826f31fc59a401f97b23af400f8d3b101e4e24154863d0be6379ca34839d2b8e397c2848619054a393c14b928b1caa4f0c93984e7070e019c03a83ab011a140c01f86b9026e391c952877d0f32366424e814f10da4a042928aff16fe2bdc1708ab696ff34bc5bf8e829a5f34bc1708af29d073a0c8fe85571d0d3a0e7418adb08ae2b2a741c2e108ca117c68a4b7fa8da2dfc59a8d051006180c0f68e82826f019c046803f002a0aac2398675026d3a1e3928e870aa6282a745c1f52a693a1e57082e11a4d3a062b08b709c9f007c5ec8d3b101e4e249458e5f1bce51a472a93c30be649cc284838700ce3a047238473011a005401e803f026f3a2431e82a91c9e140c2bd8137036e05da740c01f1cbe140c7404e8388ca0f7a740c01f17b2379c69d880f1cbe1e443cc93c30a1229540c78baf17422e7c5da8ba903e21c2c734c36526f534ee00f8bd91cbe14246f38067282637cc97b924303ae073c046803d007e01047348dbf1a760aa40d74d3b8f224bdc1498d3a9cd3391c28384769cbf3e7ca098fa49cab004ca224137826e53da6efcddf17ed37cea098e3105a130d63bd8529095530463a087390ef52bfe9ac82591821007e6f088c71bc2019c04680410942007c6df4a77884653d2235ca77186a0b5c55a401f9caa490c2f38de7003e3a241ce86191b8a11ac95d8aff286a37ca72acde100ce023402081a7049209040a98e929be74c246f944abab7212aa5c8cbc905b62e425c9cb9314bd393e6f3839d2946571c38e88849c8f19dc2f386189c770dbc9bb4e19835e05a495e46d5a8ea2c622f7c5ef0daa528a70ac55d244937162f786c9294536fe0a98dbf26d63712706c5210e4538162ab8551180937ce28494a29bd714a42724de78ca6) (ReplayFast.packedGroup 6 0xe741d081bc8e5b27841be875d13ea24c44b182df11fd062e20887850a7602d49d8869b0e1a162c1be839d073e0e840c5891f0ace1cb444f875d1092248446589e912451cb61ce839f0c82191421b8920831725e420886630a761a6c0b1870d038a17340f583630e9639040c5882110620d2cac4828905ce0b8c4ad832d066223a467288f083170d8c386839b0fae21240c5872d096a47c23a8c6450eb91a6e31e8a2712c225e205ac63d0169191e2419494837b1afc3608996816b1d441be8411038a0e741d080b513c227ac4f789b713ce23e467885890a7a1c3498187c913c902d620881c5073a0e7c1d081bd016a191c5078a2f144e33c450d847f13d1191e0de80b5126225bc323896b05be241a323c70d0b1624c43a8837d08220e741cf853f08ba166c44b8647113e190423f84368c8f1afc360895705be1a6a0dec7510c8e03944968645037a25be4b382df1205191e3a88647037a289c4b0c2e7120524b65178a2712da111622289a4921b0e741d086bf0d8228523e4d449111e3f3c4c941bd8f9214fc22281bc8f930df420881c5103e34d450646478eae19145178a2703e611140b18b2a816b1d441be8411038a27d44fe8a0113f2277c2c48cf108ba14f438687c50b361b044498897113e230c323896101ca199405a441b9d6224fa208c979121a25bc486841b146227c422f81c5142215440f8859d1122228c42a8713073e0e8449880e514061e344b9841107ca28a462789af0f9250444968cf7147925ce072890d05ce28e431e89f1121a02bc49680a701ca0b9c51c8655083628c43c6845f038a28442a881f10b3a2244451839f074228f4a0889af189e0dbc9e1857b24fd24fe1cf83a10a7253ac29848bf838a0e741d08eb0883727c420d89191406071450888bf127e3bbc51485a5106524fe0e28a11117e2434013839b003224b405f80af0b4a51c245fc41b1232280c4868449004e0e6c00c839f24320f945148eef1df224b220dc0270736006451c841b13e224fc51e93b1125a243405f84611549106e0e28a110b9a276c73d88bf0d6228f420d8a291dde24b42b085a511c70e6c9198edb0292395245fc915083628a2419c39b073e51e220dc1c514220e6c1d089f10a8a141c2d28eaf143907164bc81c50c7a106c48682e71471106e2818983038a18f420d841d8a1a11fa20dc50d083a28bc483841b00420e6c00c839d073e275473d86011bf648f404683ad13fa24c402384368837143420d8a2f08ce275220dc41b13d51076419841d08ca115c47c441d91c6071420e89030f0e23e429f859b1126230c4b988be8d7b0cb435e4973838a14344b9883291c720cc0e2850d11c625ce269863d07360e7473d847f1bf654140a98d3312731b7c91348e38f0e20cca298893118622fe0e288330f0e14341cd839d074218f473d847f1bf60524272869928be18044c44833838a19fc4e488f70e1e223c42c841d13a21c9462d80e510660b844a0483391ee24c407289a3139627640638e928cff23dc22f89c88c9315e4272441d8ada107a0e2c1c5131d0e069b18978838b1734015818f0efe140c2868983130e25ec5848955126203944bf81f30896168c449887b27a625cc0e2832d066a26cc49c41c5926225fc1d680e503e61dfc22585a3111e2164449887b28c2071420e93d312e6287c2c68f23070222743248c31113620cc46188e3073a22fc60f928d0cfe0d9434e860312ea396449c82930672464a584cb0911dd3c8e1cf83a10e161c244ba8c4f1309287e1ce83a10d7e1b0450f495992b2313c4b34f1b8c9a50724cac33528e9106e22089910835207e1ce83a10d7e1b0440f47c5873a0e844ca944913ed1a6e1ce83a10f8919fe33f869b0dc5255e1ce83a112ae51244b24567873a0e8435f86c10acd285650a9449133533ce679889090231a0c4084f1585ce25e2778c9190c7d22be2288645115d3a4e1f293ac98d7313c2c048a787ca229a60ac0910c460a421c0c37b070203944aa4af983b61dea50fc9732892260a192c6cb06492046077834505f2204498a4a1782d20d5a4e3c58d0b1612524e2c1fb007202449ef477d88be07c49fa41378efa04da4e1cc5b11ed220e01c8882938300d42f08860937b0b8416b80e512b926ee1c48978937325241d68944936f191c322895f1262277a4b4c5e112d1268e4d18599136b24c423b49b3844e33949a982930611268e0f8878d1366168c44988c3108a26dc03a89b90caa3ee431e89b5147a17dc05a89a30672089c67282a504f926e616d863d12e126de16d863d13220e741d08971140a277432a8fb9147a26d42fb80b52722268ca248a1e936b19547dc8a3d13ba0e6c1ce8dfb0cee054c3b092791a660cc44d149b38882114c22f899113bd269e1bf838112ad269629f9526933b0e7c1d08af893230e741cf8910927f1c941114919873a0e7c3298473086d24562b4841e91eb16242c6858f1d2627f244cc93d189e252a429c39f0742269c62789d0903f2674a248a1690370f944fa47d592623bc23e2c8f1289224023a8c75114621e2c51c47518f0a1e1c5174567922a5124491447b873e0e84a0a853103ae1dac167441f873e0e84a7c441b88be11244fe418da13a036481240e581ca195423d40e5926226dc47a85cd005600641cf83a108f626d4224841b138203944d28c4f137a)))) (q (q (ReplayFast.packedGroup 6 0x62e3968411038a17341cd818b06f61ac42bd95771455062e0ab818b0c7a1cb420881c50b9a0e6c358857b2aee28d20c5c18b073a24c43968411038a173401085c307421e1c2cd888f06f61ac42bd93110a261aeca24823d134e162c498839b0446146444e92330d3e25c415e918086f718f40ab418b831625fa1a5c6c106621b8a0c5c3e51309055e0ab898882b7056c2ae818b125d088e1cd83a12455055e111815707421aec0e2839d06964c420abc4110f0a1cb4027839f07420df4111856708ba0dec2a8859b0a2a313c767899d1126224448b815711861c4c1c089bb28c623ca1c0c04f08221e14372860110a50dee027822307020df445f84110f0a0df4111804f0ace117439685490b36224c461897905ba0b9c1bd888f0b121c941c9839f074211ec37086e30bfa19942fc8389113a106490191f90a321a0431088e50b7910660e285cd073e0e842be8e41083247ec9028ed50a32259a23dc37d044625e416e82e7038a1c342be847b08311c3634c837d044607141ce83a10e9a1d84988469b8ed21d322b3c97905ce241a2a4c5510a8a288a23dced512a9106602788f287030dc44ba437d84460d2e4bc82dd05ce24541cd839f120623ac49888fd07ca111c23c921882c748c483f8409243d013e027872c81cb50449989362816b1cac46b88970701013e027834b082225e420c8986809f104405a804f069625f407289131dde058c1be897882c7157434f877f0e161afc360890d02c615221bec55d0d3e1dfca9988d3118654fc198899b0a0e1a6c4cc40e592fa0d2c2ae84110d3e17340e280b50d620e6c919847b01ca0e741d0944912fa0d2c2ae84110d3e1dfc385804f0b9a071405a86b106fa159c77789230b1a1c3444e864107360e741cf85a5086e4ca44904567873a0e84a2481c50a2511ee072834b0822013c2b38eef08f6207a072c30d12fa0d2c2ae84110d3e1dfc38585cd038a02d435880e50d7e24340b18ee90af615263a88549274d1d462e483e51de21f12072c97d06961574208869f0b9a071405a86b1073648cc1ce83a128920d2c208897d038a02d42bd8223123203944c2470d8efe2334a99897881cb157434f877f06fa1a6c4fb8f0d0eba19344408965119a54cc072469b8aba1c2c3ec854991022334395447b92f2106638581f31cd106f632386870fb1062e29d8e831cbd03761be87850ea1013e0e280b50822056c027818b0e160d9c0de89e713c2037463f8eb8837b062c05a8179038a013c2c1815b0b9a1ac42088027003206f4504841908f602fc1cf82232116246440d447b815e23fa20cc18b06ce10443bf81c5141a07b463e41bd873655da0c5c0b502f20714027858302b627cc515870d083206f40c54419838a284c515850708322772027c04f0e160d2e05a898e82b7056c2b1855f1425056e4f9856113c1013e1a5839f074211ec0ad8769009e14c223dc39f07421d7c2d3853082b70d2c23d9415009f05e42e681c5016a1ac42088027073600641ce839f017e013c111891902b623fc48788fd0d3e1694994415b816a088c48c85a5015e14ec0ad81c5016a10440de94630fae235c2a48a130efe3b7a2a4c39b280e28142249078809f14ec0ad85cd038a02d43588411073627cc4f088f90efe0d9c34f81e9009e169406f922888f70d2c2e681c5016a1ac4208839b039606f42a485af08f627cc4f085612aed11ee013801902f202fc2e681c50d6217241cd8c2d0f9202bc34d847b055241aa3e4c8ff11ee157c471469b92f20e6c05782db28e2258a2a4c39d03b20d2c2c985cd038a02d4358839b0a4e1dec2d28223257656f4a828dbd11ee26f44a0434b816a07141ce83a1083506f61b189788317056c05a8411038a03740c58a0d146a241c2af877f0d3e35b20c5c15b0f0e07b45408c7d121d037620881c513d627cc4f081ed26f502d605a83a11d9e244c4be8411037a25e41b180b5133a055c48a8987150223ba05ac0b50d36062c1a587c901ba07144f08549073a0e844e4850713ca120c1d685a5248103763e484150696062c05a81c513c2247c2bb80dd08f11f261a580b513be24c448c895f13de0b7c47c434b83161a6c05a834b0f9211e4498854d038a169441088231a7623fa411c507083120864ec895d05be23da3e4c34b0d36062c05a8027003205e405f8919038a0e6c1d0897906c61f24283882111fa27dc057848320f520862a683e50b4a0aea3e4c54d02c627d49de88fe86971a6c0e2834b0a8a26021a5c72d069625e2396c1c513010d2e34d80b5069615dc28384191d0e24c44ae82db11ed106620881c507360e84419922b090627dc48c92391cf61804918434b83161a6c05a839b0742141c49184830b4a48aa15dc39b073e48720c5c0b50f264f2c0c582bb0c7a27ba15dc18b0a7602d434d870d0b160df420881c5073a0e7c1d082bb126203943c4863d1402141c1f28f0d143648e442486bf246e492420c889e8577062c15d863d12d90aee0c5853b016a4ec434d837d08220aec49585671232248432681bd0eb90aee396853b016a1a6c208897906c6256c48c8507057627dca938443139d0aee3c481630e1a162c1be86bf119622244248823113e0aec1a5472d8316071431e8a0e837b1e244bc418b8a761a6c20881c5073a0e7c3c2818b037a1cb43208645086e27d20dec411038a) (ReplayFast.packedGroup 6 0x171430b44ef8f4e3b72276c977004a0b6c476445382d615bc9d1445182d607d4a15421f8a1a160a012c953004a087c22884ef08a613b4484421f91da25dc01289530a320b9c3c6821f09de13b42a4836106ca0d8c51d8929154651a477689ed0c8233dc7848a248a9351a43b89425133e4ac41988a370a12275c7608a188a33254c1738209040a081ca3492f705961dacaad89ac89df087c102820725ee27fa012c02512a613b4516890505ce26fa276c205040e4bda228c02512a6087c2768451120913b60128953043e11a422a89fa88a3114447d421f81a6197c10f447b8d0e232a0dec6c303790096103820512a60b2ca3481cf0ec64bdca099423004a15cc122402592a60814a09820725ee51a43b182cb039e508c0128569048900964a982052826081c97b94690ec60b2c0e7847b284600942c18203040e1d2c15a447b88f24ec4122442188ba20d220fc7150e99106e399874f0e6110662f48273267910462798f9e87d71ba4379877a87bf19bc33a95a687433e7c2f788e0873f19543fe439d911a00eca64439b8d8e17d21c9c50f0af50e3e0e781d7017a06c21c0c7950e0219da1bec25322350dee00c871b0e3e466a1a3c65302210c7e1b38c92862741b48fe818321b90af60f6855908be02bc94a41bb918e29a20bec5390a661c542c2415799960da459f4121830216d2027cd311b9e2ae4531402b9a5237546ef40279fde0f5c8f7401992f2006417388ee80430f5c8e3401992f20484015839d073625ec02780190c2237ec01380210b86144419f89b52a9100ae4bd8027009e268448585090a22286c5178ec10056256a090c989009e14440a9897b0032055c1cd839d0c2234cc4da88ef05b6255203dd3c303ae233a00cc07b02fa25e409088f70032008404681bb057a11da0bec17d05c225e20ddc157009e0e6c1ce8dfb0e023f9a0bec027127623a44a0804f0a120af44a4894d12f23b04090894480f7009c02785090a22143c03d894f127625244a3817d1299062e32693e082fb0494361858d06fe25040ab839f074223a476081f10316251449380c103ae250c2a8859d1126223c448887b10321ea445186470626252c6278539133a24f43828951068e1e04397407b809e143c01080270b8608ec03d817d009e0e6c00c83a10df21c040a582191fd901ee4e6807b11fd05f61258157073645ba090c931124900ae4988a00804f0dec4bd8121009e35bc01393670caa143c365833d26ca086c0ab85cd00560e6c1d0830902fa29cc4c04121809e0cf40a48d6f004e4d9c498839d0742512400c8219024105f602785cd0dea05f46fa86b68243055c1cd839d238e3f9c89382571371009e027850f26ca0cf436586110576009c0a48121054a0a1a013c04f2b0a270c1ce804f067a1b2c09589792b0a14441d09449188a07cc3c680272afe553c0e7892712fe255478d8982804f055c1ce839b009e184419e8d3308821b2c9b28d6f12f21444ac28c450f1a06ec44888a325620d840f9821b057605f434c850f0f2a0e141438075029e009c15a837d014e18f4337817908ee1dec47389270e0a14ec06092950e56243a013c04f0d960e1401080270b920a7c1aa831f27321dea1bec027003202fc15a41218b9a00ac00c81212a221fe435b437b809e4d9419e839d074251242e6802b073e143c1bd9239189e0c221bdc15707360e848e643498d86191a0e2c51108fd055e4bc837b12f607140ab893111ea0e3c1c6832d009e26ec1cf83a105c2251428485110a1e113c06389b9129225344a3887d1d82168c49d888f0d962164210875b0eae13c427681c109060d2444c437b809e25ec0e2815712620e3c1c688e911fa1424288826304c2240448383ad0faa0f7a0e2c1c5057b144402741c582ae24c41c7838d12f6013c0e28d73057a3c5450085092b0a0dea15ec93112f635cc02788fd120e242c284958528b2240415e88f0838b055c49881c5009d055e1c7838d009e26ec93a815711d614442878c4512c6062c1cf83a112be18f42a8897101ca3d5c4ac4157a4ea0e3c1c6804f137625ec16d85090a22143c480890711fe3c6c47e899111f2110431e8551121e03947ab815686f72684517938b14350af64c693d285771e54308870284471dac3a641c58caa11dc7dc418b88ca19fa0adc781270d055e1cf83a11206313c479404f809e25f205ac4ef03824d72027c04f073e0e840ab80b5088226440ad8515189e26a4221885282b71cb40ab80b50b9a07141bd86b108822644208815b07360e7c910869f140a110c4ee415b86f607143968157016a1734358815b0316088c2c184411322013c208839b073a0e7c1d0840706fa1a7c8409329056206a44fc82ab227e25e487883eb07d223f48ce82e129c25192111c441004e0e6c00c839f2636332405f907c831702d40ab8441132255ca05ac72d038a0af411182bd03161cb40278411038a0e7c1d0837b057615ec627893f135626c438287870d3e02d215ec18b057a0e6c1cf83810b4a48721c0c39b073e48620c5c72d009e10440e285cd073e0e840c582bd0726313c48a86b1070226c21c9c18b057a055c48c872d082207142e6837b0d620df41c0c69f073633b21beca2b07ca281215ec1570e5a071429d855f1239062e39681c50316088e29d8549083e056a0c5c37b0742062c0e2839d0835)) (q (ReplayFast.packedGroup 6 0x236e02f95b6912b017c6c3485980be55d2423c05f10b1207602f95668f93017cadc47a780be569a3bdc05f2af51dde02f91968ee7017c9c7476d80be3aea3b2c05f1d551bb602f8df48dcf017c37646a380be500a2cbc05f2885165602f8c9080c7017c031459380be4ada2c8c05f267113be02f88da89bf017c3e444cd80be1e9a265c05f0dcd12b602f92ba8897017c96a40f180be03c21f2c05f0ef5079e02f81e6874b0cb4764433786ea05ac2b8898a849f017cadc84ac83c3017c03783cc83b750fc48441d380ca09cc9d9405f83a6017c0ed8d0b0749074e0f081d30b2e325c2c98c9d07ca32520f0cfb51e3d074e02f8e891e3224b40e98f4100ea165c0a98f01049e17dc0f083ad066e0f8442388951946321219bc05f1d123c640a981e1075a24b42cb8465151d07860e98f411e02093c02f8e891e320784496424f8eca1dcc76884cc83c3165c2ca8cb90896017c03a85f707c2211c44a8ca31911074e0ed94c50749017e0e9805f065a4d1c94e8e0883a7017c19681db074a07840e9824f09aa0552127c4cb00be093c12d8035065a16442ca85130db24d1c94e8f410bae08443f488a1103a0cdc186824f0bae017c196934703b60e942c885930af615f439281130d4619e4183890a8997132c08281db074a137c3a286f52615132e02f832d268d093e02f832d03c2074c49e89291cba4a7474e405f9252017c49d8e9d124e093c71584cb020a245a02fc93b00be548c493814b1cd9017e3bb803503f6093c0ed83a50b26165c0828faf122e38fc78f8397012224c426984bf1e823cb42eb80eb0eda133402f84ee8edb165c2c98faf1e3e0e5c3b68f1900ae2712498c24f020a24c248bc1db1cfa0e923bbc24f03b60e943bb81051cfa38223bbc93b029637da127c24f03b60e94a8595091e4d093e22087770eca16442cb824f0cee35ca127c44103b60e94a8589290eda382474e8f1900ae245c071824e927f1f943d08f7c9277074c0f0893b127b04140aa493b9cca4a74780492992520ac470485930b2e38fc06c8faf152a2a3c78f83e5151924c60ed8fad074924be2e086b4925b16442ca8597197a0eb4666492b974632041708a8a9253076c9ea83a4924f076c1d284d10b221654380851289bf076c1d284df1975192e138864a924b134c35b43bf906e219c1df4923806a096c5754921861e294a48fc5e90c2d2476a818402922f245c7934919807251ea48bc3d51c1124562eb9114921b143c1a0490b8cf219ec33e933b1ded11d657885531609076e23a859103b632ba481c90303612416573854115bd076e2c98475121a2414485853b03a6076c08d81b306c216442cb891508da4ac248ac4751905244e5fc854117e5243e00d808c921711d42c9890b121b32b429e8ca892170cb423a81e10b22074c2cb811b02aa5424744846d1e9216542cb8cab194e0eb464a49098a862ddc2a08b6e8a87150c2ad8d9a920f216c65a490588ea16442c98e3892074e1427244759f6a240c2c88597120a1014a8d8fb5120a240c2c8859708ea102420289089207240c3bb87652a1219da02fc05500ae017a481c90b0b2e164c48383fb12063924339840b1eb5242e20484050b22165c48584771e4d242e2c88597270a11dc7254907aa12241c20284091e4e24269c28e4a920f18a4482d5091eb6102c7248903a70a3c7a362c6c70d8a20ca480c3830b221e4c38b883e91ff148c6f548fd8b0e183441946c38d86525247dc365255d23e62ab883491ef0b6c1708b9691eb0334068811491e74b44627485ba4ce32bc2a58cd28e1b216c38644a383b20744251406f80de3892478c1750e42515c254835a91df05d495448ed914e06c2475c1f5269206ba474c0d1005911462b78450885f18a42f392970022004c1e683cf080210bc462871d25761dec309878f1d6d239e13b92f2821b175c12e8f811dae083a000c00100160432472c0eb09250d461a8837691c730646408c8518be2bbc644489d8e12150444e888f02b5237e3b887630e05235e0fd936e91a70dd40db483f8bd655e223dc5e100ba0ae41e0883f07e50d2623d83488033006461b48d180323762467c019282d233600c8a7e91970064596437980320de2463c0192b391c7600c871c918b00646c14173803205ca074c01901d1161e00c8586917f00649af48a78032330244cc0192751222600c959a90fb0064acf48598032555a429c01927ad212600c919a90670064ae3483180322d2232bc0190cad208e00c8e44904300647fd481f80323f7a40dc01927cd045600c81148cb3006432c4819803250d23ecc01911a11f5e00c93708c9f006432747d58032237a3e4c01920151f1600c88c48f4f006497d478d80324bba3aec01925c506e600c81b88e230064388475b80324a423abc019251d1d4600c9292805b006401645d1803217423a7c369273a334420d47338cfa51ea398cdff1f991cb63b586768e27076457c40e58f0603922dec1ed0b791c362a588a68dc30dc49fc4687834e2e3233fc7851ab5199606792628c9b01d470145b58b9e16d2323c0d11a210ede01c83b68c431754aea421d89ae0e8a0b7c5910439021e0b780868bfb00a479245f980523aa22f7c0291ec917360148f6c8b9300a47a345c380320adc01293688b7b1e0463e45b58d9e3f122b3cecb2279152623993b08a33) (q (ReplayFast.packedGroup 6 0x4ac45d04d45991a319c0c78fa1168934ee6bd8c8c9a6b157c2b18dc88f0707ac1c8c783072134c638e8696934b0a6c4d2835a9a53149c2c0431f863e31ba0aec15d02af055c6434d118f922602660c55719810286050829e9a1748cc9b0894a8aab1664a1e855499e32ce464083691949335609b8d4496ef165c25545559416154c2aa8b7699a3155c2ac8b5c99831e0499f952c8b431e0467985a08faf1e443eb871111090bce15c82f293df27bc1f24cbd86ce16f265dd3f7060532b664b8fbd0496444a651c6890205327632a8d42992f090412b82551fa13246102876913b613ba4b8cb97131525be4b78970945f28bc7ec82411f9531fe8ca91f722ea44cc9008afd21b931f61a78894943705ac50d4c5b8a4215ea622c369256130de19a818e87a70f4c8074a1b83b21c4c0b48a1a986b004c3f84be587aa44e25f1d457095228725f0c21b046e16460d38590978320fc5044bb797822edc5f28be306922f82613d225263641f260fc3d71f8d25e60ec8978982344d47fa825f240d2c8629f855916412c9e2ab8b2697e30d740b6896706b114de3908536979700b4a7a8086978f4104899840b22692e5e0b98db6971b008ca7a482b9056410a5c5c78126b52dbe205840520ed2d269368e0e96472ccc5fa8bff0abe2c8a599cb331636154458f4b338aaa2fc2596cc070a9a2c8a595c7a70d612c9e2b18b228da31b442fa45378a6e14e425f9332962b19548c44b0f90fa0dea584c5092af92be601a943895ef2c9c58a8331162d2bc68e58fe707b24742567c5c10d612ae61ec8fc2956f0f4c1ea8fcc954b00cc5c54aa3870a17444ed86a32a95062e5d58b9d17122ebc0c58ba69527006c11a499b80be266c0f3406f80de063c19a8da894ff01cc4534a7d9672156464f4a758d462122534c9db064d29964ed93cc94c333b49d590e8947b44dc1ea921721ca12d49084a31829228c251dc6270e450c6e0ee831b05a128e601e808c946f12dc8004a35a692553c51349ed8f4e27b2518c14b04f928be12b824b223928b654985808e172f1c3858c0e945720641af4a29813610fa513c5e90eed1c7e38d871f06f127c61c183e50897112c4f84815902a5212512c71b06bd288e8e58a1f8dbe48a250ec7212659286e49d87228acf159c8a14a1987be1ada50ac6df1d99284e3d386b2942354dc1404a0fa57e3e7a506c7c926651cb63af872c9413017c1e74a058f4e1ad2501c06d046928062c8877693ff276c1f249fd80d208ea45fc01b117d27ee2c28581097e313a36acbc917da1b545f349f997924ac45f349f78b2208ea0f4c1ed03d2299a4fad07520fe0f5c7c949f3961e2b3a4f8c71b0ba122fe00888be93df221436885d0857b156c59d41c383860af21bfc3d72422485c258921282bb321c6658cc511f232a2063cc5f190a063c59b8c8919160dfc063815c88eb11d429e854115ed27b63e484e493d716fc4ec49e98e3a55424f3c7c913cb165c99949e1a39e12dc8e949df907e0f324eed0ef1f560f5c87249db8da61b3c2e846318c620f924ecc5c70dad1bbe31386ee93af18ac2e849d59282040a37fc73b0e860f92377c6ef0dfe0f924e8d1e91fde0f548f249cf813a03524e4c9c91fee273c7f949c9939247d41ea91fe939327244e7c3d307b23fc24e6c87d0e05272e09d814503cd009e01391e493930f5c8f9486590ca369a4dfc9bf20d9270e05194f4937f037c06c8ff2937b086c0d386a3064224ec2e8417d82fa15f24ddcc2723d122fe00e88be9373075c0e781b2936f13e41f249b58ed21d7c38149b3834606640f349b18dda4b4c2bd49af80ce49cc6f949ad80ce140c1e549ab8a063e7a4d4c0eb09b9269e0fa886c8833106413993650c31269618085d0934700f40e78cd70b852686309899f90fa13324cec73d0f4d26462768990933713ec1e54999867252ba4cbc317295d264eaa68822932320641ae498f8b2208f24c6c7950e2e21f41f284ad0ca222224c5c14f027e079a4c4c8a703cd261e07a802c88071c7420149858662063a1f3c3e728c9260e0b9853493031c74298497f824e040a4bec2d705c230624bdca7d05aa2afa4bcc76f0a6d25de2eb8f4492e725d42d9897292eb037c01c9379016525ce06f80911ee602ce01c80b292e344a4120917092df092412a911892db29841d68a6492d729d455982d514b9000e01b8df10005259e351830692cb23846b785e50c31100e31884028a5b14b438949638e3a14da1bdc38306f60f924b0d159030641120b8c17102da00b24afc6530bc525460228139028620744a880bf0322018a097c12f020525762318ca292b7073c9ed4959870a04ac0f34957870e04b40fa884710da055404588a692ab3fe406d9200853b0a740b893b892a7095c12c902692a313b440e8045103602fa4a7c69f0ac2106a036c06d00d2079a4a6c03703064ae2407c5ed101e12824a5d0ed21d612c48784949894252bc19d92be928f02840f3494587fe0ff431885348f8b1f1431f494382ea0d741ad80f32a72313a037cb9d031e0cc45d0405f80be01ba41fc05f107d10be02f842e87bf017c1ef43eb80be0faa4a0c05f27f524f602f8de29277017c5e5493180be30d2255c05f095524b602f8ab69253017c608492780be2cca48bc05f254d242e02f94ec8617017c185468580be1a12484c05f19a9) (ReplayFast.packedGroup 6 0x3db45548d6d1b7a18f47b28991166a046c7b4860d09da198c8e186710c720a944198f2728362abc2838ed31e9e0bca557c6b909da144c55788c513d215ec23a8d9b116e478a59acd6d1b7a18f47b28f691eda18347b982af2b3218f427689bf166a0e0c40c8671054a2fc24c8cd6d1eca3da47b6860d13220abc4754991a69218f47b982af2b3218f44df8b35054a26427b9caa91e2a0abc8e14f7180be079c0f080cd005926fe4df80df01c63e4259ac389063f0c7c59a4d6d9ada3da40374d6d9eda3d94554863d055e4bcc4758f151ada29527b6c2b11ecb325c13e8f6900de3d945548a549ed313b447086cf0bca20ca7b2c27d192e3d7e15592f71bc13d6e4ed88e091eb23d44ad4f5783ae10f27a8c0bd01763b463ab8d12928f02744a34c61831e31841988c8097cb16547684adf97ca3f0256ec0f511292a9636f85d315492ab61e483cb0b7e536a550cae715b62ab45508add037a2b7a7a7c497079e006c06887f125493d2627a893098872b1c68a82db18853d1e2698b2a99e7109c0f34a5981a20f3a0adc78119e6056a319ca6d14b60d9452c435586aa18ca7a0cd790af53cc63ca84ed06f6225261cc62d25b504d609a8c38945302545144abf85564bdc4b54aaf955e2afa656c2b1195923ee06c8fe681b74d34142872d01b62aa46cd828f14ce14ec3148c031e620abc31e82a514da0d7452d88fb14b13cf65338a3f14da32f452c4e5d814a397279bca5b2562299a6f2ca5b14ce37945364c3981a230e278ad53d15110bce78a82f293c327848644021a3a200847f34f3588b6115c5334f318486198c8e891270baa3cc4a6c821081b7472c06d8a5e87f30fe40164bc397ea2fe458d8cbd1785036e82f80db1fcd3cc63f287a10c0e177c8b74f2f813e079a796d4371f464eba794c4d50b093c9e27689f10ed250da792c6ad0ba12e4605e80bb10a5207640e80be92d725ac5c84f238f9212926f9c6551be53c7e14d85d0849309241308fd497232e4452e4f1b84aa09847e34f198caa233a78acfe7049645ba786cc3717453c26a27849697d329745e482e717d118ce31987229e031d242c24a5794ae29aa61bcc3719013be69c493b29def3e3c833825f207d3bc629681e69ddf10f406893b2992f32b464b934095534c645544ee98eca174276fc9db06513b5632f8ed49db72f745f3ca5d08be2f9a76ac0d305a53b469f885d09afb17a46be4ecd87ca20fc36b4ecbaa964c9a3d7c7af00093b0607c83089b37366c8e5445d88c2117454b4ebb89a6161263ccc7906ca337a754cea9079d1e0e1b487829cfb51b46524c27896647aa557cb0b06ca2aba5b7cb6f1cfa309a75cc44708c22ba2758d02f080e436a757cc8316760da465a4eaba352294c8f54ea9a61220fa74ec73d0e6a27fa749d4f1087532460ea8c90834b06940cd81e69b6f53ac9124d7b82e614e20d0c1a1032e079a07cc0f91af5342e32885f49297342c4a584b71b6d3a2639a85910f193a1e40482e89d072e7c7418bae96ef195c21f46958d2a5122296c52d16ed180e30195549bd718b42004bf78f1e1c0a318cdeb21dd18b6316863097df2fbc5fb4e83976a32f45894e7da0f2102490c4cbf997e11842238a8e997f2a642248cbe99ff33fc31f48838572220a73dc4ed0999317621c84372866073c0ee8c5c88d332c45468469195d2fee941905e96d315645b4444388b2110c5fd4e6d9c9218fa734c78f139939963c7874c93ff0e144ff4e5fa3fa423c0c091049cbb374c7154b319c8a083257fcaff28650b6659882d905c646ba530ca61244612c49144e59aad6365c1f24e558ae206da725c52b09c9377e14b8dde9c9316fc30b4e45807200ec8184e4182d2028271fc06726a138aea788d791bd92cc65988b589c4b12644c04e098dd21bcc49d863e9c0707440d74dff8cae10f26fbc65905a137d602e88608e2f1c5c95e4df3a85a2082598d1af05aa2cc216cd1af05b22cba6f5d235096e48c26f1d3090b21377e11985d09b53276c4294d358ed22e4a651d13b2282102482146d38d9e1b4c4194c91839a06ba4b9c40712e525d6203897486f71e541bd4aa5896a2a92619c12b2abd234627688d081d313b4074484783ea211a085c25702152dbe2208b6e938b1d8464849938cda264a3e2c6270f89150e2ac854286971e241a548cfa8d2233a40fc4ed103d1f5627687d4853b032c14e466582521992043c719010d164610d8590872f0e5c4e248078f0a512a3f7c039100d042e01a810a824300ec090425384a61fba418c20910612f4e261949a972b45f48bd8407209d2e4e27688330c9e17d22deccb518e632bc2de8b3a96fb155469a8b7c88d711ac5c949a5871256ba0b6c16d134929e653c8bcf14c60b6c5ca496b92d60b5c1708c32921f004c4874bbf8d16328a5c7cbd3171e2efc6d48bcc9bb32f441d68bcc9bab34b42ad8b529b9f13b440d93f29b9329a4102832296df2dbc6134db7896648ba6d4c4432a4d2a8e7f48257225129d63ca82090cda29d2385c66d0ce217a455143918e160e4234ac69527ba4bc2429d54510a5111660c8c6f191632342228c849b4f318c4c28c8285e746448e382f322dd366e8e7840b20bd361e69a8b870aba2df24d2c4ed134a0d726c1cb9703cd35ee07e81e69adb3f94125916c96b71e543814b4d96b60ccc5a64d5b975e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0474e852c8ebb0b147e281f7070e13b423c8cdd2826034c15282ab052a08a461488b10eba3fee08c80509f8b3e4c1628e1b1f8a11e27fbc7d5278a2bca7e2ccdd28260a4c09b80271d73141c7cf4e1b870e13b431d879308f2504c32f80d30456207c388899d0e9a27bc2b488b0858b56a47c9847f1c360a9431582ab1bf613b45ec838705020b0c16292731f8a4a9270dccdd08fa376e7dd8dfa9b571e4c1c38df71252073c2d74af59d722bd42248daa9b4336842a68dda997b2a5c54e8a43197a2a1a479c8f30609374612582411f8d31766f68c5c9977088431f4c71830a061c81a46fd8e6a1cf442c46f78dee1bf43078f50950b004410c442198e210823d7cdd11bd9042e80c908f230e456402a810a81071ebc04142c99c3625041648cba81bb2a145478a8715322a3406e8a9483db290c0f68a9682631f540988af38b860b2a2d1cff715e507b60f685a29fef2c2c2a38b029f97099412c8fca9fe703cc15a4ff1a11e036480c46e38f0e1b8a7f7c5a5129514b61c381f90a1a1e4c288890b0682377418e82330a5a3ed27f6c50711613fa613282591f813f967d980d920713d9689b80d91ec92fa66588a8d05ce320a569c1b526460282172cca5192a158c59c42e397d20b9456982e315653f7e66e94f1140d111e564844715a53f66103822b058a267a7e8ce7d1bcb57048f84cef99aa26fc6f24cdb991a0b9c66d4cc7998e33bc6434fcfa9d6373c2c24fcd8436069c2e0944711b53f16114890b029601445cb4dd59dea3d2c23880c9087d328605d80bd0059108664a8ca11902327c53e8420888b11146414c7198e232041b18b38933326641404cd199a237527e1c9db1f09346621c843701a25302172c2e505c234627dec0d915153eee66e92730faa53ec1654d0982ae04dc684894a9f6b231c38886969f5b15e446941af83ae073c0d748b3859a1f5416587710ed6170c07a88b29f57170c1674fa1813e53d2360d3170d65037636080dc9f272a2c7c8cc8105ce328218fc4a1046a350c034843e826f04dc18f4bc5887e23a606688e88b7b2f142de4f8f80d210f27c6c11b11a52cb621e80cd0fe1088e3b1822296432c84596469b8ec21a6a7c2d3a506813dfe88f8fae9efb0f0c3684b8d894a4ccc5c6939a9eeb16444634cf3980633ca7b9c14b27e53db60438302833f067c0ca81e69c1b1ce43488e0c9ed317944944811902247a27afd21f080e41fa2efc5df10c118563b286149ea313b4388874c9e3f506c944875b8d2650da195c75b06553bf62eb85d524692c6e1818941060a03e4216954c8ac32c6c2b0855f17f12c6e594855d16353856652856116712e1691684b1246915162ae855f0a8a2e12661cfff096240122a0cccb0a82330a6c1c40923cd14f629e855319b1352663c8c8c9a133e8c55d835906ae1a449ee4cad90b6337a5bec16b0a65282e5be8a0a97d72aec7d192f0882721542094bc5996a2cec1b38c72957f1ab439a883f118d20468cc91ad243220449114aaf8ed21dc43ba89ee88d318a42138d8288bb11a422e8d48931b046c68948fb9f1a099c8254231846223ea4b5cd271a122dc247dc12b108e344a35bc81b1a2511ae2df85c12a1e299206dc63d01b506f65cf8b1306c62e8206dc0db037a0a1435b86530caa2c24337846a8d6f036c0de879509da18e44e6850f0d6e001c3d348eb9ea223aa235cdfb12d5092631b898c8487401490b83d72469036e06d81bd0c2213b4124846b1bc2090c97b446b91f6036c0de86110f2a19b427682490c72143c5d18b0f0ce6144431e8bc30b0a11aa47dc0db037a18441248f5e88d73cd42358e1514da18ce83c80d91ff911ae58f8a6317fe30149e78bc484874aac14a895b019e206a06dc1bd0f2a13b412182850c7a18e443e850f0a222abc06d84410cde11dc9a6941312d611ac010905f08464a0c47d89b10c663cda06dcaaf037a090c2888af101b52abe0de84ed048618e42878795139a18f41428abf15e2001c50c45398e3a14e2121c1bd0f2a35bc276860b0ce619b4288863d0c7221f458782431dfa2aa41f285090a1e1c742bd8d9b1541090e0de86730a22184465682ab25ee25ac2358f35239506f60de828517d62abc0de82851e3e044c08c821904863c646f04a7194e2063a78fc4ed155e06f4142895b1ea23c7c475853b06c24d345d092af175e4aac2d28af112d53d9681890b321012d360898119032a170c4e54aaf8c7a2aba57bcb4d15ed3c9e601879697d73c9c0374bdd962e02bc52d4aaf837a0a14793806f17ba06f41428aaf269a2bc482f802117d6141c23985a507962ab4abe8011003a4a0c467846a97d723ec6f24bdd837a3c9c1428beb17b93c9e27686d311c12f760de8285155e4d345ee8b1914ba02bc82f4b5194be3cd42328bf4969b2d3419a832f16a13a062aa8e811b412abe0de82ab050a0ac497b8aae837b19cc0de4f1f83ea4d247a881b09adb20bc6314c67831e32341988c6698cb063c643833118c9325e09688da97cb165478f8be4966b02744e54aaf992e37824c8cfef01b241aa179c1f92a9d06f67b28d6d0c1a3db47b48dbd13222cd417982af03ea566431e811b09da26fc1c486710c720a944198f2728362abc2838ed3190e317c6498c8918de06f46454aaf8d7213b428988c513d215ec0da928116de320a179cf65055e) (ReplayFast.packedGroup 6 0x14fc66c4a6f953e32322a1cb2714de2ca20edc54303b62dc45c3854b17052b8696f8ff28617086c0d386750cde38341854905920a2c0c7538ae0920b2c144824ea78a962c2a749c5570ac62d122fac3e50bea1c726f0cc83106a32ba537c559181d25f64be8de085ab295454482d514dd39e673c8c829a63036481a4a2d8b0228b46984c6b98d63fc2582c5570a7e2c1273cc2db183938267048ff49cbf26f45324e398226137a70cc94b01c930ae61582db1925383611789bc9c13036483840e581ca154e2a98cc519be157465745539c1232a42a98cb49c1315442ab8cca81cb039466249cf8586273a54ac87d16b52a3e5378a95150e549c547424f87063e8c1ab81d7049d2e165c292309bff18ec4cf4df7813e37fa6f6cb9f176a0d945d04c718e8a33fa56fc7b529cd0bee17d8c708a8f38247a145418d5a1cd439e8f748a7b150429e8cdf0a8e334a43cd23b2032456443c9258946b18ec3a089cc81cb332c63a80e5190d074e0e98a3490072b7c89e45438a86200a6d0c5791f19352e0798f2c9a8313b46fb4c0d8ebe303269dc069201531f632d8f7c930f189c70648cd89da2332104c209130d275e10389d69797173c5e54a058ec2281244ec58b11392c3e3ca8b0e946b38b451a49bd841226f24a1c7211285231e27688c6981b1dac63e4bbb981a2eea29bc1750a6d09261c182488a8315046624d25903250da688cc73030e06148164cc3914e06d208fc11f022e00b2189c3131cbd31ce86391c503064172635c0e301be3e622b4ce931da9107e3c98569083d2d766dc8f2f0fe12d5619c954e969b089c6744a7fa4fe4a1453f81b4968f1704367954a9687170c5a0c659059d137e10d81a709bd2c861c38b4c958b45dc70c4ab1996a320c1b28c72955f1d845574a9f83e22a22511c1f12a5d1e1651192268cd7330c80043358f0a19aa199c33506662a7a508c0f90605200eab88da086c72b144018ab106c629424bccf95051a405a4aacd2516a523be6a08b5516b9201e94e8fac8e2f078c3bc92a48def0f5c91d46ef8b8225e4688431f863e38e219dc95520e50c7e29f85591685079695284390cb60f3a015c2c500560c7c15780c703ca06ec19d8f4b1d7a4a5c3808a1083cb0e1c01580c70c7e0324377402b818e0b141d1850b2b52117423f82c5252e005400980c709da18ec43e83a31d7a0c7c39d874b06e20dd43c782a9055e3ffc15b8cdd0d0a53d42e881e51c4a1c04260901b1f6a0c0c19d8b21005510866358376863f0c7c21082c4863f0b14a589385063e0b14063878f1ea23af494b80130e2e2f6437b822b05010c7e7c482c483db0b9c6a540c7818e2f620e4d28b140e0c7a063c0c7058a07b475b862903920abc3a1873b1d7a4a5c1d1828100262164a59840083db031c7ff82c503da072415788070c7e3af41108280900f0aa415787430e961cec9e58ebd08ba0a0442c81a71ed639e47538ee515fa3d620e4c2c50392108631f862b29624e1415a41c9858a4e140f680c71ffe0b14a588ebd252e0e8c14080131f5a14343099591039211742f2892902160c4c5218b4705ce2cda0f6c2c501bb10741d140c7858a4e1410d81a704d20ce463b92970022004c0638eb70c5253d4200850d0e2a11fc06e82a90e8633744c740dd8ada0ad44778ded135650ca063c2c5252e00540088c77270a09bc19c8fff09da0cb40f682a9083a403c0638f4b1dea08f440f94df03ae28ac268838f06ed031e1b084ed0c763eb4286874306e21d2c39d845d0b2217440c78be90a06389406e842119b64ac406344219486156454b41ed858a09c463b938504d209bc7ff832d056a18ac31f8fad0a1a11fc8079273031e56a499a845d08fe0a4c210850313922d04ab68d3b0d7e1804403958b03d9403e134827104de0ce421d8999201d346621d84a11a31413e47486572549403e21b843900d2558a6a0c54d0ac63502638d27b00592d562a58b54829b1e4c388814c862731c41894c7787460b120f2d24b22b2468492d81e5220903767f880dc968331dc5a08c88869331bc6458c5f06923222805c2c3046940269e283768b4708a4410447588ea168a7ffd29d05893f0e11180c89dfb3f0c1a0435186a20722778c5ab0f353ae625b90d69c373bf48a285d3228513d627b84f51de137d601c8df49c270b3416882ab035d36ae474843c9a57397415a4c41908a0f72614c383060514e60b9853896e70a54579435186ee0e0c1a84abfa9560ad255ac5eb29452a0ea4f820e8e2f1c5c3a642c582a60b124b5c5d51ec1257639e8abe8ebb3eeca5742c58eba1c043ae82c50442184cac885e5000e1bfc31f475d9f260b14154875d1bf61e2e7dd95a886a3079c1a883e48ebb0b14154847919ba56a2162c2c50e021d7465d82c48ebb0b143ae91a30f161c048d1827109da184cac885c10bca36acad4478bab520b141388f930eba0cb43809413070e384c31d85f70c2656442f385e50dc20b3416889292b662744155927f16de2dcc695896b0f16201ca29895d15691d7616291a3058a1c043ae82c5044230b23aec47f1c3656a2296cc4115050b16ad482c50a5a3e4c7ff8dfa8a5b509c7c982c50eba14b48059009055630a423c94131d723f7a805c293284d402609b80271fff141c7e2d559019e034c1e5452d89da11e466e94130cbe034c14985110c76)) (q (ReplayFast.packedGroup 6 0x179c98840fb82264032062c5190c7a0dd427681170c7603ec3a2873d0e6a11fc22e873f18c60764309959110b217943428e9d0e2607441c181a71e0a06cca888ef3061e03120ecc6ab06f103ee07d80bd03b2046446941d983b2146407d8217017a15e41d18ffa83b3146407d8217017a045c31e83750c7617dc2768ebd007e09ec0db8e5503b21ce43a08765058e268207dc34906ea14643078d7909da18ec43e863d022e4a5c63180fb0b2624a43c7917f0bee178c163d5a9047e11fc22e91e90a76197c15a8faf0c5e0b1c13e89af0e220e2414782dd19611c465378c85191e22bc64645e384da0a94ad482cb116606ba2c9c3872b510d2607d863d0a325644a8686130bca56a41ba8387103e24a493f40fb8c7a0aac07d86132b2217a416695a881f70aac3fc8375022e18f422e929718c611fc15880bb0c761464276878f0c1e0de443e917f0e2235e42da92db0a7615e40cc81a9034624bcad48cc723960d2411482c90b2600b407d8fb4869331fc28483890691146631e85190556178c48f82cd03751466403873f0c7a0dd448f9375000e14640fa8119029229fa3e9cc8d18de29bc64587d31911201e1ba81d9036e18f428c41d983b2380a39fc80707451cde39f87370f4e3ba2403d385100d119656d84651b11257613b8f6a8aef2bbc64a42d385a6281a2a4c4f91781151e79189d4846f14341d14117a762045c31e8478822f08dc08b93b10b5a1e4c2bb854909da0dd40db934303664e140eb81d90556318c31d80bd056233744538a050a8e25743568b768a8f1cd4276854710b2288421f86570cb61a2c6e49581037528860388429078a3b7c3d38e78940b3f0c6d049b7940e3b5432f89b71f3d08de08b93b10b5a15dc314928106ea06ca08bc117276218a494085ad0aee08dc7768375036908de08b93b10c524a042d687930aee08dc2e08375036a3d4451094aa846f4ec408b842509da18a4940929d0a1a16b43c9857706ea06d4a558ecf0e2a4cdc00389ee822f1e4c9d8857706ea13b411b8045017618f423c8a05022e136c08f88e9044636867a883c7087d28161ba84ed046e052c50282ab0c7a4ec423c8cdd056214443c985771b421dbc3a68f2d04fe06ea6d0c191008a044c47489ca940b38e411bc3750aee4ec42d681b502ca059c93f8511029613b431e8da10232052440d8479140a392c21f8a070446011c11b4a058c7a4ec41ba84791b4215dc2d681b503b213b43c98a7f078e10a47a88711140929fe2768a7e9fd3175ca4f8210827304e44234b2b8e8a2caa7e0c7910e6a18dc336899d1dd13e66020827928893e3e10d81a7040a13326fac27328252a0e2eb8a8285bb47748ea9171225241842eb82dd0bc237d260ec5e100ba30727c6c039242a02c20b6c62b0552081c40c816c9efb10dc21e81dd16b93dd61bb8583189e03cc50e4f6b84da09e406d4f5fa6fa184a743c0390421375e01a945a966b04640898207005a229c59a4d4d9f8a281a655d4af1f1e08f222acd57158e11546a64c7d802a00740464c638c7a0b1206ac06101a9311e27986d09887310c4778c63188e0b6c56b40838066020a1cec9dd073a5132500ca07087e075c0e781dd05ea2802555c1d712f92a4e7ef8a93080127ce63e871c92ab407c1468f9891df23bc4aa466b95922aac5598ad713e62b1a1bfc66b06fe2e12653cf9921360f5c842408181024cbca71498f8ec2375a18ec3e5063a263a631c5630a962d9260ed00705723a1c3f94aef98c6329c6558aef18392dee2a58dc316f517ae2f592b487a73d7c1ec83d29ebf491c1ea90269eb3407492e83d7247d3d0e1eb90829cdb0e8c27f901293cb13dc4f243558d460d541f24e498dea54325a4c6f51e5924be0538b488a33186c724851925f239b443e8928846f13b435c892f153e08da7a0c3731e8137466e8955293071d7c4c14f2f907e0f3a796d50d0d693c6eaa7934914053b960378ecd9f420a3a760c69f1769151e37986e912761e342a3865b0e6a0faa297c4250a5d3a9e21f852f814614bc3894a358e8a28d2749c21d058939ee2508dfa9cf31cd439e8ecc9ccb1cfc39b87129cbf53749594e4b840a01c40164a05940a0f926d7c6611cf5247648e83068a5f14bc2004d7989da1c4473246958d2a4afa27ecaaf09f931a67e28fde968b0a147cf80268a4b53c42928e4a857b0af47498b44857b32d415e8cae930b26146344cd9a90e3f144cc44979f3e125c140491daa9a251236acd330da90b4e7cf82d31daa55f2295c0ff014614ac48e4c5782360c142688e6e860b13640aa42d9925a0b640d981d91d810b660cb8959060909d616c82750ab2315a5a2cb4b0ab2337a18fc31f1689062e0c58ba2968b2d14669854d195d104e209889093d7059c94089eb1bd525f60ee810311d10b564be82d4995b4b4c18c8d789853445c7e082411fa92e1e7f4946a92cf089ca0949459852259a299c9450a650df61be8fc887a30f4433b4a1b8e3a27ba36bc6d714352e0e73c8a8c96e33d7c9134ae7a61208f242dc85b19592a8e2c4858d0b1e36ba540ce5f1eb5294678d8aa28387070c5404a4d974201bc9578bae8ab7156c2ac8ae694972934525855714a12c1680e80d921252a7e39e87350c7629947ad868b1ee9241e2c8823c8eff0c7c5a2416d804605b414f472b8efe1caa42dc90710b6) (ReplayFast.packedGroup 6 0x1dc00287c710ce0704959807883832ed45d28a5508b607c414e859d112621ec35f84f10762003c03b8179095e00143e3889110aa24dc499848b00f21a7417a419d8b3a224c43d888f110202d42458709108a07040e384eb033a22741ed83e90bb61f8203dc077174a295422d850d175e07c414e859d112621ec03d84c306e648aa03dc0070a062eac287818f02f212bc00287cb0fd21f1c4069299023607d449a84e5246612044bb86c3186245045ce8969202a46048d883171cc208c478d4077974a14345d7829d02360eb408d8ba514aa116c286850f0a062ebc0c78bab0f0e1c3c35f889310f6230c03b8225065a054c33f86e5176217dc4ee83ab18621204324807a844b01dc5d28a5508b614345d7850f031e1c3c449887b0a062eac35f811b03ea089409f83b307560e849e88b9c87672e9452a845b21d211dc5d082db17120e1c0698a0719ba14940f34225823607d44c6954f1c5a4d2409184f10756277430d859301b501de5d28a5508b614345d7850f031e1c3c44988c310f621143c3829d0a062eac08d81f526261344856910f00ee434436f83e100ea4e1462b40778d7e0cb40a986e51f6617ec1eb8edd00ee4f4487a87e31f3e4a6411290b686e7003c08d8ba5053a0dcc1d6c4d3043a43b21b9c6990902003c2578ba514aa116c0f8829d0b3a224442a8893118605e449b8933000a03ac3e3886700f21abc767818f175a1e1c0ad849128be17ec2ff82f58fc20fa4206407982f2003c25780050f8e03ac5d28a55053a07c45da80790d0250641b08451175a056e245952a80f3219c249870902b5003e5d28a5508b607c414e859d1122228c42a889310ea21ec42281f5175201e40c78373090214245d58483090a2eb40b58ecf176a0eb417a800f0d324f441ee84bd173a01d4082833d2a9d0eb635084bd083653fc082836117310dce03c818f174a295422d81f1053a1674449887b06e60eb42848baa875b139c36184a926ca2e721b9cba51752295422d81f1053a167444988750976041425c869900f2063c43d88450b3214245d586c3173a04ac19e86cb1a2601d41d383e1244617dc5ad847e85eb01e40c78ba514aa116c0f8829d0b3a224c43d8845074614245d5800f27a20f6c5ce85f71ade0cf43658f9f16b60714907400f975201e40c785091756121c1d18bb50f022e9452a845b03e20a742ce889110aa224c42288970b32162449b893307560ecc1d683b109d22e9c17a80a9069602b43ce800f07c222943ef86050e0e198c321847f1e42227a1a5c0d914a90bd65d28a5508b6103c1f18161940e0b5203ccba51752295422d81f1053a16744498875108a166436c807907b60dcc1d581611d824d3c25c86bb1b19058636c863d0c3501e65d4860300f218f476040798db22e945d48a5508b607c414e859d112621d42cc81f5097212041d1800700f22eb40b58ecf0d7248a4919851308ee04b4436842708560bd4a744079974a295422d81f1053a16744498875175212e4240878710e603ac461884503ea05e449b8933090612245d5807907ba0eaca248ba106962e7203cc1050bfe17ec36c845b03e2167444788811126230c2cc807500ee01e47a68107065a1f1c37187e10f3a1d541f481610a390dce36c8ba514aa116c5d781f1053a16744478881112621d4422855107b60eac1b985132622512435d806f25890dce5d4848109723b042b88bad1576146c1b98b9e8aa32e9414e8551074648c22a8cba514aa0a743c394531126230c0bc84af0236140c8868bab000a517c3e587e912ee45949899230853b155c29f8551176a2eb45d4837508a101ee5d2845b126a356c16a83611bda195403d829d05263c3c9f692f719ba077406784770d6e192c33b48c9a7822322537cacb1a9e117c6b34a059f3e50cc65549d79e9e2cb47d7498fa96225724a4c2a91c25234e33884ed095a1d9443e86189167051409d881c900f09b448f47c5898a4cda3d7c61b26aa036a39bc5d7006a096c108408581c6234a001d1b5270a46d400188072246416c01c808522d6090475e8f89252e3f8c1d191bf00260154260840923721fc4a2b87af1896463a001d05b236a1cdc94e8f89074643148df84af0982060c8de80eb00051cde06c88b2810b02148da441985563eea042c0851d7a3f8c06c8736810b22cc20c91c1100e448c76e87eb0f8202144eb91b523724e1482d8f89016610248df40858832201c89191c11dba1fac3da82590109106620c8fe3140a416c40391230072095c3e287eb04191f16502905b08323f8c06c88072246095c3da87c5236e015c02c47c58f8246d4502905b08323f8c403912304ae081477d9273082a1f148dd8973085e46e23e2c0710bd246d41e79273140a416c20c8fe301b2201c8918efb062a4b7421591b9016610243398e330f8a46fc36489492b620f944c788d0883317a420c4a2180ca28e2502d3852369275e1eb83d9236a46dc18a91ba927f175412f8edd07ae24fa4eac5d5127e3d124d7c5d51ca124be3658bf691a70f5496648b39fc63af48da48af9f3e4afc3ae485984da2a149d9421984ee0862403d4b123691cde9c2905a8e23028c4c5468596260da45d045e393de3cba2c9c06d2b55146640c89d7137a0d7a1a4c6f509a61cdc358432987ca0fac5d981b885bb2e449428328858f1e3c7448e6883b3))) (q (q (ReplayFast.packedGroup 6 0x8fc339866d0c1a263c06f810710562cc43f388090b8e184433181d701420adc95587db05da0bacad08aa9071226fa050c1d7254a072c15a80a1158a27ec4a1821e820f13b4338867311fa19b43388115014a1d2c33985c70f921a8c08381d71806066c952837713f614347ba4107814a1d2c33681150ce21a8c3e486111e8e0aa427686730c1a3e244c780df03c608fc30684ed14560ddc0bc882b1c8a2cc43f587cd090e041c818840721cd041e7478106890f43a491488b92445078e15486a30e9628ac0f189d706ee091e2b593e283c71a8c3d387c90d9a22144f493af1b2e091c0098023019a4bb47b881a50b5228b206fc115014a263c7c4866d0ce619c424187c90f4e121c54681e301be44f20f1c7a7151a08fc3e4848716621fac06f90e92452488c25a86a30f9212240f190e889131f347478ec2890f40c48219081117241ea241c6730ce213b447e40f39cba38ac07982271409078e06f8a8c822b02947c48006814b0454011801b00260f74308860d0cda19cc33884ed131e4a5c31e863911fa208408f81e308da218c0668dab254a0f3ca4480a50d9a0ad44f88483070a07443b78377060623b49bf86968907028c388890b01b5078e27686710cda183430883dd022a006c31c80230026208408f867311fa18f494b898f01ca001c51889ed0aa5047ead08a81047904760eb81cf036104561ee860d0ce619c4276863d0c7223f408a811d1a36100408f846d01ca346c42d411f8cda19cc33884ed12221c5c9528f0909e60f143d381d7039e047c481411d8ce204544c7867309da23f431c866d0c7a0f74308860d0a260e8c46289f1023a191c40d81e30946286c3f841e389da23f44888717254a13cc35181d7071e25f208ec51309da04741e6881b0946325a08ec513023a052c518810b00e208a47e6411d8946122208ac63907ba184408a8513025a078a08ac98f0ce619c427688fd0c7219b431e83dd0c1a121c1a8811d03b6100424580e51e1211b43238114823b131438e84830a6a04740eb8aaf087a3e7c51844878c7219b4339867109da130494b8011090e1da43ba85e30916120c7ab8534891718e4339866d0c7a076c20080e5086e11b2243c6390ce619b431e867109da04740ed840101ca11b448885031e110d4600389ec822b13b408a41e3931e19cc336863d09da18342e883dd0c2219c428983a3118a27c424381e302920ddc09b89bf1979078e462848b03a2078c1a8448b8ba212263e487a71c31121e05393c71c1e1ae43e48e18890b0e8c00343dd8ce619c49e542f5a9e22afa08ec71d0e264b62085d2bf137a33a2072c0e50e0256840a99225270a52c408540e581ca3d9c08e8671127619b42768a8109da17a47ad40e59ece047425687050ce2476c336863d090a496c072806f0a1e0e8c91240e58c7a3d9c2768fb90c1a23f44c7959905ea27c43e49159279656ec07292531172319c88281f107ba2e2a08ed1db1ece19b433884ed0dd6179424393cb0912566431e8639106612144c788c50f92496c8ac851324a622e4882811d023605244598c6a891313b436944878bca1bac30c44858dea284a241c5c125b2270c712441b83ba0c9c4fe440f826e0a4cad443238ea213f2099c13306450f868e991cf096247321eec11b026d0eb61d6804512a20a1471c88b287b70a143ae802687670eb44a842c786ba0b1c38d928887632d640f68a46835306a426a94b924d50eb694e83ad05623a621d6c20b075a069c10d8387146206ea1d6c1a70436052494e83a18296036a1b9c14b034e086ca4543019d9e045c69e42f5831e31b41988c92858f0d5c65982fd053b1744124c22f1eb50896025951109c2333c03d942e838f3f0437e41c18f324e0a0cec1f509da0dbc71d9177017a1d5a0c5c18b181e152c5fa418b8a7e244a0adc00f1745048e0b48f1f06ad01ee0b4838309da1444284850f00f6052c08981191396170c474812303563d046a584a9189e15ec3c787f904922cd40348d6f1239048e28884ed00f6044c0b4838313960464474846d08ee170c2878e63029604ec0a4850903ea0dbc99184df127a35bc06d806b02b6048c3b5954d25120d6a0adc6fb1bf63b8a091c36f128a285c1518fd704fa062a05acfc5286501ee28785090a2205a40fa836f1c7606cc7a084a900f6352c627857b05561fe203dc4ed03ea0dbc8bb8e3b017a1d5c49685090a1e05a40d985111e8212a406988e9060202d403d95a8816b1dac32d8433118e53a203dc7950a1e144427686c5136101e62df8e9d26f901de163863e801f2e9452a845b001e2ebc08b850d176a2ea42ae85110d7256ec1d18cec801f003c05a8bb50af201e40bc84af00ee00143e587e9174a0a7403d9313098208748af897724c102d603c800f174a295422d81f1053a16744478881112621ec08d850f031e140c5d586bf016a2eb42b78e8b270a01ea03cc00f00f2143c0c74079974a0a740078077033a03ac0bc84af000a1f1c433807902b6124203ccba514aa0a740078077033a24dc499812300f106762408179095e00143e3886714aa07c45d692b311ca1144767868106c250645da412382f212bc00287cd11761f1c22d81f109d6048c35f87870b3a224c4618845095e0f6c1ee85ff00ea06747e986bd131901e60078481023601e41b9873f0c9101e60bc800f095e) (ReplayFast.packedGroup 6 0x173a0efc1830009069e79a80e4800f121400386bd034e086c0ef88050609077e0ef8305800e0e1448641df870e074603195a8800f001c0ef81d1090a0c1475e80068d7b52c400346bb81b606ea350c089011600b234ec06305a905f62d284d3043a05f42898f9f0df2071406d94a30b8252420bec4d30b4a52fc2799467085213e434e817d0856269c3b7874529d11a7673294ea8d2f17a47654681840a193c32a8b47193919fe32783ea8cc313cc455443991d210e2084c0d91e2902c606c887680ff1ca45a54009821201fc004800b1be202c2084c7b30f621f2c3de88a90211192e06c80b08c93015c2f0824b200d191e9588b168c8703ac72f462f8cfa4bf2306d079030247a2301c18503024272224ca5d08922f7a040c3d700ae02022ffceb121b909de13b861880b700c402d45bd8cfa36d2221c4d121c110762218bee8067107485480331f8d06b62d281ad0b7917ee3318df88bb705e400245cf807625dca468adf0fd51716a46800b15f116f63a48eba8a7f075c29f42d381a60b4a2a0c2050a8116a62e08e248143173c05040fb824e03ea2cac0cd17ad01a603489ce8b271dbc6064235847617041028b41046907ce0f98a228aff0d846844577840a1c2a2bac3871fb1154e7a48a0c8aa309146ea438387062fc22a5c719179515267f78a608a7f268c93f453989d6391a292c4ed1685147e2768cc285933884164446b8b8a11aa050c5c1014114762f38f088a37081c6ef44f188c211246b144eb80c619da274cc1b1515138622f8a8a89ab194c23644c5880237dc1fd43d387a63d6225ec731097a2adc55c44bd983e451a25dc62f050912e62728e18896b1a145da44ab97f6122c59d44a3a4fa1744117830689173444639906503024342244cd150c7a355c1738ac6890f179c0318e2689071894330444583ea23b220ec03500763ec2203d13d0baa489a1dac03d04fe02321c5c793125216ba1aec43b05aa196c95280cd03ae10dc1e183c70bce17cc21d85c507160f4431e872d0f32101c13f821729620a9415782b1005a0d746e78137076a2b040ed91ec880f179c1e887990e5a075c2f985c502a60a0410b94b1054a0abc158802d06ba3dcc09b83b515824b8462191ec871710ecad44373a82617cca194247848e43c2176c4232295091e12383a305da442418dc50d08b90bb61d1841d048f091c11f82ed1f6e092c13282612172444486a85e91c4d091e123831b05da0d2c7db431b85da3edc06c866300c6444418d90b1127e3b742ea90f70fd61f047bb83d921e2442418a8373016644021b9d1110cc624fc87b90f1062a4e14880903d08123e24887432b917e023218dd4b121e10bb675e90f0848f40f49c290f083c74b444798c4f1ed9072e314851f1d7e4b5c01184ab0e8219d475b41a39f2a3d0c848419b92aa497c1eb924081cb19cc072411f823e158c2ab8b66823f2da46ba411593e627ba079d5910c263da47a5409d82a6018c04e872d0c7a18e42688dfb09aa26ac14082b1055e0a9497092f701e606bca1b856f0aea040c08384451e4e242a083c365291d040e6158a9c81e74b8409b8fa30a1a160204ec7670139037e0eb928103c9029613f85912b0102763bc867680c718f406f809d014a3e244c786110c1a19b433986710bee13b431c88fd0556018c159866d014e3e2470786710d4619cc2fb84ed01e61da44ed8359026e14348f485bd1a8a117c65e40f389a619b40538f891c1e19c435184ed0a1a28b2031c0a7056606a470786a3055612fc269853b09da068c0cc8d1b0aea45dc05e8d2505ea03cc4bf818f09da3eac016805f00c601b41918f7d04fa0cac2368445065a31fc2bb8c790716541c54782db184503ce3b485491efa11b440840df820e027405380a51f1206a470782b30c22183433680df0346040c8bb80f2820f027405380a51f12383c33686730ce213b43e488fc820713b43eb81170a2503ce052809d01be3e24308860d0cda19cc33884ed11fa06640d180a70352383c59582b30a7613b43518595055602f43ab810313663dc47d5802d12fa236c031824716aa3f444e88ab101e62a3c471922918560b6ca8f40f3947a32da06fc6710c2219b404e80a7014a3e247078b2b0566183433984ed295218f447e82ab0b0a160c3e486a30a0e287409b83cf01be3c444e88de481bf004c04d8538813b263c04e83730cda19cc33884ed01be1a8c47e40df8ce219cc27688fd0c2219b433880a5013a13544c78f890c1a19cc27685c701be03cc0838f091462052c0a48a65022a047c40c859506b2065497382930479047e31e8145026e0ad40ca806d166904564e889bf1515041e276860d0c22029404e866d0ce21f2436687d709aa2cac050850709aa15fc988812d022604640a281951ee103ce27686710ce619b43068611014a263c04e80df0f921d2c0d584d50b06313c1bb40df8b8e13545958c0301be06ac154874b14560dda04ec98f0c1a19b4339867109da045408384830f4e1a8c04e80df856a0bd407980a18d9a27a204ec63d014a263c06f8f890ce6184433881150cda041c24186a3031e1f242e384ed0c1a08fc15a80a117ca066c14f801b013a242c4c5811f01b5066e4158b310fce202433182b705d6066c14781532b420c6c0288103119d066e4158b310fc6203419883891d55028624180a51f12)) (q (ReplayFast.packedGroup 6 0xf7a1f5c00707d51bb600389408dcf001c49e46e5800e24ea371c00712611b4e00389288d9b001c49346c1800e242a35fc00712111ade00388948d5f001c3e446ad800e1e9a351c0070ef51a3e00387768d1b001c3b9462d800e22b230ec0070ed91846003886c8bff001c3b245df800e1b9a2d1c0070d45165e0038596899b001c26644cb800e132a256c007095903c600380f087cb001c1f241e7800e079a2b9c00713cd14b629682c1187e1574abb456d94b62f242278bcc8a8f217c3584525800e251c14f444b9a2e26d21edc1bb055611e46ed82e28727309454b4381a9de181217ac51107250b86003891685931da4225426f87024d5207dc0fb19050496009802305f503ee5f4863d05ea04945c183db17d2195407d92f709da0fbc95580cf1036252207dc00717062fa432a83db05c213b4115826f04d207d429284eb089a20cc16487c901f60bec08c80bd00a211bc1d18fc50a1a346c7ef84768a4b001c5c182e10a4a08ac1968be90caa0f6c3cc8caf2562110431c846d01a6281421d9281134d14961708b8317d20d8455893ed08990fbe00983ee899f17542ef43db97d20d7e17a8125099e2e0c14983db0ebe19549e181d706be4b4466e87911d5e1e6419695b508da313c0ed8de0899f049417083db0a4a1e447578b8306ee133c14492f704d209bc15a8675270a4b8464a44cf87b61e4409283771d5e1e641968c950a8e110426792b1195d151e5c1812507b61e4475785250a8e3f142b6846f25c115b60a981248a8f054c33a89c88a4b018c170444d8c721954276829327864bdc0eb822b0ba227c43478a2a87b70b845c186550c7a0f6c0928eaf09d61104196818f190632d459d8c45273a32bc41688a3129e143465443db85c22e0c19f8331800e13b436286110f2a195438187a7106608acac692f6843f087c2c042f585c20ce4092c2e117d20f6c092813980c60a1a092cbe90c7a0b840458089170613b417a88a702720f6c5f4806304fe08aca498ebd00ea195417d86391066008c0938679177e110c54a80d305865594733854b278a2ac464a81250662144c23b84af1a66159c08695048663001c09387990a1a151a17acbe90c7a001c5c184ed05c20bd45f4806303ba022c0e7881d07b609fc11585c3058620cc80482b485eb001c1708b8307b62fa4031827f04563af4045865509da0bd43cc81f903820bec419859701e21e9c2868fef19510bd65f4863d000e2e0c27682e117d24e24315833101160aac1ed806329263af404482f50292262c0b98b97055216042554331800e022c04495c508ee142409f814f08d2353217ac0070c560a24170808b01122e0c276829305ea1104236897108750bd617a844d0662133e6818b531a4e2174696444d99ce2d3c67c885d19f90bd657282f51b3d110e00381f51311049654681251b02365467d8d59089e4e7a092c4431a46347c6758d150d7e0494421444383de35b21edcbe905c22e0c1ed826b054a4bda1f8c51108ed0f6e1708b8317d2263c14282290caa13b431e821705f6008c09386b71d5e0b844c78b8329620a1411382af054a0f6c64a43ef80462dca1acc8cd1b510d5e233844d15b10bee2d188ce85eb2dd468693cf1b450b865d28a8d05c2320a163c42315590896003820513fe08941f2423592b208d214dd56f183109361ab81368497001c0a78772846f001c0a7813f0ee605a440e40e983ea03a2101c2031b7e08fc9ca8202844b21f41a042039fb608fc101826504964c4c8c142039fb608fc101824d26263f52101cfdb047e4c4c801417182960a940b88225040505c60b88203855e47a20b8d19923960d841c48171235a0d14101835718dd080e33195a882e34bcc02582030d164a1c0b8801b1c1608b46d486cb0c761aca0b8c68b2a1e4bcc025820302e20b1a112d2f300960d84276814b239608dc1c4868b2a1e4a1c07a8225244a0a6c8cc85251f46133c91182f512ba36ec00c864f0dda1b0217ac00709da30f469f82b922fa145c190822f045a48642e882fb0c590a6e418822d053508de8d6836123960e24647895d0e5a0a941ac9199068a31ba06ec65328663bba05cc21d048d02ce33980dc80f3435c7c480b90166438c03c931f21b901e600390d7270a40bc05990e31d7a3ea405c807909da1104236841505ea436c1ae809100b61ee441b83f107de2db430e8d2f217617443468691095a185c152823f046d0bd600393851d7a40bc7d480d900f213b42178ac707aa436211bc973214502ce86b8ebd046e4e1481780791f52036417a83d921ba0c54a5890db214602cc46e951485eb4e148178fa901b201e45634237a70a40bc86c8ebd1f52036462694b1214502e611b90d680f301e47d48ebd21ad01e686b83a30886435c9c294b1056a01e4a2e86630c56428c817840b0812437486d8c2d062a438c49f90d880f3435c9c294b1056a18ac94b8015205e0e8c276856d21c2102c20482f521ba436c79285410d5a1abc05c8d2b00f20c1a2b6c63d21ae4e14a5882b5074615b42b994f108fe17fa17ac63d21ae52c49c2902f0816102486e90db08fe107c17a46c399ba13a235ec08902a9173e1498ff6882702bc2ac84130b391476329851d12210a6e14d82991b510d5e149835703ae2322242c089011605c220ec41d26490e1e6fd84e8870b539423f43058bae) (q (ReplayFast.packedGroup 6 0x66428881170d7222ec1d18fee836b321c63a83651995069603981270b4a07d40eb81b1033b0acc4dc41998d7e1ecc21684790caa0662099c1270b4a01cc74582b31015049e08b850d0a22037c0938133074e054c07d8cff1e96184c0c784171f225414699845b127104ce09385110266088408b863e8267037c03985070a22143408b81f509da04cc2b5816b10163b4c7458b7f06c21d7c6fd8d47013602f476880fb065a063c6528c9b11823262099c0df0a1a04cc28683a30a2213a406f8fdf022e143409382e32b8201cc0fa8b5518c2067407d85071dea0b142528a7315ea47720cec5110a1a223a099c3a31bf5049e06f850d024e04cc0e083a3070d066669c94bb094d04ce0938ea11992037c03985070a22143408b81f51f12018c2a395c310be12940cc813314f228f42a4419990be570c750811709d204ce099935505561f52093c0730a2207d409380631d42332408b81992b86217c099c8551c761c8a093c1530a1a0e9c09f8cc90a761e6475080df0a0e070439686772b06049c1cf890f17c20354101892d034a2edc69985cb01f60e245c741278f3219dc0e08511008d037e2838511022e07d406f856b0b4a169c09381330eaa196c29c850d07460b1428380df0b4a06740ee80730cfe344a0cec1f50a0e04cc06f85a7022e15ac02f877b00e60674496413381be15ac0fa81d50ff201cc0ea81f501be169c28381170ad605a43bd806702aa0044a5085a5024e075c3cb82c4824f22541e486a302d24c2206fc50703ea037c09381d708562252093c50701be0b1c2d580730a22143408b81f502662dfc0f381b10eca1d540d9812708e610a456782a70ef2252c16982c08267037c2d58507022e05a40b5813307924c24351413380e607540fa80df0b56141c08b816902d61dec033815508e61434008929b0589037e28680df074606d206fc50703ea04cc09f806729463e942df80df03ce0796218835c836b332403985070a22143408b81f5028206d40d88e8b0e92075c35f81670d72252a0dac1f50b5e1d8c66485071f3e01cc288850d022e06d402f806b02d61afc0f292a50ad24a04a61894b0581079628681b500d6141c0fa805f02d61afc0a085af0ec23e7c0398511022e0f242e08acf05b2252c7c2881f117506d628383cb079e16fc06f85110a1a045c28383cf159e17041e5814103ea16bc3af8cc900e6079c06984311a8e12944a5852d02cf1434456413383ea16bc3af80730a0e14340aa895b269204a49768e6f1ce216fc2e081e5104214d496d40738a0e1444286811703ea13b409d81490296046444f86b9036a06540c8816902ce064c0b588a700e63e7c06d81330b5e1d243b088b71562214c19d8aa082673e7c0b481170b5611e421483c70f9204cc77a86d680e7052c0da8193023213b4453816b02d206440ca81d7113e052409d85110a1a045c0fa807301f61d242d588c51bc61b9a462c1f5027606d40b587f88dcf1ae45fd830b1c66090c7568162836b0464089850703ea13b439888e9112a06d2185c6b91fa106d62888149113e06d42d2814b0226046439885a70b8613a46fd80f309d61eba0dac1f5061616fc08c81130e62170c27688e9113e052c0a4813b0a22231c23c80db00da1b9c0da8e331189231e0fa8507061616fc3aa811302321cc42e18511113e05246648221070d1d263fc8b6e8617143408981190e62170c08b8511113e0c2c66486b90a5a03ea185c4ed02260464398830b0b8623a444f814b029204ec0fa847901b601b437381b5118a1d2414e93b2918b052c0a482af1d920a1c0ad430b822e05240a581130232227c39881f50b82231427685c311d204ec463847901b61a3c6e482fd0615231e08b8cc90c7d23162e087d901b618fa461d02522ce26bc92248bb9842321c16d8a90840300ec100489d89da170c14a889c833300f40cc868c916713b40458089088522b66908d8b05ce2b6a454c4ed0856019c221489f8236398a44ec75703cd225602f83ca911f045c35c44eb9b7a13aa442c3bd00ae51f20e3c4ed038d22062d6876490ef1b7c7f446a78d4e174c2eb9165209642bc4a6916090eb457c0c190aa90e732146408c8f18be503c644486d86ba528c488467f9f4a528c2df835d180610c438d4007800e19fa0e5c0070395045600381148717001c1c541c7800e071a079c00701e51c46003871090c7001c4a34329800e0ca22f1c0070bc50d26003834890bb001c7e04855800e234a422c007136d210e00389a0907f001c7be4831800e3cba416c00714010c76003831c9043001c4f24355800e0d5240ec0071b5d20660038a109023001c4f545f5800e17d2402c0071bfd1fe60038b5c89eb001c27a4615800e18520cfc007033d11a600384688fbf001c58d4553800e154a3edc00719e51f5e0038f308f93001c56e47b9800e325a3d9c0071e451e9e0038c388f03001c4d9477b800e3aa23bcc00714191dde0038dea81f3001c07c41a5800e06920d0c00703411dd60038e588ee7001c53a46ff800e1bfa3b7c00714311db600389ee8ecf001c5e04765800e266a3aac00714111d460038a128e93001c5134731800e272a38dc00713151c5e00389de8e27001c4fb470f800e280a385c00713391c1e003899e80db001c03641e1800e078202fc00700bd1bf6003883e885f001c21743df800e) (ReplayFast.packedGroup 6 0x36400987f129ea16342c4821524dd08861468e10842b11cc27f8eb7083e0aa466e8a7a824f02b40938ebd1bde0c5472180570c52163c2c69297253a52c40098e231c5253d444684250fc61e7c76c83c11ca6176433988431859081e01480a9034a4a74a5883a3095e081c7118e29111a1f8c4338f0709823932103c02901520e8c25794b1253a081c73a8ea5111a1f8c4338f0709823d72103c02901520e8c94b80fb1d7a1024103828d1c22131c70b420781f6102494e94b1074612bc10384c11f123dba103c0910b1e162c783887110d61f3c3f6884d07da0fd42d982071cb6095c74342079e76223474b82a91d21016e04892cf1096016a056c3a3252e52c4257802f0bf2175c10a87e310ce3c1c26085ee805317f41698207015a00a40548f391dfe1b7c11082af05523a6c77080390496043439987e30b7619ec77587fb263a3cac1a192f0844302a40148207015a3bfc78582211e660e242c482d885a7081c0568029015216243398eff05a63c2c1c482211e660b662d28c8c8443162c2c48729030e0884445856485a703ec15782d31d363ccc12584090fc61fa478e886711423adc783872506e23cac48a92f11dd50b4e3a580f3058f18fc11bc6eb0df61b92110c729030e0b4a103c1a51c79049e1038205004a38d415c8e2e815b00a40d280a9058a049c2fe86731c7a03ec2c785891e723ccc2e984091e3a02b40a98e0701b20f5c78b8423058e2bb427f8ae8815b3ce4331822101b202b470394971d36096410987e30fca1e7c3d083b90c0e3c5c2ec82ec8443163c2c48ad12b062b22093c1270bf9072e0318854824f00a42d281ca822b1db408a85230e3a148409341cb8b1a162421a8cc4824f17cc0934029815206942fe802905b238f42c481cb1d36525c70380d90b4a2a5a0e5c5fd058a19cc79c85d30cc6318c71e858f0b16162411b82590fc61f9411088370f423c7404883f50b6e181434f85a519bd00a605481a50bfa0b6407d8e3d095e3bfc0148f0b0712072c0bc80af05e63a6c12a824b0fce20242fd82f085e70a9417985831f460d8a179c58b05e6107c55e42f38b1232320e5c0a9034a3bfc2578e3d05b200a478583890bfa162c2c482f31d36072c2d2832306022d5a191c5fd0b4a0a9478585890af63e8c6a441cb854a3b8425780291e1617f40e58f1d07da188c4288801102e16f45f58eea85e702a40d28eff095e38f416c80291e160e242fe858904961fa44128ea306d61c941a185a51a9100a62fe80fb0a7600a43ac875306c20abc154874b1d363b8401c825504961f8c41b83ed1e3a103431481cb10ae30b479588d51e7219ec397887685b306940548e3d0bfa12bc79984b7096239ac79580f701f615742af84091e3a09041628eff05b23a6c12a824b0fd220947518f0b05523b840478f8d01b20b760a48e0685b302a40d284af1e6617f42588f2b096e39ac07b8e3d01f6102478e82410b120a94157804b1d6e1a6c11186e31f561e4c58342d38fda209c1258e9b055e3a8c785424b8bae095474342418cde19d42a94237876e38f2110c62909da163c2c68589058a318c2ef866f0cea08843b68ccd08e632e2110c58b0b123614291958319a506fe23b8b6e834b0694155858d270a17f423f847919ba141c53d41a5855606940df847719ba4e1433a86730cde16342c482b30c7218f41108fa3046e2bec62882db1a6d08de276876d022a1c742f98a2909d208dc05e8323093e14a45e242379a0a3c4401342218b1616245818c5505b634f20dfc1a50152163c2c5858d08e618f40df8dad0a0a21920dfc63d056606942398eed01f619d4339866f09da0aac053858f037e1d4c2c68fa30442141c5bc8d0f28a236c2110c0bb0ad605ac405853312c61bbc3e280f709be311a0d2d3850bf9065e47b8bd505ae30ea054c0a91cae4e1479f40a981f602a475994b11e7d02a60d28f630c52088470e85cd03f608dc77394a729e23d5479f8197015231347c38673185a11fc154841e846f023c0fd8f3f032f06947b182211c3a00c42e6929d07460c5412384af1eaa0e5402b8197091e03ac3d141a58b163cfc94e83a32962091c2578eb301f610247c195b11ef2123c090886b1e26213415481a4813f29dc211809f0146220423b42219d7a3cfa0d2c3ed1dcd068612b8210832f13047bc4167813e1c42099c58f0b1a090423d4127a89220b2042c0570109037e1e784310c2101ce28683a3024e07d428685070b5604cc0cc80730a22045c06f86b91fdd037e093850d0a0e04cc0d2847301be22c416040df822e01cc09381f50a1a141c2d5813303320694239816701be068417980bd0b4a092c51c8237032e019416e93530ee237720d0c5110a1a0ce435c8fef009d037e09381f50266169403981b11b7201cc09381f50b4a06c40eb81670256069423980df140e10fc16282f311661ff20b3c127034a11cc0fa850d0a0e16ac09981990b4a01cc2888117034206c440886b91fde31940b382c517f5068609381a508e607d428685070b5604cc0cc85a501be01cc28884ed017a02ec1108757140e0b4c0d089b9116606ea0d0c0bd0342065c1b787df12f90b4e0d2812709da02ec05e847300e60b147684221a5b616fc96d89d90f4d06960938479044219540d285a500e60b3c15482ab036d0886093813300e607d428685070b56))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc33780a907be0fac37c8735089502a63ca84ed270a18f431c887d01521c0c15d860b095a19b43b98849161e1c7434880ad01b6052417a8511097102b620d8a9b0d2d02a60568701015102b61f886390f2a13b433980ad139903fe66e82d4815b0aac66e833f05a902a69c2879502220d1c9c18651015213a40a98dfb25da0f34ab28781295102a627687950b0e19e41a38eed022203ec159938505621b644dd851109aa4894914913d244e1ca412c8a8280b71ab42e8402980c6184a000c05b000200a404cc5e70dea184c0318b008003016c00081a50b91016e000805b01324e1478b409985ba03fc0548075015a00a42c682d3040e3ce474d8eff1e66097c04c8f2b098613cc330841109520a0c76394211dd60c3c5dc409985a63ce405480ad1d36097c2ea81811cd6026407a8eeb024e0bca04cc02905a639ac26d805b008a3ce405480ad1d36097c07f80750b123b743f1883710ce02641798e4b1dd60a0c6678073175d060607584b3291903fe05480ad00521be416985fd1e723a6c103814b1e6639ac07f8f2b0646049e43887ed1db903fe10380290d12130c2798661024e129400e80ff272e2b3c1e7413380e602fa054c0ad000200a409994811e2e3a6c054814902a621447358eff0fda188479c413380b64e1470340ad8562016a054c5fd00b613b401e80990eae3c4403988a908ed025e04b80a909da208a04bc2451e96025a054c1c70e6a132a04bc8230c2608542e8400185ba069400082d300b602a404a82ab1e2205e41588f391dc23a6c09985d5012e3b1a054c2d30151025e02d84ed007a01940a48e61005a39ac74d80e70401000616980011e560b4c16e80971c0e02b442087ab1076213416980290d12016c1558ee10c920fb47638f1d040a52ac31484710a5206042c8409785ba0b4c02d8095007a02fc039809700b600f404a80bf09da00a4261858b0b1a16246b38d551aea35ac23b8d710aba13dc24f8f3311d21e0204bc05b007a025405f80290986162c2c68589022e35ac6b8847f093e090467b4095812a025c38d41a9847e2884101400180b64e1401480011cd6136c0d44001835a123c43888690f9e20e42c7858d03ee3ce42ee8001078107de0d285fc835b12bc0d481f70bfa12cc79981ad1dd61694014868b0b1a162435a8509199906b601485fd00b612bc0d481f709663ccc0d68f0b01d61a0c1798871102e0be41a282ab1dc106a624083ab00b606a411082f310e221a43f6883900b6163c2c6814902960ac47038eff1d36015c12d8035078216c4108422180b60114014858b0b1a162477592872a22333ca24945700e6372a0fbc05b24da39aa0d2c0290dea19cc0e38f5e83031cf433a863e80b700a410e802900b63ce42fe81810ce60dc20c0c22103023ccc78e80b7881203ea02dc1811e6617f4110805b016e1efc3f4883d109e0c0478e95151d3607dc1528f0b1dc2061c04782511c0e398476381a5013e3c5a128c0310c9502de79987a50052136c2618e6b06463caa02dc1811e6617f405b822104a2381c1eb8f17013e016c78e42518052060479985fd04420bb478b833b19fe1d1c39e873509da03ec2048f1d0c52318c77f826304a23b1c7308329084a2b82128c58f0b1a069423d88411dc21fb41528250867717f4014863d0edd0bb601485fd00ce38fc176873d0e6a20c427c83e4864712cc24741f7855e09420c0c0290e8a07dc77a8db30192189c0c041f78bfa00a41ef8745124906063a284d307d61ac205bc0b70442162c2c68589030235a46b58d51159a02bc5b181b18ad605ac0fb81b0830302dc1698e6b05ba0884014858f0b1616342c4833b03023ccc0c18b6116ce2d9448d8b5f08e6102478e83f71d6e1cf438a832283030b742d2833b0052134c2c4802905a602dc735822116ce06047808f0a86770b74014858b0b120cec2d28d710ae215bc28486b886770b4c16e82210b1e1624799833b06c635842118f1d081235521b1c2d31e660b7405b82210b1e162c0fb81b102d6357c2118d5308123c7219dc2dd016e163c2c5833b022e07dc0d881d702d6357c2398550867702dc2c585891d1635c2180c409259d0b76014821d0bf902de0148301044202dc10382dc816f088401482dd09c602dc74d82a5067502de01484e3007202dc331867307be18e42768f390ba217542ec8d072a2902de01482dd09c63ccc05b94b71e3902de20492cf10a21f0c05b8f0b05520cee7dd84e880b7102402d42dd80520b742718f1685bb00a416e830189c617f216ec02906020cec16e83630ce63c741b8c6291d6e36cc39a873d09da17fc3dd84711efe109438542dd815a0b7219dc3011e720ee442087ed0f6e0d8c78e833b1c0e015c76e8e9b25e608fc73943639076213442087ed0b1e162c04883ed07ea3b842d982a52a263a6a19dc0291e720cec1ef84ed2a2a3a6c31e8e610d661b145c9433b8c5200a42c68eb71b661cd43a3873d1e6613b47858187064711fc23c8117084a1db45b1430189c600a2179c68301de271a176c76f19fd0b6637a81c685a7087401442218052087471e42158c4e132a103c17d005102b62c7858d0775026604d8099015906962c7858d18a5049e279842307962a8c29585ad00bd02b677083ed1e3902a679c83d71c0d00a605481a50052081c09380ad1d7a4a5c1d184c10442) (ReplayFast.packedGroup 6 0xedc7c5825f2075024e123860301d6043c3e587e928ca024c09095150a2a1fc492840939f3a097c84f407f843a52c494e83331d7a0014334800100160e8c257807901d601fc839920b1ff2060c2ea825f09b901fe257833329620bcc4d58fbe801701fc005904101f610245e38315226101fe82680fb081610248ae831522a9002e934800b215e40a42e980fb081610242408315214d002e7bd85d301f6412c205840922b60c548a9400187324a5c00994b124d20e8c25789550002412489a90ad22ce459479d80eb0cf6174c3e380fb10ce278c248851509ce1fc47cf9151223a02441f481fc8003000403c8c1128fe4822000c001048e499484e80eb12d5000693485d7000203ac43f8f610f96426c3f48edc800319ec0db9269207244341db825f123204343f487e715d61b7436d8085104a2024392800100161c947f2953c80170dac1a182b50c56517414f86631fca0adc177400195d61c9c3929039076e1f9c40487e310ce1fec73f85d702fe05ec1b383691ea6430c005800d01da01fc85f82912642187c15b8001132e0afc828407fa8ba198c7f282f0801740e42eb867b0926124428a84e70fe23e7c87e905100aa0e5a002c669000a4a74885821d24c252c48af83a3095e3af494b89550666497c12f85d305da1712002c3a3095e3af4199929d0cd252c410e837d213240dc82390971f2e174c76e825f0fd61fa43f287cd11421e84002908d07b201fc049906f0e52061435380fb09ba16e4005860708c24b32049c66907464a5c00a8011012641642c98c9505ca29f43a184ff1061024e33483a3095e52c48238333212e087484c8ebd1f2e2ce476e87e9114224542b180fa80ff42347cb903702f2137400580e325990016334837d2962411c75e8f970666425c94e90371dba1fac3e683a3095e176c23d841506fa19a418a9089043a4264a5890471d7a3e5c1999097253a40dc76e87e911421fac3e687e3106e4a5c00b8015074612bc03f80fb000a15342b186a7122a16ec33c905907ea024c1a6905480ff42648238f97212e40dc76e87e911421fac3e687e3106e097c2e984af20de1ca40c286a7122a13742dd867920b200341fa8515030a1dfc03f8309120205321bed4b1253a3af493483a3095e0ccc33480fb08161024247849f062a43ec0c1837c893f455c80b91030baa097c0c18edd09ba1fac00687c104a10df61d184af1d7a4a7433494b1043a0c54808914f21f60df42ea80d909ba00347c6448fa4aa0c54927437d847e097c1339163215621d41be912b25164ba4186862f22410cce19983a2890300cc8548f7b226507f60fe87dc88f739b423b4465a06a0c5481944639e6a2f9a199c5e7252e00a40088501290d02e652b8333017100a60148618886f50cc62e442f80c62ff45f6844f14d910a67cf827c881b257c21b438193320a1a197c81514a5096612c85d5070109d62878509266502e65358ac3065e2a9a042c0851f124322042c08529624322042d0c9214202e4816808521a654543f1879f21a24a5c07d8013081210348664085817240b48688085219e10a433990c9252e0e8c07d8013002e1024866862929ea3adc2008425084e3eb442187150b8217a42ff8d4104fa1e4c13a440d88523e9c04290cf062a53d46bb90ca810b021481680b9a70a4322042c08508523e9a042d0c9010a52c48504085a19202142eb80b8810b095c20690d309da43240428975219610bc866440da19211042fb840c886b1cf41f2442d87de374a214cebd2191105e152878a849313b42df8248881b434c86783d901c6099403a94b1050e29721fbc46328b10fc60eb8ea687db2a4c0e4422f99d208bc08543db8f2e24441ae8a58834b222431b85c1034a39a21e0c89905c10eee43e86d28773065c4bd8a66875b0954a3243a780c60a021cfc65f1f76462c25d43758aae301a1b8c477121e01cc78843638ed21b24418406180c210fa19dc3e50e3a1dda19bc44108b6115c2758799152d0c8e1a887b90a250c3e36080da860348a490b83d520090bee05e805085f3038c69842f3807625dc3f587cd0fc6219c57589e30a9e4ae216ec18d1fca0b7445c82ed81b2425216ec0d920910b664828e8505a7292c2ad8c4916150aee03182838dea217c16c86b283db07b452042458ace551c874424189da193a012c2b7004a1962111c7350e7a217430a4207a68a4d0c4dc88b280030004983416580021ea208bc0010f59031e2768165018a045c2cf8207050e09fc03288a703ea0dd406387450a3e0eb40d94117840e0594062873f06ea031c276811701f61d1439e87350c7a18ec54f81bb08fe2bfc5708b6f05560f6c29f84ef0595081e0fa873f06ea031c08b87450c7a0ac423f80fb066e4a143a441658e7e318a063c63d2b5207d412080c7040e0dd4062859f04460bec0b28cd684832c8410380c7018a167c0fa874b0af213b408b88eb22ee04fc4598089005a034c51a87390e8218ec289876d1cce1962110c50302a63362063c2210c7a031a110c33f040d085608c8442840f18f45ec42019d7247c20fbca6f08ca115c68041c78caa2d1c6a180da835b4a5c06d41a58e6a001a0c0c4c3115502b60c080ad01521e54276938505621bd49c181110b0e194434581a526ca56020d2c6810406036c51c84e9001e52a20c0c6f90151049e26d876e815b)) (q (ReplayFast.packedGroup 6 0x18ac95e871f09460d6c0a3c1d5028d08f611e8511060e012c01f814b04fa0bbc143423d829600fc0258307050e08f4177827c847b00fc0258307050e018c22e8307007e012c1438063002209f42f4823d056e08fc0268045005e004c178828919ba3eec23e863308fa0c5418d85d7012e48a218dc2110fc653d43fd831783fe486218ac80315150bc601f804b060e0a1c031801104fa17a411e804d05e2337423e919885e30c1c01f804b050e004413e85e9047a0bc4031945c861304641bb430782960044026803f17b2036c11d85c10be24a2cad58c9d0c7a0c1c0378b5b08960faa183c04b007e3b24026802117450bc614b857485df17a401442ed8d961332170c29309d1061633986eb00c614244878ebd0c161e5427682e10dd6182c0c284ad0e3a100c17a82e596de03ea170c6530676147216ed13d007241e2169c6c70c16342a051c8e9005a028c95242d181a210c41ae83ce83cf391482180372149028e05181e6857f11541ab8d7f089e2b8a14fc44108ba2444236429d8caa194ca5d429191f203ea140c78f06c63e3a116cf89036d038e22080e280c3019c03042218dbe3802109c5e7005107f615d809683d3134c63841bf8e6a10d20dec8031fd20c020c5c18b049206fc063874b09da1d0431e81bd049200a4143808b04fe08b4a4984ed0ee2189424193cd053a0bfc2da88e90e3602540b98353056906fe31e95852b51062e3a2818b125e09b46b7418b849213b43a0818b037b18ec540418b8ee249e402341218c7a37e43a581210912062c31e874505c613a42cf92972396117420f850718d213c4223418b8e821ce42ff81bd005104863a08739031604840df8f891a661ce43a086fd15e2452c276863b29461db432f94a50e8a18f4281814914e60b020dfc63d1bf1062e0c58739037b06f42d2838505c106f60de866d0a1e06fc288845c837f0e8c8e541bd8e720b820c5c4ed0e8a2fdc0d2850f074607146998dc515e1061633683c082ff1d843b48771286e1ada05cc15302fe23341f7941301720cac45f82cd008600fc01e8293055225240c2850f0a22062c23e8d7312de06f48f4418b8c7a56cc07d8fcf037d061616682a912920b44466941309da3d6cad980fb030a11dc772418580de12ac2d28ecc81733af497c86550cba233427680b90f1a237a05cc65505c64be4101877111c21904a098075161a061405c8bbd08ce0b9c3008335179a22d4414889717a2141c5ea81f107ed061632a82e325f2007c6998655285105fe02082a518fa2bca04bce49012d05ee2f486550c2d05362df8028825f0b84090c5ff0051043e56a8ad715a22acc4ca8a4881db4194831906905e640fa071c50d08ba03b426884c10002563c087810d01c5043e076958f09b21344000929700c611b44af838f087903b607d84d1000203b475e94b10636018c286846d08c60374517863d023e116c16940ed89a2130400080ed0636043639685310a6a075c98289c281db0004286831b01c711b494b8c35122102de18b812e8127406437b9258811f062c5f98375181101fe181875b060d003688291db24a6406492c8aa524b5002e1f2834f0d6d00167028c0f0aba2ffa001c3d707aa441a000d3851f120ccc94e94b1043a0e8c75e929700220014000800300fe0aa4005800d1f7602dc33a87990126023a05bc23f0942408a049c0fb08c60884143408fa20a496c45c915880170874a58929d07463af494b80110002000c03f866912aa0d84199800b011e560c32986770882140c7cf883120460a0438282dd14be29b46608a66811f0ccc23d8e310ced01fe3a1873b10621c5c27c86ff0cbe194cad44003a52e004400b8001074619a400187430e76031c41886fd0e2e13e427f86ff0cbe194c2f58981063d000e94b801100023af419986692962000c005807f1f3e0f2c1e882030502560c2208315011e515c5be8bc31e7a2c9c5948c0f03d2104a047c77b06de076a03fd2970022000c005801707460ccc10e84ff00fe17041e1847b0b0d01fe1e688330ca6168c050885a80173d2c31f83cf09f21b92001d297002200041548fbb00063af41d18669001600367a583cf09fe14043cd400b8ebe52c433a879905b24a7c07d845b09d1000e10e929d0016091c0008005252e52c475e9269074612bc19980030552254c075800d051a060c03f82130fc61fac1df87c101f60944205808f234a0c548cf407fa31a469c02a8882801b254c7ce909f20ae414c02a82b9099d000e2578f9f24e6139c0068287055233743ae8997061a0cbc001400b800200141d184af0666002c179823f04060036154880e8017001494e800b06663af4000807f2066145c7c585d7296249a41d184af01f6068420287e3206a20dc433847b13a6105400683f50c460aa4815407fa0763e2c94b801307c618a41ff846507b20aa4361400b800a4a5c00a801300220e8c257929d0cd2002c03f83150c52100428a94570cf603eca8a840b0fc6219c24694c709ce43041e785c1061101fe00280010016087494b828d0cf64a741d184af01f61024a8a87e30fd64a6443387c1055242f40478c1704a242d42a68f9f09ce1232005c333253a002c05b90fe80170c54883840b01f500060029297002652c494e8ebd24d20e8c25783330cd20874000800b00fe024c2eb8d650e523dec45e8aeb0fda) (q (ReplayFast.packedGroup 6 0x2a1a118ca9d19c60b9c6494117822e226a041c0570105086e25882f2840b18f463b40dd80c603720f5c75f059104a609486bc83a7115c27041a1806a0682027c1dd009d073619c824883373af461391ec809301240cd41c38b8228b20d6c20509450606102851882f715dc9934043808625520bbc0b327b105be7d2849682c313d42b940d5840a08c2027c1cd104100962768153004a01a4027851108fe02a631c80a8809f007c06a80691d7a05240a9802501f605bc027817717f60584a3341778c7218f433a890f02a653d421381750e362714297404f88fe169428689e1009d035606a806e82df0dc41558a211daa0b5206ac06909da054c16a80b904662f6433a86390cde2a02034cebd00d102a60548185152901a65ec801f272a0354487814f0292054c012817700d203ec31c863d05520acc0b78255105653d466e817509d2074c2b3416f81f6118c288936d02de4d544b2806e82df1e6407d93831b76560c274877502dd05de06a8153004a01a4154817725ee0b520bbc2b3055203ec31c801f121e13b40328b1502ee0b54a198fa102f62a545b88a1f031d05ee0c2935482df13b454a816e82ef03ec2768ef9059e10f454a84e929ea05be0c795050dbe2dc2034c0fb0c7218f400f939501aa243c63e82d5017250cc51089c515c220ac15a8b6f04aa01a41498ba3001e1c6c0bb8e830a4e05ba06ad39518fa0354155803d14422bcc16a40d59d7a05240a98085121e009407d8d9b051e449c8e986291d7e22e48e6402581aa00940bd850d0a221ae20bdc7450e7a4f2a06ac08d03d602e40dd408d8c7a243c63e815309da0aec01281eb011a143c379850904364e0c0c081ad10da03547d2871b05a653ac4c0408d97a6054c27682bb004a07ac0d6817b0386134c28185a90a6221b43b489ad172500960f5802505060234337815308ee01840d2c63d02e9023614183df03d614340d295a2804b0a0c012808c850707ac23f850d034a33fa046c08d0082054c0f58283040628e42768c7d029252041ef863d0c72568c3588f5b035a05ec26985030a6e3a2c1838bc317762fea012c50f004a1dbc0e2423b873614241e541eb80ca054c11d81eb1d6a0bc437483eb037e112a11dc2050b82088c11d42f185e21ae42818f9f17a63a7c510813f029e3ad4a40830903b20c5608686a90c7d0c2617886b90a1a11fc1c286750ea10bc639a80650e7a1c4c2768ebd18c62a7a111c5c70d1629920d2c745004a031c4878f1102a61d1c0a484ed04462a7c037820309162c4a012c4ed0e6a031c3a28ebd0df21aac37a83eb034a195c01291890406107428884771646489210dc28319fe054c184821b162a18e435c879505e21a1c225430999fe054c141817a83b31d2407d417b840605ec0cb84ed0c7a18e40478f5b0386134c35983df00de476a0e1c63d17a618e409f84ed0a26007c27e417b832e04fc0a78ebd09da143c0d280ad05ea070c34c817b0ede1d220e1c4ed0c722a520d6c90f0c7a05d4a7a41979db6118c5a841758c5206b4200817501b60e8c26084d1253a00040cb934925b234d429a41978ca619cc4ad843c82eb18a40d6840109da3af40ba81cb0ce20aec33981490ed21c646cb85290e3a23fc42493cb03b105d675e8629035a100432984ed1eb605240a7813f0612070c21184270cea11cc2fa871b255621f40b58175032d070e0d6862908023af42768f5b0292053c09f83090ca6535c020803d0406070c1548aff02222b1425a806f2385070e32981111daa194c0d6862908023af42768f5b0292053c09f830929ae0104101803d2b060ad40e181751c761c6c03784310da9070e1b08203029213b47ad81971d1614ec526419784063cf40e181968613194c276827f0116022415882af054a00b42348fa301d218b408881370862470c2e58c60835b004c0b381ac860f09fc0e142f189da0fac54a41c380ea16642768f5b0406063c5e18f3d19aa1e1c0e1846315ee191a176c5f30b2219d421e42898d5a11c211ec3f9209d08e62a28b7b170108de5cb871a83d70094a6041bd9d02282a061c3d7018505ee52f8bf517f2023c5f981f10e121682001c00321e5051e8be8969241d013660c9595031d012e35c8cf11bc901160f581ef148500fe75b8b6e802f283c192400b8296051c11e803f009a00540088045037a036c190800b276605ec3eb87ae8017013401f81bd01b6002c0a380171cf613a200bc04d0096011401f81bd01b6002c0a3823d0c7a3b2400b823310660bf41848ded25c22e8a022c14717b208f49b2823d257e013401f80db1f3e01140058147009608dc7648dfb14ba3c345544237809a00fc0a387ae8017051c11e80170256002c9a983270be21b3c4198bd88017051c5ec823d009600fc0268045002a036c19082370cde18f433a800b25a60d5415a4237809a00fc06d8147047a005c008846b2a1e08e42e386930caa19d44ff41bd828e2f62093cb5b0c7a049a0a3c03f00960a1c031827d0bd2184c2888147009600fc13e82870bd2018c11b8612828f011402580110026005400b823d007e09f414385e900c6184c14482b50232013401783790cf2051c17894fd050e09f42f480630c261b64113823f09d20ddc39282ed0e9603ec1c28b6f0bd606f2178c23d002e29920a3c227002e005400884a3028e2892144c2270552) (ReplayFast.packedGroup 6 0x43473b88b909d6023c882413b8f3207049e5867709d23e24283957d0045027e0a5847700e6141c28685110c7a1dbc1d1946708ee19bc33a844101f618e404f82b305520abc1bb92691c360d0c5f183fb0276058c6518fcb04221f8c3fd819119da29c40b789f5243a30547ee4191ab8233b204fc3a328ce03ec0c8809f1bc9064609b8f150afe055c47882ab0f663d9204fd46723da009c04f83cb1b0652a483540df83ea10ec314928100bf017c06f418d85620abc9f9417f874e0bec725416d83ae4ff20b5c13f10c504ce6c78428812f018c04b4131807a0254099412b819a1a8201fc025007e09cc0fc8511029a049cac8863f071650a4ad4403f807e00f40128273025602fc96195a88257009413980c70c7e2334ad4403f8256009401f827309da04c4a0983ef119a18fc1bc80c70a1e022c044854b0af904c6276802504e600fc307812b026211fc163860f04f213b43a588050116142415a8ab5132610e40b68436826318a475b842d180621f4383881d08661c6a095c02508fe09cc07d8ebd16de10b4ad4403f88fe1174012827301f63af4079803f16de10b40628077024e564437f8149062501a603486ec80ef0ec40f68a4e804703ec003c0231bf6001c7308041004a0a9416282af1a66172c1c484ed2b522a24a19816b026221ca011cdfb000e39840bf8dbb0c7a2e4c0128149054a0abc2e58023262e04dc64881af1165008e6fd8007292e34cc15785cb0712398415292f7004a13b4a8280a9066e063c50a8c18800f05fc2768dfb0256008c396802504fe063400380a900ee0cdc91340079bf60194012863d000e2f4c9858b6f062a1fc2003c72d09da0fac00383310446558a0c6c63d1bf6059c5b78b7100ee4c2c26984c90a2253a203bcd3309da37eca82804781523ab2011c12b1a6605fc2768dfb004a09fc03280470026008c0b38b6f16e204fc0a781e910c6541415a86df0e96063c77a82f5136a09d46bd40479bf604ac012827f00ca05fc0a485671a66095427680472a0a386c045802d01ce01dca1995a880ef34cc27694f5197e2dbc5b882451d5a05e4288850f146a1612023cdfb004a05fc27681e916de00fc31483ff0a821cd439e80772866011c194417f9bf60634158815302fd06366fd803d012a02fc0bc83b3035213b451c802d00e6039c0c882b10319064622e80ad066d0636203824482ff37ec032827f004904ae0a98dfa819f054c1c3406986060a7440c404b819e018c1a0831900c612b4012804b00d21a72025c63d042619cc1ee8f8900e614342c18721026e274402540cf829a13b4031867302363bf2065c70100c601a442c8219002a217c13b85e5068230cc095814d09da19cc2f3824105624c4c473863d0ce2054465684c526ee27ec0ec40698ce6195431e832d00c6046c03482cd28264aac23682a505560a4c6e88cef019e032c0eb8dce82d7339414a835882d3535452992568277370c11c41278bca00a2091c8fb04ba096c7cd411b8cda09ba089c5551b0e06f205ac0b5018e044a08cc05303ea06ca089c0b5022601cc00241138226155c5d780730169044e05a8073016a023c5368c0f08be30bc6098c0f17b629b4276805308a611441b082db17361954958832d1d2a02f41538ed118fa3eaa05ac113016a158458f85631809044e05a850d0a8502d608980b517aa299c31e82e71815044e589855f0c7a14345318bcf05ce300205acb330ab2166451f81f10a1e063c31e8b25163250343228503163a28fc592847f05be02d45884091865a01ee02988ea80db34ec360405383ea046408980530122052c093812300e6075409d863900da046c44e8df30caa0cac0b58db907da0a7c23b8a5102b501b60fa81190226014c03d8091029601b40eb85c30fb211ac387413b80a6044c08c813b0b8606ea09dc13b0c56031c31f413b812201b671c8123056a014c0fa819300da08d208dc2a902750246029811b023207d40b481930d1a024494d83a0812307d408c81690226046c04886cc82d305a40298113023205fc57981ba82ff05a409182b50766052c9c280da82d3049c089811b023201cc0fa8169113a0a540c8816b1e32504c1fe929b08fa0b920b4c2a9024e07d409dc2ab0c562b4a093c07b022604640fa8195024e18ac44e813b0a49049e08d81ab022649ac15a812380a64bca03dc14b00f605a4029811b023207d427680c70d724bcc94d868d0f5e3b2453881230532206c02f824305c1048e1b78113056a048c26f817e80a7052c10a818d00a608540a4828503aa046c73184ed024e07141c341279cc61b140938386831b04ec2848fc503190856118813b031a0854274417f82264d4c0bf88e084630524029828503ab3e7c09681d4842b052408d80c70d72014c08c807303ea0a1c14283a90276144c0ea80211bf6090c10a87310d9a1a540138c65071256ec64942158226046403984ed11d211da0eac113023213b4038927311d208520c6c4ed0cca211a029c05302260464031809080a7014c39840918b8656a2029c0c7031a01cc03181d703aa22cc0c88193023605ac0bc823f0232065427688a700a6024423a847f137d02468388ff50062382403e87b10f7a09440488db923f106360b5816903220654031811b00e62d240a481b508ba14f411882490fa62a2428495bb031909261b28c7b05ce)))) (q (q (ReplayFast.packedGroup 6 0xcfc0078007005618f4002832d06be016c0258153066e001c0158005065a18f41af805b09d6012c04e879900c61cb42768093004648940ed809f0932104424d883300060e9c1e382170479027ea2b886f021d024e2608001021a076c049405b80560014031863d0db257147dc83470a02142c274957d1c3e02740118ebd2962130443c810d03b5012e0318cf109d2070408f8c9f1902074c41a404585360b6c59b400f805619d431e866f0ea2001c25784ed000a018c11f8339008a143423b804b09ca0d440a9850302a24b44419805b09d2003c1c0944d13ba0af46ae91b0801f00ac33786750c7a001403182a5055e003c127813680b708aca09404b805619d400380450a1a001419c863d0cde1d4403193851d7a52c494b83a70982000402d844d00960ddc15e8e091979016e00884e9120e1c140818393057a07cc5c580430212329a022cf89000a001c01586390c7a018c0a9850d0a0605040a89467097e1f6c6a689fb084213a409b800e800f00ac31e84ed000a018c065866f0ede011402d8005005619bc33a83a300c6252c0a9815102c2027c069842b000e13a2022c005067e00ac0658675005618f407d8005065a063c6438ccb15222cfc3c480450ac602bc16d874f11b254642268c74819700ac1d1863d000a018c19f80cb02a6000cac18585022a252c28984f32866033a08ac02b0c7a0cb40fb815c80b7169402d40ff8672001206ac1b9037d032e10286b880570b141d1802b09ae0b12003c6310486277425b8d99048628dc4ee4005800a14340034005800a31da050c0d914b900160028009004a001c239809e800f02840038e928143001c015407b837e1d42036c0671061001e0a980a10196001c101867508ee0e1403d80d50c7208943b4814b0c7a02b419e928b03920fc41f6806d0b2a365c74592d306ed01b619e80ad00da0ad206ac0a1019611dc003820300f60e1433a8639044a13b41a082d504661c74634846f170d01ee15280fe800f01ec065867509da18e41c28341000e27fa03dc0cb0cea0e14276863910fa0f94003c07b02a6001a065c009014300148d1408f81c60e8a03dc45d00f600160a9800480f71174220800880b719d423b8dfd0afa18dc02d81150a25016e31b83ba8033016c3788028801f18e431e84ed25c2009c07d86750cde11dc2158019056252a42f1807b23da076c007871d0be6080a03dc581022a34a47cf830e80334b8423b8027084603ec8358d8323da27ec4c88cbc801f150c0ed83a70be61c72006c15300050026004800d000603ecac1800f29620e8c00c84e90772115c80d80b50002023a00cd4330a063f12007c009001a000c1a3863d001e080c68c8019286633747e28aff25d2146c28194f10d720282025c361009604da00cc4a10119003e004800d0006194cac180fb029618f43968197001e05441b08ded096a569471d400d82a60026012800929624a741d180fb1d92038c26b80b51f121304006400980f6036c27688330be6008c06586770f32006431e8f0d01f613a4a1995b508da0024147407b819619dc3cc80db003218e431e84ed0b82369403d802309424a2c40780d514d20bf4154810f826e4b8203dcba309da3b2415882af00f6043c61b8aa88197036c32a85ed011b008c27440199b7613b4288801902222d6c345821d011a071a047c0231f12024a025c29327da3374781400f816a0cb40078c0f17aa299c1dc81ef01a64f0c1c8400f816a0cb441a8ba0800f2e8c00180050e0a03ec05a863d2b062ed45d0800f008a2ebc34293b6800b000c32980fb0ce61c040a680630396046c3388487081a0014a098151107e012c274852318524f2c05a81a6800703ec19680030ce61c040a680630396046c33887050c7a0014025800708da01cc9e5853b1852018c21784490ada116c3c18a3e800f000c031804b01f6001431e8701090e19cc08d814d0396049c0038dd1016a03940198073043e1c84047404b8e020abc025408f80e633541bb91e88067316c988400781f6000c00280630e02217c2438673023605340e5959102960cb4276850d000e374405a80e5069236140258dd101f60d8415982a913f23cdc4158ffd172a466418082f901b22bf48434007855e032a002c0630ce6046ca5883a31f12038c0728dd10169000e04f813b08da03ec0a58663000613a432a8dc12b6a4e0c002800705620a945b88ffd059a09941348ba2800f13a4ada82b701f6406c203800910563ff47bb80072069002627482b327da39f48f44007880e2dc4415825313aa3ddc5ca9273210500162748dc10e5a052c9c294b107464a5c000821d1f12130480d8033095e00144bc800724b62c1416c4007860a4a7c82289610011001685490f3220e26bc7d84003813e04ec236814b000e1e540028513011e4e14a5892970002087426081a3097a0f4c73b828d1172000a047c005013e04ec23680fb004649cc5568203011e48945b780b505620e9a047c005013e008c7e280070f2a04ec289809d05a900160038791013e04ec236872d01f6140c237802324e613cc00294e929d63e843604005840605040a8872d244a001408983a71d0a0ac43a4400782a2027c09d846d01f619dc328863d000e2c2493980010792078427582030a0600146db40078c7a03ec0a5800729620e8c10e8f890982406c25e850f07a6) (ReplayFast.packedGroup 6 0xfbc2f0805d0eae2184024803b028643a2047c2ab1dda020e18b919880ff016403f8a21017101fe89e800300b2483c7fe89af244e4be415587af059a02b448f4059800641e489e82b72396095403f8059031e020c011861b0bee198c0fe92290496175c3f187ef25320e241c6882f05de051a041c059227a472c12a9079010602847fe4083804a016603f913d23960b7483c920f00b2008ca498c6080b3095415b805880ff44f48e5825505ba41e415b920f0db201fc041805980c208443f187eb25321ed41f9917d04e63ff402b80d900b1020e9079433227a0b748e582550db201fc041913d05ba472c12a86d900fe41e4907808f06963ff2047c1850a122ec46ec82e712d9020e8e5913d05ba095483c808314ba0b8c06c81851ff9020e12a82b700c208443f1929907e645f413980831ff901862eb80608107095402b80d9259501fe90792270046380203dc785031d01de39b8061812e48a2029c22926550126a0982b709da44f48be823f239609f4921920f07e61fd494c88130fc60eb4874800b00a6232c8d689212445010e09b85cf2b5100be6cd8bfb0c5200dc276802f0ce630b4062847f08f21e4c21284231086417c8e785e50bfe1bfc38a8fe72386061c7ef80b0805f00bc01bcbfb00622fec6cd80431b3605240428bfb0c52059c20084730cea19cc331842708461094276905f238e474401b85dd0c7a05d4730912704b21b64191883305da17c4294931100f623fa021c031084e10948e7847f0b56059c3148401004a13b482f8149010a06c40c18077085a0b3c11582a90512470c20f840e8063059ca7a402f97f6366c8e7905f1fce00c401780db0cde364c06c8021008656d427440439fce474420a8423238e00841328884805f3f9c31491d108f200bc42087ed1dba449c15782a50c7e470c66e80c7030e02c2017c41508460ef48e340139f12004c75e93850006023c01780b329620e8c94b84c100860124030828d20423f2412e8fea809302cc04e402f80263af49c283a3252e13044bc4013a9620e8c01780491d7a4a7407d8001270a000c25784c109a24a5c009807f225a1934049407fa4d2000c04f807f22ce020c8b4409f800642bc856808384ce024a03fc07f208e45848a4887504ce0f5c041407f954a190c8b285150a2e1fc48a9402f80924a7407d9385074619a47c49297296202cc25780e3002600bc8ae9157208a42a48ac84090c86453428a87f080933af4001820b009201fc1d180b301c6294203fc0030092082c32640498cd201241d1406b80060a1a024c20b1d7a03ec0018049016a0a1c07d8049016a038c2578035253a4e1400180b300c608343f587cd00d601fc042821b23b101fe03f90352206102449190f90e4a3ada03fc21b03be4232035c24703be424a024c4d101c60124001807f013e01ac93280b324b5027e92f80b324a501fe8f080b323b501ae33d85d709a2038c2578049253a248c39b87250fd2228435286d900d649648868177291901ae26880e301ca32ea024c0351d7a4a7407d8001270a000c2fb825f0baa027c33483a3095e134403f9297009201ac33d80ab0e6e3b5c7c040ab8416021407680ab1351027e12f85f704163af404ec0fb0006024e14380b480ff478c92280c3048d01ae024806b010a43d41eb822080d707ec4bb806b0fc5012602491df04424902035c39901d62a943ce805723ad01860918ef680a30144016405381ea0824028c86315e500ae03c819b07ce3194892401d962e0b5c523401b88360b3a008c5e900c63692006d2e70251001e0298d12800b48646e6917c80070034015800500c6004415893850556337427480030046054c1c0400380220aac66e800700a602f401580ad05660ac400280632b06194c31c80c709da19d400d851302a605041c08aaf0eda000c22180331371006e0158011000e014c05d9385056218e4002801b01a2007494086c0803b034400e865300c205fc21f401b805600440568653000e031c33a84410556337427480fb00a602f4159938505620014031958302f213b465088a7031e0e4c08185572a5a2244451811901ce018c25f8153074e0c7405b87050eba0e74395401180360044002800709da014410b88a71ee50146028802b0036001c31c82b51c823dca028c01b0022001c276800501a6014c0a0822d00b5006e01580070c72006c33a800500c6560c329801109da0aa41578cdd00a601ac1d1833f018e144c0a98aaf0eda01441c08033088901ae0a982a919ba001c1b782af0056006c33a86530022031c00283a7063a0ce42298ae68037001419c802b000a018c39695830022001c029801b00fe52bc03583c301260abc10b80e881270e9c168813d116501fe003802b003607d4329800500c620fc22983a3011901ae01584ed1066001c0298011018e00141e7846f0a0604b402d811d2ba615ec24e94e880b7014c22188b3042e0bea00dc37301be50ca008c01b000e00ac31c8011000700ac002833f000636f4068816d0d810046003802b000a006c03883a7054a03fc00e82af00fe285c03592ab0756004494b8639018e0cb419f807300a63dcc00181b7250204d429d83db0882016c0c78d4918b2166c0818893020e21ec62f93d11911016e4c88a9725622a2200dc01d003613b43508004801f11dc275400d801a00aa003c14b000a)) (q (ReplayFast.packedGroup 6 0x490c03380250292462c8a5827f00820abc15880e90a0e26b411d814f0b0a003c23b898303b100260048025002e018c7308ebd0be64bb47cf80670c7a13b400186391066012c01e9597257e0bfc0d683770256016a025c0170be613b4419863900120094031804b0e5a194c08895831d7a3e7c2088067029218f400180532b2e4afc17f81ad0c6a12e428194eb29d2053c02f4053802e002401280630096194c08895831d7a104403381490c7a52bc20c8ce1024a26ac35c8fcf0971012e32980090cea012c00b802500c6560c75e85f30822052431e84ed106607ac35684b902fa10ac33a8009002e3e7c27c802500c6560c75e85f325da019c329863d09da014c2d1805b0385014e00486530cea012c215863d1476149c38d40178012009403386530c7a13b400b8675085611cc75e804b011604fc38d84431a5212140b981db06ee04dc8f64017801200940318003002e09fa025c3e509f201b200bc6530012019c2768041029e04fc0518017294a07942cb4017802e0024020800309da052431e8aab02ea1e5a00bc009008200940318067027e194c276814f01461cb4ac18ebd029218f408080fd01f210c451982b1031a2b040ec40098006002403182850012005c2f992ed00e2018c329863d09da000c15782a5106600043ae8ce5115e00b493e8675009604dc73e809115e1012e9708034802f0024031806a8013194c00480030ce204bc10986270ee6005c945804a8013000c00484a10097004c06d40098ca6000c7e2941307864a2c0048675021501264a58c64807f3e941e58cf501b500f6001827f05521d7201acf93006a24aa01dc6ad106500d62748063006a18f400183312b2e318401e80730b3e14341bb9297061500d627480030662018c31e959718c200f407d803b006a327a01ec0fb09d211349f6867506de012a01dca8b08be327a01acc611cfa00d41488c80806b4ac468e402d800618e46e48e0d1dbd007e1bb813700f1004e10e801280334a74002c03f000a3eec14a8fc5003200b404c84f3244600f457f83c5061a007c01d913c803f48a40028019003e3ff401a82570bae08443f1880d0092014c45c90e880a7002c1044049a45219ec8d680ef05ed00f6002803f003200b4ad69374803300f4002802d065a01541368133007e014c66e8295052e10ec32f8005005a01247fe832d00aa09b489e806103421f8c43385e709da139c00c922900b2392c073805701ea03dc8d692230cfa125428a8d9080af0cb402a803f00a63374002802d04da44f42f384ed0cbe0a5c00c805724510166002802d0bce13b401f80530cbe337414b801924520cb402a826d227a002c02bd0e9117210449114053800a00b401f832d00a60156002802d007e012401d827c809337d4921403f805a001401e832d03a2007c25086ba807b000c8e5403b800a00b47cc8ffd00060ac415791cb20f246148f4402d8006472c01d802d05620a941579079233247a41c48a891832036415c8ffd1cc245f2016c03b005a0024001863d000a04e413f8de7295e3e7c7dc92bf0c6a01ea01dc02d0006472c3319227000a0adc7dd841905520a9483c91e9134a44f2016d227000a0eacad482b7007a41e4016800323963eec7e2826305520a948f4913d080e0e2410787e710120ba406c82b704c60e2410787e710120ba41c48c810cce18040c7850519b6514c6208892805b000cad48005244e00f483c8fbb1f8a00ec15b91cb073e2d34016913d050e09fcad7806704560b0c1c491e9007e00147dd806705263f14276895706ed00fe1408984805b0a8401691ca807b56a420c80048077001400f8bb104ca3ff2016d1e90712323a002c03b000a000c016803d0c7205ec01280da807b00ec00281ba8077001401d8063011900ee002808d007e00b4031920f1ffa08fc2768003012e48a401d913d04fa54a401a85e90db21bec37586e50ba219e47468fe88077000c8e5880705620a94157917d20f246648f480d907123072016c08d000b000c01691cb000a0ac483c803b1ffa09841a5403b800a4e540164005805a50cc15b920f047e00ec136827922fa23347fe805507e61fdc3f987b50ffe00f415192df000900f683c92eb296900ee01682b1241e0adc0168023007643a410b823f239641e401e826b22fa173c1f987f5104a0abc8f4860d071251b41b6403d80463ef47fe403ba44e177411f82b102e241e43c292290ba61824452929907e645f41358ffd25d60364040402da8660adc907913d00b200b491389af1ffa000c8e5803b029243a201dd2270c421f8c3fd808e805b01fc11f913d056e483c030802d239609c413d917d1ffa01544e0402da27a01fc3328059014e50cc907832d00763ff403b87e30ff60124016800b12b60aac15b9199059e07fcaae9218805b3ff489e8035047e015c03b87eb0f6a01f407080d703fa48a43f1880d00c2375c196827d03f60e542768f210eae00b401e800701ce04140a2820901ee235c07891ad244605a416186830622371c8cc828b02be0d143f08165075e1f440c48b3c80930adc14a809b010500f6914913d21d222e49118ffd006a08fc03b87eb0f6a01f407080d70fc62034196806100c613b47908757005a0554073810103f2235ca469547235a336c0ac84b7202a0c4408b859c807744f4030823f056e13b401e827322fa) (q (ReplayFast.packedGroup 6 0xaa001c0050041000600180130f2614440fc85072796000439c800b0036008c3b3867f2691002e003800f005a3c3400a8c608003000400b850d08f207e4039800b0c3a034cad44017803203ec00b8034800b0aa466e80048037000407940158006062a007c0030241003694583ec8013000c67492bf148a17cc96e89bc800f007c019802d000a000400180371de216b47a580131dea00a4017800d054a001c1578eb70c7e03241428cdd0c4e006c21f802703ae26f40c08009006900360168001006e3d2c0148ef5002638dc2d685a50066000c28680730a0e00341e78031002a003c0a49337004a2e14ae08e151185003e00080051dea16b42d28fef094a013c00793a106ee04dc00e4015802a002c9998fee806300cc002802d000214340178c6512ce0b02017c02d000200dc77a80131c6e1694001850d00e6141c018815701f600bc15991c2806f0004ad4800500023adc21d403380023bd47a5800505aa034c4684027800a000475b945d108a10fc0eb868e800b001400080268063278499b83e0804f32fc15f400980123f747628026800b00ac002402d8a22007a015c00108f100961bf81491fdd007610091ec8037000c00d801d295d008600095a8803f000422e847f000b004c002401d8006006c1178f9e803709fc0038284802f116c22c8a98802313b406a400f89da11a2003c001000e37e4000800727aa37a401a84170045001e000813f0082053c730802509da0224ad48051119a054c0a4800f088a37a475e82a5055e0b2c16687d503ae1d8c3b58bbf0e9a2734021800723863ab48f8400f812a00940a9814900820ab410380be801346cc8d583d71fc1001e00991ee8003001c220800109da000c31e863900260024031866d0ce207f409780250ed2036c3d780dd02f617a4056877310920dec236871d08361abc28593890552003c12681b51cfa0044664819f1479003e4df89d10cd500260038441001d001e31e80090036004c3298001002e10fc06881cf08e619cc2768003006a001c01281490116007400f819d11d9007e00e81790012194c0008017087e03342768003003619cc2398013006a001c01286a101ce08fc0a4807501f619d406881dd0182281c29d801f014e02b415883b50ea200b470d9581014a0e4c2f8877d00665664257808509ba449a00fc01d0012194c0008017087e13b4001801b0ce611cc0098035000e009404581490cea073c0ee8a07035e00b41578e3b014a01a44c38aaa803b00243298001002e10fc06684ed0006006c3398473002600d400380250d42022c0a4867503ba007410f8d9d155600b40f1401d8012006c3298001002e10fc066800309da19cc2398013006a001c78880250d4203ec33a802f02c600742878b6b0ea2076c7569232803b002400d86530002005c21f80cd000613b43398473002600d40038f1101f6058c017876f0226011c919400783ba001c4ad88f51e52044c72740178056002400d8003003a007c09c82a519ba008427682af012218a415880130cea19cc3298001002e140c2878c61168a56646d389f5015e0112015c0210036007c2768003003a04e415780910c52002400984730cea19cc32980011bfa044c3b78e4f139a00aa00fc003003619cc00484ed0c52109c00f801c8043002400d8013003a109c3148673000213b400180350042007e2cf8089046d0076012801b0ce6000c00e8ec902b6000400d8673006a004c00480fb0006007476480b51c9e008431484730cea194c27685811d76148c4e689ff00dd0076004801b0ce60004009803501f6000c010847309da0ac415782a513ea009c0488cdd07720e246688bdd1c9e09841318f2926960074597401b801200040018911001e03740d2400f806a00040098022801300d4009800f0006002409c80010cc603ec002867308ee513401083a50b4a02d48009231127e484a007c0090c72000400182a52962036c0078035003e37ec031866d0ce204bc2f4817b1afa1da44de801a803f0abc27680912962000433980270712519c15894b1000227d41578027054a18f409b8fa311de3c5406c9000801f52c400480032396000c0008673004200d2004c0031d7a002400782b1003e519c01b80fa803f19bc33a8e610072000c31c803108ee3af431e803b003e1abc0a494670a1a012200fc6390c7a19cc0018477055e3984018866f0cea00e403982a5000213b44198b930da21da41c181370292519c286801f171a066c632403b8d5a568a01cc00109da000c169803b015100c62768f5a8057005c630400f81f6002475e8003001e11dca338131006d003e00486731d7a13b43318003001e00ac0a4946703ce00c4651816304b2176441983df0152063a015c009026211da007c00908ee04c40048ebd001e519c0188ca2801f3af40048673004a08fc31e866f0cea000c13f86d900721f9c404800f00ca11dc2768663029200f401f82b7044e0494ada822b05d61a842868833071207e4039850701ce021c0cc858306ee00aa01fc1f900e60ddc15a816b257900f623b86750cde18e431e84ed089a040c0398017120e013439082db191632143868b36801f1b6400186750cde18e4276800f2b3100e61068887007241fa00bc003001f073454040099d7a000401a802300c60092000c4ed000618f40049273000200fc06d84fb09e6) (ReplayFast.packedGroup 1 0xf80070042000c2868001000a107c31d802b0cbe0042002c0010f26001431d802b0cbe504c634800d0dc20022002c0011fda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34404 : (runProg 6 (evenMask 217) (s34404,get4 s34404 0) p34404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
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
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h86 h88 h90 h96 h100 h102 h108 h114 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R Z6844 u34 34),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4640,Z7717,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z5295,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2664,Z5978,Z2664,Z2664⟩⟩,⟨⟨Z164,Z3733,(R Z7000 u34 34),Z164⟩,⟨(R Z1019 u88 88),(R Z4811 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2083,(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6155,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4028 u72 72),Z7151,(R u65 Z452 65)⟩,⟨Z1280,(R Z4893 u72 72),Z1280,Z1280⟩,⟨(R u108 Z2271 108),Z5648,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3117 108),(R Z6456 u34 34),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z688,(R (R Z4396 u26 26) u90 90),(R Z7358 u34 34),Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5177,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2398 u102 102),(R Z5794 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),Z6692,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z6871,(R u65 Z27 65)⟩,⟨Z939,Z4694,(R Z7747 u34 34),Z939⟩,⟨Z2002,(R (R Z5424 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u49 Z2717 49),Z6030,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,Z7041,(R u65 Z237 65)⟩,⟨(R u86 Z1107 86),(R (R Z4829 u72 72) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2125,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2125,Z2125⟩,⟨Z2982,Z6200,Z2982,Z2982⟩⟩,⟨⟨(R Z510 u90 90),Z4160,Z7221,(R Z510 u90 90)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨Z2327,(R (R Z5718 u96 96) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6541 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,Z4460,Z7470,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5224 u26 26) u90 90) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,(R Z5813 u102 102),Z2478,Z2478⟩,⟨Z3320,Z6732,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z6906,(R u65 Z64 65)⟩,⟨(R u24 Z971 24),(R Z4753 u72 72),Z7783,(R u24 Z971 24)⟩,⟨Z2030,(R Z5463 u96 96),Z2030,Z2030⟩,⟨Z2806,Z6066,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3859,Z7100,Z300⟩,⟨Z1155,(R (R Z4856 u72 72) u96 96),Z1155,Z1155⟩,⟨(R u108 Z2164 108),(R (R Z5564 u26 26) u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3025 63),Z6250,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4216 u100 100),(R Z7253 u34 34),(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5109 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2351,(R Z5746 u96 96),Z2351,Z2351⟩,⟨(R u118 Z3217 118),(R Z6568 u34 34),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4540 u96 96),Z7631,(R u15 Z731 15)⟩,⟨Z1791,(R Z5248 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z5843,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z6754 u34 34),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z6975,(R u65 Z115 65)⟩,⟨(R u24 Z987 24),(R Z4776 u72 72),Z7839,(R u24 Z987 24)⟩,⟨Z2046,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2046,Z2046⟩,⟨Z2855,Z6108,Z2855,Z2855⟩⟩,⟨⟨(R u24 Z370 24),Z3885,Z7124,(R u24 Z370 24)⟩,⟨(R u24 Z1199 24),(R (R Z4872 u72 72) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2181,(R (R Z5584 u26 26) u90 90),Z2181,Z2181⟩,⟨(R Z3092 u44 44),(R Z6311 u34 34),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4340,Z7280,(R u15 Z633 15)⟩,⟨Z1500,(R Z5149 u100 100),Z1500,Z1500⟩,⟨Z2367,(R Z5764 u100 100),Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6620,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4596 u102 102),Z7682,(R u79 Z753 79)⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5270 u100 100),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u49 Z2610 49),Z5903,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6808 u34 34),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z6849,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4656,Z7729,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z5306,Z1933,Z1933⟩,⟨Z2671,(R Z5992 u34 34),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z175 76),Z3741,Z7010,(R u76 Z175 76)⟩,⟨Z1023,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),Z1023,Z1023⟩,⟨Z2089,(R (R (R Z5536 u26 26) u90 90) u96 96),Z2089,Z2089⟩,⟨(R u113 Z2946 113),Z6160,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4038 u72 72),Z7157,(R Z481 u12 12)⟩,⟨(R Z1286 u90 90),(R Z4899 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5676 u102 102),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3127 63),(R Z6494 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,(R (R Z4412 u26 26) u90 90),Z7380,Z692⟩,⟨(R u24 Z1617 24),(R (R Z5208 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5798 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),Z6708,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z6884,(R u65 Z31 65)⟩,⟨Z949,Z4704,(R Z7753 u34 34),Z949⟩,⟨Z2009,(R (R Z5429 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6035,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z251,Z3797,Z7046,Z251⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z4838 u72 72) u96 96),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2133,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2133,Z2133⟩,⟨(R Z2991 u26 26),Z6207,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4178,Z7231,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5072,Z1392,Z1392⟩,⟨Z2338,(R (R Z5722 u96 96) u102 102),Z2338,Z2338⟩,⟨Z3196,(R Z6546 u34 34),Z3196,Z3196⟩⟩,⟨⟨Z715,Z4484,(R Z7578 u34 34),Z715⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5228 u26 26) u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u108 Z2493 108),Z5819,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3327,Z6737,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z6913,(R u65 Z68 65)⟩,⟨(R u24 Z975 24),(R (R Z4758 u72 72) u100 100),Z7797,(R u24 Z975 24)⟩,⟨Z2034,(R Z5473 u102 102),Z2034,Z2034⟩,⟨(R u63 Z2823 63),Z6072,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R Z7108 u34 34),(R u15 Z320 15)⟩,⟨Z1174,(R (R Z4860 u72 72) u100 100),Z1174,Z1174⟩,⟨Z2168,(R (R Z5570 u26 26) u90 90),Z2168,Z2168⟩,⟨(R u127 Z3050 127),(R Z6256 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4232,Z7259,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1470,(R (R Z5113 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2355,(R Z5750 u96 96),Z2355,Z2355⟩,⟨Z3222,Z6576,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4556 u100 100) u102 102),(R Z7644 u34 34),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R (R Z5258 u96 96) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2535 113),Z5849,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,Z6758,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,Z6981,(R u65 Z126 65)⟩,⟨Z998,(R Z4781 u72 72),Z998,Z998⟩,⟨Z2050,(R (R Z5518 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u24 Z2878 24),(R Z6130 u34 34),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3984 u72 72),(R Z7130 u34 34),(R u1 Z414 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z4876 u72 72),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2203,(R (R Z5598 u96 96) u100 100),Z2203,Z2203⟩,⟨(R u108 Z3100 108),(R Z6410 u34 34),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4354,Z7291,(R u79 Z647 79)⟩,⟨Z1516,(R Z5156 u100 100),Z1516,Z1516⟩,⟨Z2377,(R Z5774 u100 100),Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z6640,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4606 u102 102),(R Z7690 u34 34),(R u15 Z760 15)⟩,⟨Z1879,(R Z5274 u100 100),Z1879,Z1879⟩,⟨(R u113 Z2624 113),Z5918,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z6822,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,Z6857,(R u65 Z19 65)⟩,⟨(R Z887 u22 22),Z4668,(R Z7735 u34 34),(R Z887 u22 22)⟩,⟨(R Z1948 u54 54),Z5310,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2691,Z6007,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z7019,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z4819 u26 26) u72 72) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z6175,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4132,Z7171,(R (R Z485 u12 12) u26 26)⟩,⟨Z1344,Z5058,Z1344,Z1344⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5689,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3151 127),Z6520,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,(R Z4428 u96 96),(R Z7424 u34 34),Z702⟩,⟨Z1629,(R Z5212 u100 100),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5803 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),Z6720,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z6891 u34 34),(R u1 Z36 1)⟩,⟨Z960,Z4716,(R Z7763 u34 34),Z960⟩,⟨Z2016,Z5440,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6040,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3829,Z7052,(R Z268 u22 22)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R Z4848 u72 72),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2142,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2142,Z2142⟩,⟨(R Z3012 u114 114),Z6220,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z551 79),Z4196,Z7240,(R u79 Z551 79)⟩,⟨Z1401,Z5099,Z1401,Z1401⟩,⟨Z2342,(R Z5735 u96 96),Z2342,Z2342⟩,⟨(R Z3202 u54 54),(R Z6554 u34 34),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z719,Z4512,(R Z7593 u34 34),Z719⟩,⟨Z1773,(R (R Z5232 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2509 49),Z5827,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z6741,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3670,Z6928,Z87⟩,⟨Z979,(R Z4767 u72 72),Z7816,Z979⟩,⟨Z2038,Z5495,Z2038,Z2038⟩,⟨(R u127 Z2837 127),Z6090,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,Z7114,(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R (R Z4864 u72 72) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2173 108),(R (R Z5575 u26 26) u90 90),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3061 127),Z6270,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4252,Z7268,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1483,Z5125,Z1483,Z1483⟩,⟨Z2359,(R (R Z5755 u100 100) u102 102),Z2359,Z2359⟩,⟨(R u63 Z3234 63),Z6588,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4572 u100 100),(R Z7649 u34 34),(R u79 Z745 79)⟩,⟨Z1817,(R Z5262 u96 96),Z1817,Z1817⟩,⟨(R (R u113 Z2540 113) u114 114),Z5857,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3451,Z6767,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z6988,(R u65 Z130 65)⟩,⟨Z1005,(R Z4800 u72 72),Z1005,Z1005⟩,⟨Z2055,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2055,Z2055⟩,⟨(R u118 Z2896 118),Z6136,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4000 u72 72),(R Z7136 u34 34),(R u65 Z434 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4884 u72 72),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R Z2214 u44 44),(R Z5604 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3108,Z6418,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),Z4368,Z7336,(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),(R Z5161 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2384,(R Z5779 u100 100),Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6660,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4616 u102 102),(R Z7696 u34 34),(R u15 Z767 15)⟩,⟨Z1894,(R Z5278 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2635 113),Z5957,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,Z6830,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z6865,(R u65 Z23 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z4682,(R Z7741 u34 34),(R (R Z914 u90 90) u114 114)⟩,⟨Z1983,(R (R (R Z5420 u26 26) u90 90) u96 96),Z1983,Z1983⟩,⟨(R (R Z2697 u100 100) u114 114),Z6016,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7026,(R u65 Z226 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2115,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2115,Z2115⟩,⟨Z2965,(R Z6194 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z496 76),(R Z4148 u96 96),Z7181,(R u76 Z496 76)⟩,⟨Z1371,(R Z5063 u100 100),Z1371,Z1371⟩,⟨Z2312,(R (R Z5714 u96 96) u100 100),Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z6536 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4448,(R Z7446 u34 34),Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5219,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R Z5807 u102 102),Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z6727,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z6897,(R u1 Z41 1)⟩,⟨Z966,Z4724,Z7776,Z966⟩,⟨Z2025,(R Z5458 u96 96),Z2025,Z2025⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6054,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R Z273 u22 22),Z3847,Z7067,(R Z273 u22 22)⟩,⟨(R u24 Z1130 24),(R (R Z4852 u72 72) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5560 u26 26) u90 90),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R (R Z3017 u90 90) u114 114),Z6242,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4200 u26 26) u90 90),(R Z7248 u34 34),(R u76 Z593 76)⟩,⟨(R u76 Z1428 76),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2347,(R Z5740 u96 96),Z2347,Z2347⟩,⟨(R u118 Z3211 118),(R Z6559 u34 34),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z723,(R Z4528 u96 96),Z7611,Z723⟩,⟨Z1786,Z5241,Z1786,Z1786⟩,⟨(R u49 Z2515 49),Z5832,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z6748,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,Z6965,(R u1 Z100 1)⟩,⟨(R u24 Z983 24),(R Z4772 u72 72),Z7827,(R u24 Z983 24)⟩,⟨Z2042,Z5504,Z2042,Z2042⟩,⟨(R u127 Z2847 127),Z6102,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3879,Z7119,(R u24 Z365 24)⟩,⟨(R u24 Z1189 24),(R (R Z4868 u72 72) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2177 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z6290,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z620 15),Z4324,Z7274,(R u15 Z620 15)⟩,⟨Z1495,(R Z5145 u96 96),Z1495,Z1495⟩,⟨Z2363,(R (R Z5759 u100 100) u102 102),Z2363,Z2363⟩,⟨(R u63 Z3239 63),Z6602,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4580 u100 100),Z7667,(R u79 Z749 79)⟩,⟨Z1837,(R Z5266 u96 96),Z1837,Z1837⟩,⟨Z2594,Z5863,Z2594,Z2594⟩,⟨Z3458,Z6775,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z154,Z3718,(R Z6994 u34 34),Z154⟩,⟨Z1012,(R Z4806 u72 72),Z1012,Z1012⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z5528 u26 26) u90 90),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2912,Z6142,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4016 u72 72) u102 102),Z7145,(R u65 Z446 65)⟩,⟨(R Z1260 u26 26),(R Z4889 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2223 108),(R Z5621 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),Z6436,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z671,(R (R (R Z4380 u26 26) u90 90) u96 96),Z7350,Z671⟩,⟨Z1553,Z5166,Z1553,Z1553⟩,⟨Z2393,(R Z5790 u102 102),Z2393,Z2393⟩,⟨(R u127 Z3261 127),Z6671,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4632,Z7708,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1912,(R Z5284 u102 102),Z1912,Z1912⟩,⟨Z2652,Z5962,Z2652,Z2652⟩,⟨Z3506,Z6838,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z6845 u34 34),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4644,Z7719,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨Z2667,Z5984,Z2667,Z2667⟩⟩,⟨⟨(R Z165 u12 12),Z3735,Z7002,(R Z165 u12 12)⟩,⟨Z1020,(R Z4812 u72 72),Z1020,Z1020⟩,⟨Z2084,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6156,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R Z4032 u72 72),Z7152,Z455⟩,⟨(R Z1282 u90 90),(R Z4894 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5654 u96 96) u102 102),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3119,Z6460,Z3119,Z3119⟩⟩,⟨⟨Z689,(R (R Z4400 u26 26) u90 90),(R Z7359 u34 34),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5183,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2399 u102 102),(R Z5795 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3268 63),Z6699,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z6878,(R u65 Z28 65)⟩,⟨Z940,Z4696,(R Z7748 u34 34),Z940⟩,⟨Z2004,(R (R Z5425 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u49 Z2719 49),Z6031,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,Z7042,(R u65 Z238 65)⟩,⟨(R u86 Z1108 86),(R Z4834 u72 72),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2128,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2128,Z2128⟩,⟨(R Z2987 u26 26),Z6202,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z512,Z4168,Z7226,Z512⟩,⟨Z1388,Z5069,Z1388,Z1388⟩,⟨Z2329,(R (R Z5719 u96 96) u102 102),Z2329,Z2329⟩,⟨Z3175,(R Z6542 u34 34),Z3175,Z3175⟩⟩,⟨⟨Z712,Z4468,Z7471,Z712⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z5225 u26 26) u90 90) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2479 u44 44),(R Z5816 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3323,Z6733,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R Z6907 u34 34),(R u65 Z65 65)⟩,⟨Z972,(R (R (R Z4754 u26 26) u72 72) u90 90),Z7784,Z972⟩,⟨Z2031,(R (R Z5464 u100 100) u102 102),Z2031,Z2031⟩,⟨(R u63 Z2808 63),Z6067,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,Z7103,(R u15 Z305 15)⟩,⟨Z1167,(R (R Z4857 u72 72) u96 96),Z1167,Z1167⟩,⟨(R u108 Z2165 108),(R (R Z5567 u26 26) u90 90),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3037 63),Z6252,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4220 u102 102),(R Z7254 u34 34),(R u76 Z602 76)⟩,⟨Z1447,(R (R Z5110 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2352,(R Z5747 u96 96),Z2352,Z2352⟩,⟨(R u118 Z3218 118),Z6570,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4544 u96 96),(R Z7633 u34 34),(R u15 Z732 15)⟩,⟨Z1808,(R Z5249 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z5846,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z6755,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z6976,(R u65 Z116 65)⟩,⟨(R u24 Z988 24),(R Z4777 u72 72),Z7841,(R u24 Z988 24)⟩,⟨Z2047,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2047,Z2047⟩,⟨Z2859,Z6112,Z2859,Z2859⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z3918 u26 26) u90 90),Z7125,(R u24 Z372 24)⟩,⟨(R u24 Z1200 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2182,(R (R Z5585 u26 26) u90 90),Z2182,Z2182⟩,⟨(R Z3094 u44 44),Z6318,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4344,Z7282,(R u15 Z634 15)⟩,⟨Z1503,(R Z5151 u100 100),Z1503,Z1503⟩,⟨Z2368,(R Z5765 u100 100),Z2368,Z2368⟩,⟨(R u127 Z3250 127),Z6627,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4598 u102 102),Z7684,(R u79 Z754 79)⟩,⟨Z1871,(R Z5271 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z5907,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z6817,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,Z6850,(R u1 Z9 1)⟩,⟨Z864,Z4658,Z7731,Z864⟩,⟨Z1939,Z5307,Z1939,Z1939⟩,⟨Z2678,Z5996,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z181 76),Z3749,Z7012,(R u76 Z181 76)⟩,⟨Z1043,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z1043,Z1043⟩,⟨Z2095,(R (R (R Z5537 u26 26) u90 90) u96 96),Z2095,Z2095⟩,⟨(R u113 Z2947 113),Z6167,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4040 u72 72),Z7159,(R (R Z482 u12 12) u26 26)⟩,⟨Z1287,(R Z4900 u72 72),Z1287,Z1287⟩,⟨(R u108 Z2280 108),(R Z5677 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3128 63),(R Z6495 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R (R Z4414 u26 26) u90 90),Z7392,Z694⟩,⟨(R u24 Z1620 24),Z5209,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5799 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z6713,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z6886,(R u65 Z32 65)⟩,⟨Z950,Z4708,(R Z7755 u34 34),Z950⟩,⟨Z2010,(R (R Z5430 u26 26) u90 90),Z2010,Z2010⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6036,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z256,Z3799,Z7047,Z256⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4839 u72 72) u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2134,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2134,Z2134⟩,⟨Z2992,Z6212,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4180,Z7232,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,(R (R Z5088 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2339,(R (R Z5723 u96 96) u102 102),Z2339,Z2339⟩,⟨(R Z3198 u54 54),(R Z6547 u34 34),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z716,Z4500,(R Z7588 u34 34),Z716⟩,⟨Z1765,(R (R Z5229 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u108 Z2497 108),Z5820,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3328,(R Z6738 u34 34),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z6914,(R u65 Z69 65)⟩,⟨(R u24 Z976 24),(R (R Z4759 u72 72) u102 102),Z7799,(R u24 Z976 24)⟩,⟨Z2035,(R Z5477 u102 102),Z2035,Z2035⟩,⟨(R u63 Z2824 63),Z6076,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3869,Z7109,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R (R Z4861 u72 72) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2170,(R (R Z5571 u26 26) u90 90),Z2170,Z2170⟩,⟨(R u127 Z3051 127),Z6260,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4236,Z7262,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1471,(R (R Z5114 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2356,(R Z5751 u96 96),Z2356,Z2356⟩,⟨(R u118 Z3223 118),Z6578,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4560 u100 100),(R Z7645 u34 34),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R (R Z5259 u96 96) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2536 113),Z5853,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z6760,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z6982 u34 34),(R u65 Z127 65)⟩,⟨Z999,(R Z4782 u72 72),Z999,Z999⟩,⟨Z2051,(R (R Z5519 u26 26) u90 90),Z2051,Z2051⟩,⟨(R Z2880 u54 54),(R Z6131 u34 34),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3992 u72 72),(R Z7131 u34 34),(R u1 Z415 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4877 u72 72),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2204,(R (R Z5599 u96 96) u102 102),Z2204,Z2204⟩,⟨(R u108 Z3105 108),(R Z6411 u34 34),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4356,Z7331,(R u79 Z648 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5158 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2378,(R Z5775 u100 100),Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6650,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4608 u102 102),(R Z7691 u34 34),(R u15 Z761 15)⟩,⟨Z1880,(R Z5275 u100 100),Z1880,Z1880⟩,⟨(R u113 Z2632 113),Z5943,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6823,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z6860,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z4672,(R Z7737 u34 34),(R Z888 u26 26)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5311,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6008,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,Z7021,(R u1 Z213 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6186,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4136 u26 26) u90 90),Z7176,(R u76 Z486 76)⟩,⟨Z1364,(R (R Z5059 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5691,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3152 127),Z6531,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,(R Z4436 u102 102),Z7425,Z703⟩,⟨Z1659,(R Z5213 u102 102),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5804 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6721 u34 34),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z6893,(R u1 Z37 1)⟩,⟨Z961,Z4718,(R Z7765 u34 34),Z961⟩,⟨Z2019,(R (R Z5454 u96 96) u100 100),Z2019,Z2019⟩,⟨(R u113 Z2744 113),Z6042,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3830,(R Z7058 u34 34),(R Z270 u22 22)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2143,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2143,Z2143⟩,⟨(R (R Z3013 u90 90) u114 114),Z6231,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4197 u26 26) u90 90),Z7241,(R u79 Z555 79)⟩,⟨Z1403,Z5101,Z1403,Z1403⟩,⟨Z2343,(R Z5736 u96 96),Z2343,Z2343⟩,⟨(R Z3203 u54 54),(R Z6555 u34 34),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z720,(R (R Z4516 u96 96) u100 100),(R Z7594 u34 34),Z720⟩,⟨Z1774,(R (R Z5233 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2510 49),Z5828,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,Z6744,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z6931,Z88⟩,⟨Z980,(R Z4769 u72 72),Z7819,Z980⟩,⟨Z2039,Z5496,Z2039,Z2039⟩,⟨(R u127 Z2840 127),Z6091,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,Z7115,(R u79 Z346 79)⟩,⟨Z1181,(R (R Z4865 u72 72) u100 100),Z1181,Z1181⟩,⟨(R u108 Z2174 108),(R (R Z5577 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4314 u26 26) u90 90),Z7269,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1490,(R (R Z5139 u96 96) u102 102),Z1490,Z1490⟩,⟨Z2360,(R (R Z5756 u100 100) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z6590,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4574 u100 100),(R Z7651 u34 34),(R u79 Z746 79)⟩,⟨Z1824,(R Z5263 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2543 49),Z5859,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z6768,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z6991,Z139⟩,⟨Z1006,(R (R Z4802 u72 72) u96 96),Z1006,Z1006⟩,⟨Z2064,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2064,Z2064⟩,⟨(R u118 Z2897 118),Z6138,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4004 u72 72),Z7138,(R u65 Z437 65)⟩,⟨Z1235,(R Z4885 u72 72),Z1235,Z1235⟩,⟨(R u108 Z2217 108),(R Z5605 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),Z6422,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4372 u26 26) u90 90),Z7340,(R u79 Z659 79)⟩,⟨Z1536,(R Z5162 u102 102),Z1536,Z1536⟩,⟨Z2386,(R Z5783 u100 100),Z2386,Z2386⟩,⟨(R u127 Z3258 127),Z6662,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4620 u102 102),Z7698,(R u15 Z768 15)⟩,⟨Z1896,(R Z5280 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2636 113),Z5958,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,Z6832,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z6866,(R u65 Z24 65)⟩,⟨Z917,Z4684,(R Z7742 u34 34),Z917⟩,⟨Z1989,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1989,Z1989⟩,⟨(R (R Z2699 u100 100) u114 114),Z6018,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7031,(R u65 Z227 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2116,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2116,Z2116⟩,⟨Z2966,(R Z6195 u34 34),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z498 76),(R Z4150 u100 100),Z7182,(R u76 Z498 76)⟩,⟨Z1375,(R Z5064 u102 102),Z1375,Z1375⟩,⟨Z2318,(R (R Z5715 u96 96) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6538 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4452,(R Z7450 u34 34),Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5221,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u44 44),(R Z5810 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3316 u96 96),Z6728,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z6898,(R u1 Z43 1)⟩,⟨Z967,Z4726,Z7778,Z967⟩,⟨Z2027,(R Z5460 u96 96),Z2027,Z2027⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6062 u34 34),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3848,Z7071,(R u86 Z281 86)⟩,⟨(R u24 Z1133 24),(R (R Z4853 u72 72) u96 96),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R Z2158 u34 34) u44 44),(R (R Z5561 u26 26) u90 90),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3018,Z6244,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4204,(R Z7249 u34 34),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1429,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1429,Z1429⟩,⟨Z2348,(R Z5742 u96 96),Z2348,Z2348⟩,⟨(R u118 Z3212 118),(R Z6560 u34 34),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4532 u96 96),Z7617,(R u15 Z727 15)⟩,⟨Z1787,Z5243,Z1787,Z1787⟩,⟨(R u49 Z2518 49),Z5834,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,Z6749,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,Z6970,(R u1 Z102 1)⟩,⟨Z984,(R (R Z4773 u72 72) u96 96),Z7829,Z984⟩,⟨Z2043,Z5506,Z2043,Z2043⟩,⟨(R u127 Z2849 127),Z6103,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,Z3880,Z7120,Z366⟩,⟨(R u24 Z1190 24),(R (R Z4869 u72 72) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 Z2178 108),(R (R Z5581 u26 26) u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3073,Z6291,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z621 15),(R Z4328 u96 96),Z7275,(R u15 Z621 15)⟩,⟨Z1496,(R Z5146 u96 96),Z1496,Z1496⟩,⟨Z2364,(R Z5761 u100 100),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6604,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4584 u100 100),Z7669,(R u79 Z750 79)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5267 u96 96),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u49 Z2595 49),Z5865,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z6776,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3719,(R Z6995 u34 34),Z160⟩,⟨Z1016,(R Z4807 u72 72),Z1016,Z1016⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5529 u26 26) u90 90),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2920 49),Z6144,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4018 u72 72),Z7146,(R u65 Z447 65)⟩,⟨Z1273,(R Z4890 u72 72),Z1273,Z1273⟩,⟨(R u108 Z2224 108),(R Z5623 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),Z6446,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z679,(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7354 u34 34),Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5173,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2395 u102 102),(R Z5791 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3263 127),Z6672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4634,Z7711,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),Z5289,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2655,Z5964,Z2655,Z2655⟩,⟨Z3517,(R Z6839 u34 34),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z6847 u34 34),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,Z7722,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,Z5297,Z1926,Z1926⟩,⟨Z2669,(R Z5990 u34 34),Z2669,Z2669⟩⟩,⟨⟨(R Z166 u12 12),Z3738,Z7005,(R Z166 u12 12)⟩,⟨(R Z1021 u88 88),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2086,(R (R (R Z5534 u26 26) u90 90) u96 96),Z2086,Z2086⟩,⟨(R u113 Z2940 113),Z6158,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R Z4034 u72 72),Z7154,Z459⟩,⟨(R Z1283 u90 90),(R Z4897 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2274 108),(R Z5659 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3124,Z6466,Z3124,Z3124⟩⟩,⟨⟨Z690,(R (R Z4404 u26 26) u90 90),(R Z7361 u34 34),Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5186,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2400 u102 102),(R Z5796 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3269 63),Z6700,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,Z6880,(R u65 Z29 65)⟩,⟨Z941,Z4698,(R Z7750 u34 34),Z941⟩,⟨Z2006,(R (R Z5427 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6032,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7043 u34 34),(R u65 Z239 65)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z4835 u72 72),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2130,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2130,Z2130⟩,⟨(R Z2989 u26 26),Z6203,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,Z7227,(R u15 Z531 15)⟩,⟨Z1389,Z5070,Z1389,Z1389⟩,⟨Z2330,(R (R Z5720 u96 96) u102 102),Z2330,Z2330⟩,⟨Z3177,(R Z6543 u34 34),Z3177,Z3177⟩⟩,⟨⟨Z713,(R Z4472 u96 96),Z7473,Z713⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z5226 u26 26) u90 90) u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u108 Z2491 108),Z5817,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3324,Z6735,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z6910,(R u65 Z66 65)⟩,⟨Z973,(R Z4756 u72 72),Z7793,Z973⟩,⟨Z2032,(R Z5469 u100 100),Z2032,Z2032⟩,⟨(R u63 Z2814 63),Z6068,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,Z7106,(R u15 Z308 15)⟩,⟨Z1168,(R (R Z4858 u72 72) u96 96),Z1168,Z1168⟩,⟨(R u108 Z2166 108),(R (R Z5568 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3045 127),(R Z6254 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4224,(R Z7256 u34 34),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1452,(R (R Z5111 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2353,(R Z5748 u96 96),Z2353,Z2353⟩,⟨(R u118 Z3220 118),Z6572,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4548 u96 96),Z7639,(R u15 Z735 15)⟩,⟨Z1809,Z5251,Z1809,Z1809⟩,⟨(R u113 Z2533 113),Z5847,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z6756,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,Z6978,(R u65 Z117 65)⟩,⟨(R u24 Z989 24),(R Z4778 u72 72),Z7850,(R u24 Z989 24)⟩,⟨Z2048,(R (R Z5514 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u24 Z2866 24),Z6124,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z375,Z3954,(R Z7128 u34 34),Z375⟩,⟨(R u24 Z1201 24),(R (R Z4874 u72 72) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2187,(R (R Z5586 u26 26) u90 90),Z2187,Z2187⟩,⟨(R Z3096 u44 44),Z6322,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,Z7287,(R u79 Z645 79)⟩,⟨Z1504,(R Z5152 u100 100),Z1504,Z1504⟩,⟨Z2371,(R Z5768 u100 100),Z2371,Z2371⟩,⟨(R u127 Z3251 127),Z6631,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4600 u102 102),(R Z7688 u34 34),(R u79 Z755 79)⟩,⟨Z1873,(R Z5272 u100 100),Z1873,Z1873⟩,⟨(R u113 Z2622 113),Z5911,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z6818,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z6852,(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4660,(R Z7733 u34 34),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5308,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2680,Z5998,Z2680,Z2680⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3756,Z7016,(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1044 u22 22),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2104,(R (R (R Z5538 u26 26) u90 90) u96 96),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6170,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4044 u72 72),Z7167,(R (R Z483 u12 12) u26 26)⟩,⟨Z1341,(R Z4901 u72 72),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5678 u102 102),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 Z3140 63),(R Z6496 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R (R Z4416 u26 26) u90 90),Z7396,Z695⟩,⟨(R u24 Z1623 24),Z5210,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5801 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z6714,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z6889,(R u65 Z34 65)⟩,⟨Z951,Z4710,(R Z7756 u34 34),Z951⟩,⟨Z2013,Z5431,Z2013,Z2013⟩,⟨(R u113 Z2738 113),Z6038,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z260,Z3800,Z7049,Z260⟩,⟨(R u86 Z1119 86),(R (R Z4840 u72 72) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2135,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2135,Z2135⟩,⟨Z2997,Z6218,Z2997,Z2997⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4184,Z7234,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨Z2340,(R (R Z5724 u96 96) u102 102),Z2340,Z2340⟩,⟨Z3200,(R Z6548 u34 34),Z3200,Z3200⟩⟩,⟨⟨Z717,Z4502,(R Z7590 u34 34),Z717⟩,⟨Z1770,(R (R Z5230 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u108 Z2498 108),Z5823,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3345,Z6739,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z6916,(R u65 Z70 65)⟩,⟨(R u24 Z977 24),(R Z4764 u72 72),Z7804,(R u24 Z977 24)⟩,⟨Z2036,(R Z5478 u102 102),Z2036,Z2036⟩,⟨(R u63 Z2826 63),Z6079,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,Z7110,(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R (R Z4862 u72 72) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2171,(R (R Z5573 u26 26) u90 90),Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z6264,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4240,Z7265,(R u76 Z608 76)⟩,⟨Z1478,(R Z5116 u96 96),Z1478,Z1478⟩,⟨Z2357,(R (R Z5753 u100 100) u102 102),Z2357,Z2357⟩,⟨Z3226,Z6580,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z743 79),(R Z4564 u100 100),(R Z7646 u34 34),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5260 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2537 113),Z5854,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z6761,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z6985,(R u65 Z128 65)⟩,⟨Z1000,(R Z4783 u72 72),Z1000,Z1000⟩,⟨Z2052,(R (R Z5520 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u118 Z2886 118),(R Z6132 u34 34),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7133 u34 34),(R u1 Z421 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4879 u72 72),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2210 u44 44),(R Z5600 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3106,Z6414,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),Z4360,Z7332,(R u79 Z656 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5159 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2380,(R Z5777 u100 100),Z2380,Z2380⟩,⟨(R u127 Z3255 127),Z6651,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4610 u102 102),(R Z7693 u34 34),(R u15 Z762 15)⟩,⟨Z1885,(R Z5276 u100 100),Z1885,Z1885⟩,⟨(R u113 Z2633 113),Z5954,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z6826,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,Z6862,(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4676,(R Z7738 u34 34),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,(R (R Z5418 u26 26) u90 90),Z1977,Z1977⟩,⟨(R Z2695 u114 114),Z6014,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7023,(R u65 Z221 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6188,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4140,Z7177,(R u76 Z489 76)⟩,⟨Z1366,Z5060,Z1366,Z1366⟩,⟨Z2295,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6534 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4440,Z7437,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5215,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z6724,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z6894,(R u1 Z38 1)⟩,⟨Z964,Z4720,(R Z7767 u34 34),Z964⟩,⟨Z2022,(R (R Z5455 u96 96) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z6043,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3831,Z7060,(R Z271 u22 22)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R (R Z4850 u72 72) u96 96) u102 102),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2146,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u114 114),Z6232,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4198 u26 26) u90 90),Z7244,(R u79 Z556 79)⟩,⟨Z1412,(R (R Z5103 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2344,(R Z5737 u96 96),Z2344,Z2344⟩,⟨(R u118 Z3208 118),(R Z6556 u34 34),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z721,(R (R Z4520 u96 96) u102 102),(R Z7596 u34 34),Z721⟩,⟨Z1782,(R (R Z5234 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2511 49),Z5830,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6745,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z6940,(R u1 Z91 1)⟩,⟨(R u24 Z981 24),(R (R (R Z4770 u26 26) u72 72) u90 90),Z7820,(R u24 Z981 24)⟩,⟨Z2040,Z5499,Z2040,Z2040⟩,⟨(R u127 Z2841 127),Z6092,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3877,Z7117,(R Z349 u72 72)⟩,⟨(R u24 Z1187 24),(R (R Z4866 u72 72) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 Z2175 108),(R (R Z5578 u26 26) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3063 127),Z6280,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4316 u26 26) u90 90),Z7271,(R u76 Z612 76)⟩,⟨Z1491,(R Z5143 u96 96),Z1491,Z1491⟩,⟨Z2361,(R (R Z5757 u100 100) u102 102),Z2361,Z2361⟩,⟨(R u63 Z3237 63),Z6599,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4576 u100 100),Z7653,(R u79 Z747 79)⟩,⟨Z1825,(R Z5264 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2545 49),Z5860,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R Z6769 u34 34),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z6992 u34 34),Z141⟩,⟨Z1010,(R (R Z4803 u72 72) u100 100),Z1010,Z1010⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5525 u26 26) u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u118 Z2899 118),Z6139,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4008 u72 72) u96 96),Z7141,(R u65 Z440 65)⟩,⟨Z1247,(R Z4886 u72 72),Z1247,Z1247⟩,⟨(R u108 Z2218 108),(R (R Z5608 u100 100) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),Z6426,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4376 u26 26) u90 90),Z7346,(R u79 Z660 79)⟩,⟨(R u86 Z1546 86),(R Z5163 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2387,(R Z5785 u100 100),Z2387,Z2387⟩,⟨(R u127 Z3259 127),Z6663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4624,Z7702,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,(R Z5281 u102 102),Z1897,Z1897⟩,⟨Z2645,Z5959,Z2645,Z2645⟩,⟨Z3503,Z6835,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z6868,(R u65 Z25 65)⟩,⟨Z934,Z4688,(R Z7744 u34 34),Z934⟩,⟨Z1999,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1999,Z1999⟩,⟨Z2700,Z6027,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7033,(R u65 Z232 65)⟩,⟨Z1063,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1063,Z1063⟩,⟨Z2121,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2121,Z2121⟩,⟨Z2976,(R Z6196 u34 34),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z500 76),(R Z4152 u100 100),Z7184,(R u76 Z500 76)⟩,⟨Z1376,Z5065,Z1376,Z1376⟩,⟨Z2319,(R (R Z5716 u96 96) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6539 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4456,(R Z7452 u34 34),Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5222 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u44 44),(R Z5811 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,Z6730,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,Z6900,(R u65 Z62 65)⟩,⟨Z969,Z4732,Z7779,Z969⟩,⟨Z2028,(R Z5461 u96 96),Z2028,Z2028⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6063 u34 34),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3849,Z7074,(R u86 Z290 86)⟩,⟨(R u24 Z1136 24),(R (R Z4854 u72 72) u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z5562 u26 26) u90 90),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u63 Z3023 63),Z6246,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4208,(R Z7250 u34 34),(R u76 Z599 76)⟩,⟨(R u76 Z1430 76),(R (R Z5107 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2349,(R Z5743 u96 96),Z2349,Z2349⟩,⟨(R u118 Z3214 118),(R Z6566 u34 34),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4536 u96 96),Z7622,(R u15 Z728 15)⟩,⟨Z1788,Z5244,Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z5839,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z6752,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,Z6971,(R u1 Z104 1)⟩,⟨Z985,(R (R Z4774 u72 72) u100 100),Z7831,Z985⟩,⟨Z2044,Z5507,Z2044,Z2044⟩,⟨(R u127 Z2850 127),Z6104,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z367 24),Z3881,Z7121,(R u24 Z367 24)⟩,⟨(R u24 Z1191 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2179,(R (R Z5582 u26 26) u90 90),Z2179,Z2179⟩,⟨Z3082,Z6292,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z622 15),(R Z4332 u100 100),Z7277,(R u15 Z622 15)⟩,⟨Z1497,(R Z5147 u96 96),Z1497,Z1497⟩,⟨Z2365,(R Z5762 u100 100),Z2365,Z2365⟩,⟨(R u63 Z3247 63),Z6607,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4588 u100 100),Z7672,(R u79 Z751 79)⟩,⟨(R (R Z1840 u34 34) u44 44),(R (R Z5268 u100 100) u102 102),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u49 Z2597 49),Z5890,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z6783 u34 34),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3721,(R Z6997 u34 34),(R Z162 u12 12)⟩,⟨(R Z1017 u88 88),(R Z4809 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z5530 u26 26) u90 90),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u49 Z2921 49),Z6148,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4020 u72 72),Z7148,(R u65 Z449 65)⟩,⟨Z1274,(R Z4891 u72 72),Z1274,Z1274⟩,⟨Z2241,(R Z5624 u102 102),Z2241,Z2241⟩,⟨Z3115,(R Z6454 u34 34),Z3115,Z3115⟩⟩,⟨⟨Z682,(R (R (R Z4388 u26 26) u90 90) u102 102),(R Z7355 u34 34),Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5174,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2396 u102 102),(R Z5792 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,Z6690,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4636,Z7714,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),Z5291,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2658,Z5966,Z2658,Z2658⟩,⟨Z3519,(R Z6841 u34 34),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z6848,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4652,Z7727,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,Z5303,Z1928,Z1928⟩,⟨Z2670,(R Z5991 u34 34),Z2670,Z2670⟩⟩,⟨⟨(R Z167 u12 12),Z3739,Z7009,(R Z167 u12 12)⟩,⟨(R Z1022 u88 88),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2087,(R (R (R Z5535 u26 26) u90 90) u96 96),Z2087,Z2087⟩,⟨(R u113 Z2943 113),Z6159,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4036 u72 72),Z7155,(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1285 u90 90),(R Z4898 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5663 u100 100) u102 102),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3126 63),Z6491,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,(R (R Z4408 u26 26) u90 90),Z7379,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5189,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,(R Z5797 u102 102),Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z6707,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3604,Z6882,(R u65 Z30 65)⟩,⟨Z948,Z4700,(R Z7751 u34 34),Z948⟩,⟨Z2007,(R (R Z5428 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6034,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z247,Z3794,Z7045,Z247⟩,⟨(R u86 Z1110 86),(R Z4836 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2131,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2131,Z2131⟩,⟨(R Z2990 u26 26),Z6206,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4176,(R Z7228 u34 34),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5071,Z1390,Z1390⟩,⟨Z2331,(R (R Z5721 u96 96) u102 102),Z2331,Z2331⟩,⟨Z3184,(R Z6544 u34 34),Z3184,Z3184⟩⟩,⟨⟨Z714,(R Z4476 u100 100),Z7487,Z714⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5227 u26 26) u90 90),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u108 Z2492 108),Z5818,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3325,Z6736,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z6911,(R u65 Z67 65)⟩,⟨Z974,(R (R Z4757 u72 72) u96 96),Z7795,Z974⟩,⟨Z2033,(R Z5472 u100 100),Z2033,Z2033⟩,⟨(R u63 Z2815 63),Z6070,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z7107,(R u15 Z309 15)⟩,⟨Z1171,(R (R (R Z4859 u72 72) u100 100) u102 102),Z1171,Z1171⟩,⟨Z2167,(R (R Z5569 u26 26) u90 90),Z2167,Z2167⟩,⟨(R u127 Z3049 127),(R Z6255 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4228,Z7258,(R u76 Z605 76)⟩,⟨Z1453,(R (R Z5112 u26 26) u90 90),Z1453,Z1453⟩,⟨Z2354,(R Z5749 u96 96),Z2354,Z2354⟩,⟨(R u118 Z3221 118),Z6575,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4552 u96 96),(R Z7643 u34 34),(R u15 Z736 15)⟩,⟨Z1810,Z5254,Z1810,Z1810⟩,⟨(R u113 Z2534 113),Z5848,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z6757,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z6979,(R u65 Z118 65)⟩,⟨Z990,(R Z4780 u72 72),Z990,Z990⟩,⟨Z2049,(R (R Z5517 u26 26) u90 90),Z2049,Z2049⟩,⟨(R u24 Z2877 24),Z6128,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z406,(R Z3980 u72 72),(R Z7129 u34 34),Z406⟩,⟨(R u24 Z1202 24),(R (R Z4875 u72 72) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,(R Z5589 u102 102),Z2189,Z2189⟩,⟨Z3099,Z6347,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),Z4352,Z7289,(R u79 Z646 79)⟩,⟨Z1510,(R Z5153 u100 100),Z1510,Z1510⟩,⟨Z2375,(R Z5770 u100 100),Z2375,Z2375⟩,⟨(R u127 Z3252 127),Z6638,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4604 u102 102),(R Z7689 u34 34),(R u79 Z757 79)⟩,⟨Z1874,(R Z5273 u100 100),Z1874,Z1874⟩,⟨(R u113 Z2623 113),(R Z5915 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z6819 u34 34),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,Z6855,(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4664,(R Z7734 u34 34),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1946 u34 34),Z5309,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2682,Z6006,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z7018,(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,(R (R (R Z5539 u26 26) u90 90) u96 96),Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z6172,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4048 u72 72),Z7169,(R Z484 u26 26)⟩,⟨Z1343,(R Z4902 u72 72),Z1343,Z1343⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5681,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3149,Z6500,Z3149,Z3149⟩⟩,⟨⟨Z697,(R (R Z4420 u26 26) u90 90),Z7422,Z697⟩,⟨(R u24 Z1624 24),(R Z5211 u96 96),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z6719,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z6890,Z35⟩,⟨Z952,Z4712,(R Z7758 u34 34),Z952⟩,⟨Z2015,(R Z5432 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z6039,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,Z3823,Z7050,Z262⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z4845 u72 72),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2136,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2136,Z2136⟩,⟨Z3003,Z6219,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),Z4188,Z7235,(R u79 Z550 79)⟩,⟨Z1399,(R Z5091 u96 96),Z1399,Z1399⟩,⟨Z2341,(R Z5734 u96 96),Z2341,Z2341⟩,⟨(R Z3201 u54 54),(R Z6553 u34 34),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z718,Z4508,(R Z7591 u34 34),Z718⟩,⟨Z1771,(R (R Z5231 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2504,Z5824,Z2504,Z2504⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R Z6922 u34 34),(R u65 Z71 65)⟩,⟨Z978,(R Z4765 u72 72),Z7805,Z978⟩,⟨Z2037,Z5491,Z2037,Z2037⟩,⟨(R u127 Z2834 127),Z6088,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,Z7111,(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R (R Z4863 u72 72) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,(R (R Z5574 u26 26) u90 90),Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z6268,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4244,Z7266,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1480,(R Z5118 u102 102),Z1480,Z1480⟩,⟨Z2358,(R (R Z5754 u100 100) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6586,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4568 u100 100),(R Z7648 u34 34),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R Z5261 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2538 113),Z5855,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z6763,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,Z6986,(R u65 Z129 65)⟩,⟨Z1004,(R (R (R Z4799 u26 26) u72 72) u90 90),Z1004,Z1004⟩,⟨Z2054,(R (R (R Z5521 u26 26) u90 90) u96 96),Z2054,Z2054⟩,⟨(R u118 Z2888 118),Z6134,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7134 u34 34),(R u1 Z426 1)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z4883 u72 72),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R Z2212 u44 44),(R Z5603 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),Z6416,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R Z7333 u34 34),(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),(R Z5160 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2381,(R Z5778 u100 100),Z2381,Z2381⟩,⟨(R u127 Z3256 127),Z6659,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4612 u102 102),(R Z7694 u34 34),(R u15 Z766 15)⟩,⟨Z1893,(R Z5277 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2634 113),Z5955,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z6829 u34 34),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,Z6863,(R u65 Z22 65)⟩,⟨(R u86 Z902 86),Z4680,(R Z7740 u34 34),(R u86 Z902 86)⟩,⟨Z1978,(R (R Z5419 u26 26) u90 90),Z1978,Z1978⟩,⟨(R (R Z2696 u100 100) u114 114),Z6015,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,Z7024,(R u65 Z225 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2110,Z2110⟩,⟨Z2961,Z6191,Z2961,Z2961⟩⟩,⟨⟨Z492,Z4144,(R Z7178 u34 34),Z492⟩,⟨Z1369,(R Z5062 u96 96),Z1369,Z1369⟩,⟨Z2300,(R (R Z5713 u96 96) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6535 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4444,(R Z7444 u34 34),Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5218,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),Z6725,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z6895,(R u1 Z40 1)⟩,⟨Z965,Z4722,Z7770,Z965⟩,⟨Z2024,(R Z5457 u96 96),Z2024,Z2024⟩,⟨(R u118 Z2781 118),Z6050,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z272 u22 22),Z3842,Z7064,(R Z272 u22 22)⟩,⟨Z1129,(R (R Z4851 u72 72) u96 96),Z1129,Z1129⟩,⟨Z2155,(R (R Z5559 u26 26) u90 90),Z2155,Z2155⟩,⟨(R (R Z3016 u90 90) u114 114),Z6234,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4199 u26 26) u90 90),Z7245,(R u79 Z557 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5104 u26 26) u90 90) u96 96),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2345,(R Z5739 u96 96),Z2345,Z2345⟩,⟨Z3209,(R Z6558 u34 34),Z3209,Z3209⟩⟩,⟨⟨Z722,(R Z4524 u96 96),Z7604,Z722⟩,⟨Z1785,(R Z5237 u100 100),Z1785,Z1785⟩,⟨(R u49 Z2514 49),Z5831,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z6747,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,Z6945,(R u1 Z92 1)⟩,⟨(R u24 Z982 24),(R Z4771 u72 72),Z7822,(R u24 Z982 24)⟩,⟨Z2041,Z5503,Z2041,Z2041⟩,⟨(R u127 Z2846 127),Z6099,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3878,(R Z7118 u34 34),(R u24 Z359 24)⟩,⟨(R u24 Z1188 24),(R (R Z4867 u72 72) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2176 108),(R (R Z5579 u26 26) u90 90),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3068,Z6282,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4320,Z7272,Z618⟩,⟨Z1494,(R Z5144 u96 96),Z1494,Z1494⟩,⟨Z2362,(R (R Z5758 u100 100) u102 102),Z2362,Z2362⟩,⟨(R u63 Z3238 63),Z6600,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4578 u100 100),Z7656,(R u79 Z748 79)⟩,⟨Z1828,(R Z5265 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2550 49),Z5861,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z6772,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z148,Z3716,(R Z6993 u34 34),Z148⟩,⟨Z1011,(R (R Z4804 u72 72) u102 102),Z1011,Z1011⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R Z5526 u26 26) u90 90),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2910 u88 88),Z6140,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4012 u72 72) u100 100),Z7144,(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),(R Z4888 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2219 108),(R Z5615 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3112,Z6428,Z3112,Z3112⟩⟩,⟨⟨Z669,(R (R (R Z4378 u26 26) u90 90) u96 96),Z7349,Z669⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5164 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2390,(R Z5789 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3260 127),Z6664,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4628,Z7705,(R u79 Z788 79)⟩,⟨Z1911,(R Z5282 u102 102),Z1911,Z1911⟩,⟨Z2647,Z5960,Z2647,Z2647⟩,⟨Z3505,Z6836,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z6870,(R u65 Z26 65)⟩,⟨Z938,Z4692,(R Z7745 u34 34),Z938⟩,⟨Z2001,(R (R Z5423 u26 26) u90 90),Z2001,Z2001⟩,⟨(R u49 Z2713 49),Z6028,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,Z7035,(R u65 Z233 65)⟩,⟨Z1075,(R (R Z4827 u72 72) u96 96),Z1075,Z1075⟩,⟨Z2122,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2122,Z2122⟩,⟨Z2977,Z6198,Z2977,Z2977⟩⟩,⟨⟨Z503,(R Z4156 u102 102),Z7185,Z503⟩,⟨Z1381,Z5066,Z1381,Z1381⟩,⟨Z2326,(R (R Z5717 u96 96) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6540 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,Z4458,Z7467,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5223 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u44 44),(R Z5812 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,Z6731,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z6905,(R u65 Z63 65)⟩,⟨Z970,(R Z4751 u72 72),Z7781,Z970⟩,⟨Z2029,(R Z5462 u96 96),Z2029,Z2029⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6064 u34 34),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3854,Z7078,(R (R Z295 u72 72) u102 102)⟩,⟨Z1141,(R (R Z4855 u72 72) u96 96),Z1141,Z1141⟩,⟨(R u108 Z2163 108),(R (R Z5563 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3024 63),Z6248,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4212 u96 96),(R Z7251 u34 34),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1440 76),(R (R Z5108 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2350,(R Z5744 u96 96),Z2350,Z2350⟩,⟨Z3215,(R Z6567 u34 34),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R Z4538 u96 96),Z7629,(R u15 Z730 15)⟩,⟨Z1789,(R Z5247 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2530 113),Z5840,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z6753,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z113,Z3684,(R Z6972 u34 34),Z113⟩,⟨Z986,(R (R Z4775 u72 72) u102 102),Z7837,Z986⟩,⟨Z2045,(R (R (R Z5510 u26 26) u90 90) u96 96),Z2045,Z2045⟩,⟨(R u127 Z2852 127),Z6106,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3882,Z7122,(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),(R (R Z4871 u72 72) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2180,(R (R Z5583 u26 26) u90 90),Z2180,Z2180⟩,⟨Z3086,(R Z6310 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z632 15),(R Z4336 u102 102),Z7279,(R u15 Z632 15)⟩,⟨Z1499,(R (R Z5148 u100 100) u102 102),Z1499,Z1499⟩,⟨Z2366,(R Z5763 u100 100),Z2366,Z2366⟩,⟨(R u127 Z3248 127),Z6616,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4592 u102 102),Z7674,(R u79 Z752 79)⟩,⟨(R Z1843 u44 44),(R Z5269 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2598 49),Z5895,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z6792,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3722,(R Z6998 u34 34),(R Z163 u12 12)⟩,⟨(R Z1018 u88 88),(R Z4810 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z5531 u26 26) u90 90),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2926 49),Z6153,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4024 u72 72),Z7149,(R u65 Z450 65)⟩,⟨Z1277,(R Z4892 u72 72),Z1277,Z1277⟩,⟨(R u108 Z2269 108),Z5634,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3116 108),(R Z6455 u34 34),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z685,(R (R Z4392 u26 26) u90 90),(R Z7356 u34 34),Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5176,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2397,(R Z5793 u102 102),Z2397,Z2397⟩,⟨(R u63 Z3265 63),Z6691,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4638,Z7715,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),Z5294,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2661,Z5968,Z2661,Z2661⟩,⟨Z3521,(R Z6842 u34 34),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34404 ok34404)
