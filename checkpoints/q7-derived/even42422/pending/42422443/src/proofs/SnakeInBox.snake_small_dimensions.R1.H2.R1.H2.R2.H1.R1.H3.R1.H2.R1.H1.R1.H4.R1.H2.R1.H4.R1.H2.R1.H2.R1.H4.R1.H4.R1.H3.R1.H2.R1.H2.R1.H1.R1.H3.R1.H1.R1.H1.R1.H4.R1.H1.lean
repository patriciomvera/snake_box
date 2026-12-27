import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 127556637229126) (lf 90117)) (node (lf 3020234789) (lf 1008913531129298998) (lf 3020234789) (lf 3020234789)) (node (lf 127008023109831) (lf 105564793733166) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 7305676339897124077576) (lf 7181262891) (lf 7181262891))) (node (node (lf 9814001136677396004875) (lf 3424597) (lf 8707854095871248138296) (lf 9814001136677396004875)) (node (lf 59927477723179) (lf 1080977171206242382) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970752647314) (lf 123159932829786) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 132507124990184) (lf 9002812830075578630164) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 117657408552976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1062930883168428052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 1098979471933243428) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478164998020239958036) (lf 819747502097350696) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 35738221912093) (lf 7084369471799921393704) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 107763548586026) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3408183) (lf 129756465823826) (lf 1597579)) (node (lf 8486285992611741450374) (lf 981886984287633466) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772278987) (lf 100063611879478) (lf 15772278987) (lf 15772278987)) (node (lf 68726792429613) (lf 801715505831755784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11611021445) (lf 3318163) (lf 8707836083671761879100) (lf 11611021445)) (node (lf 131403384938639) (lf 138549404860500) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 9298122896727891165262) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 1098959680724140052) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 878301992559493136) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 9298140877041540218896) (lf 3825655849) (lf 3825655849)) (node (lf 12839492374438441861148) (lf 846770194809847850) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558109) (lf 134148203872292) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270359) (lf 878297596391964716) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 123156577386536) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 990902975072010314) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 8707709972986590625834) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 8560118010396182773810) (lf 13221666949)) (node (lf 101716168335497) (lf 981890282822516800) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 117660629778496) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091565) (lf 9003056017858387312648) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892722831) (lf 3309929) (lf 1098987168514834502) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1080987068958376032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 1080987063925211232) (lf 119311441748119) (lf 119311441748119)) (node (lf 16913441010) (lf 1098969576328445988) (lf 16913441010) (lf 16913441010))) (node (node (lf 14564139157) (lf 89619862323216) (lf 14564139157) (lf 14564139157)) (node (lf 32439015923739) (lf 102265050841116) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 14497079384) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 101166210285606) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269903) (lf 981891932693938220) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568160) (lf 7084369473998944649260) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 1099005865245966440) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 134152364916786) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 7969840217733447778360) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 15033720928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 119860592590926) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 101165002326036) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3252619) (lf 8707908156658962727000) (lf 87970662170760)) (node (lf 7852204053) (lf 756683907872915472) (lf 7852204053) (lf 7852204053)) (node (lf 12691900407449987498068) (lf 81370236092436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577650871) (lf 15570108452) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 927848736091652124) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 1008892084881096732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764448) (lf 990896933328093234) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056891) (lf 7231970444888118886438) (lf 1056891) (lf 1056891))) (node (node (lf 10805813393) (lf 981891932828155950) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 113261241024556) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 909801896485879816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 115461338054716) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 118760812511306) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 107214598504502) (lf 56628003282983) (lf 56628003282983)) (node (lf 963883583311200390) (lf 11677925422) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 97865662087176) (lf 15906726059) (lf 15906726059))) (node (node (lf 1663115) (lf 3424599) (lf 9003074058645175894072) (lf 1663115)) (node (lf 130304812884139) (lf 1135020368882270286) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610195) (lf 131956428636256) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 7969822183543728963604) (lf 1990771) (lf 1990771))) (node (node (lf 5704491029) (lf 3539327) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669491) (lf 9664659472) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 107764957872164) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 990895278289027108) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345243) (lf 864783498371137576) (lf 14832345243) (lf 14832345243)) (node (lf 8389107757) (lf 819747499211669544) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 1062957271447494724) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 115460130095146) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3359035) (lf 129756868477016) (lf 1089541)) (node (lf 31338833174565) (lf 1080966176089964602) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 8043645209526441345082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 8560117987306438590472) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1417361) (lf 3473761) (lf 8117459212916736180292) (lf 1417361)) (node (lf 1071961176664227982) (lf 1080981569252753494) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 981902372551442516) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 8117540251321749930004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 10939924496) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 6715371533333206204444) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 1044928579018416170) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 990910671452045348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 878304193461829676) (lf 221199) (lf 221199)) (node (lf 9298023808194401632412) (lf 927833887852838952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 134148203872319) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 1062942977796210730) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 7969840214434912895026) (lf 4764803079)) (node (lf 101166412513416) (lf 1080969474624847936) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 12885884992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 882786895388770324) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 3244397) (lf 1098989367538090058) (lf 13892706439)) (node (lf 7852204083) (lf 131952335061104) (lf 7852204083) (lf 7852204083)) (node (lf 118211661586583) (lf 12818907144) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 93463857414180) (lf 2023543) (lf 2023543))) (node (node (lf 14564139145) (lf 878294296783290396) (lf 14564139145) (lf 14564139145)) (node (lf 94905178124558541550600218) (lf 8265006121918684200988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 14764728412) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 11140726822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564823) (lf 1080971124496269356) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 7084387488397454164012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 7231790284410349322248) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 111063023042616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188959098322862084) (lf 3457359) (lf 7969876246530466807864) (lf 1188959098322862084)) (node (lf 102815948431499) (lf 1335416) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513271052884099088) (lf 138552290541646) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8855513644349823500462) (lf 9932767252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 7852040213) (lf 774698306382430224) (lf 7852040213) (lf 7852040213)) (node (lf 15034163414) (lf 9932890132) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077753) (lf 846774590507466788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 963877533110681628) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 6862963506918730334248) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 860290895269298232) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 9002857875967457067046) (lf 1007727) (lf 1007727))) (node (node (lf 1581217) (lf 878304194132918326) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 123156845821996) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 1044909887320260616) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3473693) (lf 129754989428796) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 14496235600) (lf 1335429)) (node (lf 127005338443943) (lf 12483584058) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 864791192066850870) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 9127460872) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3293529) (lf 8707755018878469062716) (lf 13624369291)) (node (lf 1433647) (lf 119857706909780) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 138554572243056) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679219) (lf 7969840197942238478356) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 119859854393379) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 981863889644453904) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 118753631862820) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 972885277557686308) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684894365) (lf 92369916166184) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187741) (lf 864783493069537320) (lf 106115557187741) (lf 106115557187741)) (node (lf 1597603) (lf 108864469598278) (lf 1597603) (lf 1597603)) (node (lf 2105473) (lf 129753781469226) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 134155183489116) (lf 2483200005)) (node (lf 57728185999399) (lf 1135009371618508858) (lf 57728185999399) (lf 57728185999399)) (node (lf 1810635) (lf 12482936890) (lf 1810635) (lf 1810635)) (node (lf 132507057873069) (lf 7748515291257270468616) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907479498884) (lf 3162467) (lf 7969939303522319876164) (lf 774704907479498884)) (node (lf 102816619585683) (lf 1135024766928781398) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 1135030259721961556) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 9003056024455457079316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376969) (lf 89619862028304) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023593) (lf 756690507358601244) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 12617244732) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 1099008059235991588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778255) (lf 13087637548) (lf 778255) (lf 778255)) (node (lf 516155) (lf 92367030485032) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1062964968028889170) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 101167015591986) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 7969903264829696196658) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1135014321366990912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 1080969471202066496) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 1044916484390027284) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784712) (lf 3375473) (lf 1098993765584617552) (lf 1224996691971784712)) (node (lf 3422855189) (lf 138549404860536) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571222) (lf 891817738707189768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 12616957988) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684649324680) (lf 878301993364799516) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103916399583387) (lf 117658213859356) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 15838576735) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664395965) (lf 129753513033766) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 1135014320024813612) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 8264979109117012951084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 120958627840056) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907719) (lf 3211601) (lf 1098979471933440056) (lf 9731907719)) (node (lf 6862972516324592599178) (lf 113260637093966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 16107044948) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 127553281785876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9297933711458680799248) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 828743701672427540) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943288) (lf 1044932977064558628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 14698373275) (lf 14698373275)) (node (lf 4094124061) (lf 774711500521963560) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 882810542942093372) (lf 942187) (lf 942187)) (node (lf 974943) (lf 1044926379995037734) (lf 974943) (lf 974943))) (node (node (lf 15101075617) (lf 927841589735833654) (lf 15101075617) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 8855364991469339918380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 6936723444023752441864) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473695) (lf 115461874925636) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 16375513168) (lf 1335431)) (node (lf 127005875364007) (lf 102265520816186) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 123157516910646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722712109) (lf 129751499767816) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1187979) (lf 3490139) (lf 7969939299124273365052) (lf 1187979)) (node (lf 11142328850567594819598) (lf 131952334995540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076869) (lf 1080977167783460942) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 8117450179329202356244) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 734172510832263184) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 1134986279256752144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 12819152934) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 1062958370958917668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345237) (lf 1008898686447255592) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021021) (lf 113260972589096) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 1098987173548294214) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 7969822195638356869162) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 6936804531906789441586) (lf 10000343173)) (node (lf 57727112224777) (lf 927847087293972544) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941701) (lf 138550948364346) (lf 1941701) (lf 1941701)) (node (lf 139104396091621) (lf 1044909887320621064) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3342691) (lf 9002983993249698086980) (lf 5301985295)) (node (lf 837769598262853778) (lf 1080983770423492698) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 981902374564741206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 846767993437601828) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458901) (lf 981874338628845584) (lf 12416458901) (lf 12416458901)) (node (lf 12953526441) (lf 8264916049926136627228) (lf 12953526441) (lf 12953526441)) (node (lf 16980353181) (lf 13556768842) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 7453250308979743342630) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 107213927120940) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 1080956277599633448) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 1062968266563772504) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 11946033202) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 9002983983354093436978) (lf 11208351879)) (node (lf 25841543503883) (lf 1597524) (lf 25841543503883) (lf 25841543503883)) (node (lf 1071978770998018190) (lf 9298167925027583557696) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 7748380189865518874644) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3482023) (lf 9002984000946279481426) (lf 10035389081661512728584)) (node (lf 4094107669) (lf 8264843985735028801552) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348821) (lf 990866691188293640) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 655396) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 878307490923020316) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 10469965852) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 860290894866645042) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345000124) (lf 6936804525309719674918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346513) (lf 13087653934) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 8043645201829859950636) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 828737101985251336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 107764756545596) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11342585993) (lf 3342673) (lf 8117540271112959230008) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 981897979403911246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 123159664394326) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 7231925398996240449556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 864770298930003984) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 101160438923300) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164982626875818004) (lf 107212853674012) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68723570860061) (lf 8855211866882985787432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1044940129527726140) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 9003056034351061729318) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 963877534855512118) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 9298122878036193493036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957033566376) (lf 9002758780282980319240) (lf 131957033566376) (lf 131957033566376)) (node (lf 3195173) (lf 129755526299716) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 129755660517446) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1080963977066709046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151111) (lf 864786791604420654) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 7453250292487068925960) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 3539285) (lf 9003002001051137835064) (lf 1171595)) (node (lf 59927477723173) (lf 1080977173353726030) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 131956025983066) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663541484) (lf 7231952420594004721684) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 119856431841296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1098983322371915796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 882808885621522468) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361557) (lf 878301994170105896) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311917) (lf 100066832859176) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 972885278027612228) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 108863060230186) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3424567) (lf 134154512400466) (lf 1335443)) (node (lf 8486322021408760414342) (lf 981891933633462330) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1135007169977974838) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314408036) (lf 7969795155348894924808) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187973) (lf 3375457) (lf 9002983988851651575868) (lf 1187973)) (node (lf 855780147877691534) (lf 138551552344148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 1008919574282502222) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 7969939277134040809492) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 837759150552727568) (lf 14429642899) (lf 14429642899)) (node (lf 8120639543) (lf 1008885489422041104) (lf 8120639543) (lf 8120639543)) (node (lf 12839492372788973043740) (lf 891817740988891178) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366109) (lf 972892974139195428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 819749701120606252) (lf 270351) (lf 270351)) (node (lf 864795044787617948) (lf 131952670539816) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693605) (lf 1044946171204460618) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 9002857878166480322602) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3547567) (lf 9002839868166017318962) (lf 1105927)) (node (lf 128105521160359) (lf 981891934036115520) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 119859653066816) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177901) (lf 9932406804) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222795) (lf 3342697) (lf 8117513257211776352326) (lf 11745222795)) (node (lf 4094107699) (lf 123158389522528) (lf 4094107699) (lf 4094107699)) (node (lf 135804250415303) (lf 105012487553032) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443654372) (lf 11408850980) (lf 16443654372) (lf 16443654372))) (node (node (lf 12416458889) (lf 1134996725959720976) (lf 12416458889) (lf 12416458889)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 14496292952) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 103365233573926) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564827) (lf 1008900885470511148) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 100067101294636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 666607514057605128) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 103366441533496) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 8560136028093227171896) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 15033983072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 123159127523406) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 103364025614356) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3375481) (lf 9003056061838852423768) (lf 1204243)) (node (lf 4093943829) (lf 756683910288834576) (lf 4093943829) (lf 4093943829)) (node (lf 1549291054346977364) (lf 747678908379611156) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1112522164304265398) (lf 15838576676) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537361547) (lf 89620667334684) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 85769960718364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 1044940128856637490) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056887) (lf 846767994779959334) (lf 1056887) (lf 1056887))) (node (node (lf 12953329821) (lf 1008913530592428078) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 11543412780) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 74772159692808) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 118759872987196) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 129755928952906) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1135007172595253302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 138550143057966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 101164197019656) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3490135) (lf 7748515319844572790844) (lf 11476787339)) (node (lf 15906218155) (lf 117653516222499) (lf 15906218155) (lf 15906218155)) (node (lf 48933972369429) (lf 15033368672) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986913395) (lf 8117396136133673811988) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 89619861889040) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 138548129792016) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 107758515421220) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 1044938474622779428) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 11275624488) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107741) (lf 102265856147496) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 1098986074036666436) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 118758665027626) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 134154915053656) (lf 1409359877)) (node (lf 22542605918217) (lf 1080971125435793466) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906463941) (lf 8265006138411358617658) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314358828) (lf 7969840191345168711688) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1286277) (lf 3490145) (lf 9002902928456405270596) (lf 1286277)) (node (lf 8781505959233624260750) (lf 1080981571400237142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1008923970718318676) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 8707836061681529323540) (lf 2007157) (lf 2007157))) (node (node (lf 10134659209) (lf 13087408144) (lf 10134659209) (lf 10134659209)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 12819251250) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 1098997064119549988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778267) (lf 864785697394393132) (lf 778267) (lf 778267)) (node (lf 1135011022429847708) (lf 981877083783987240) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906709733) (lf 134153237332048) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 8117540263416377835562) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 8117414167024857743410) (lf 2617434119)) (node (lf 127555698237606) (lf 1080971125838446656) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 138551351017536) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484269) (lf 81369229459476) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892968591) (lf 3309933) (lf 9002956974950468698186) (lf 13892968591)) (node (lf 4094058533) (lf 131954482544752) (lf 4094058533) (lf 4094058533)) (node (lf 135804116164759) (lf 860285394489851912) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147507) (lf 1062942977795899428) (lf 8121147507) (lf 8121147507))) (node (node (lf 828750302433935496) (lf 774708756574732316) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916399648939) (lf 9298023790048298139676) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 15570821224) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 118758396592166) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564815) (lf 94568939716652) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 102266124582956) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 666607517010395144) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 12348686392) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 9002893914660080746552) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1597560) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756624) (lf 14362001492) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1974385) (lf 115458653700116) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3539321) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966112292) (lf 8264916043329066860560) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 882803388063301668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 981874339434151964) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 7084324435803647606824) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 882810542673657912) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 7748515307749944885286) (lf 1007711) (lf 1007711))) (node (node (lf 1843361) (lf 864791194952532022) (lf 1843361) (lf 1843361)) (node (lf 1459221260487139394) (lf 131952938975276) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404841) (lf 1098953083654012936) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490077) (lf 134153036005436) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 14764703824) (lf 1597573)) (node (lf 100616656707719) (lf 13087752250) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081278475) (lf 9298023804341949300790) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224444023324234301610) (lf 118756383326216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3359067) (lf 7969903270327254335548) (lf 13624500363)) (node (lf 25841409253391) (lf 119859854393428) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 16912449656) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 9002857866071852417044) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 119857706909763) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1008885487811330064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 120952655151140) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 1044942872669356068) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832378013) (lf 107213658685480) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 990900776048754758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 134151828045866) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 129757942218856) (lf 4630683653)) (node (lf 57727112241161) (lf 1135014320964337722) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941707) (lf 123157785346106) (lf 1941707) (lf 1941707)) (node (lf 16980484331) (lf 9002893888271801679880) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3228003) (lf 8117513256112264724548) (lf 1171471)) (node (lf 133603213631667) (lf 1008926174237950042) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254343) (lf 131949449314388) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389599349) (lf 11140382756) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563860617) (lf 107212048072720) (lf 14563860617) (lf 14563860617)) (node (lf 106115288719529) (lf 9297915703657241051164) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980386013) (lf 13154902084) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 93469628776486) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572614215221262) (lf 927836092177694764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 1134999473396285480) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 1098993765584617535) (lf 15906676933) (lf 15906676933)) (node (lf 1157563658807279808) (lf 103366038880306) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1098976173398556722) (lf 10134560903)) (node (lf 127555698237576) (lf 13825761358) (lf 127555698237576) (lf 127555698237576)) (node (lf 1071978770998051014) (lf 105561170018368) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 1098959680723779604) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728584) (lf 3408241) (lf 1098997064119550032) (lf 10035389081661512728584)) (node (lf 7852154917) (lf 138551552344184) (lf 7852154917) (lf 7852154917)) (node (lf 9076798002144061472918) (lf 909832137216704520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896983) (lf 13153894436) (lf 7986896983) (lf 7986896983))) (node (node (lf 972878685320429704) (lf 837759151358033948) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 138001394393259) (lf 119857237147676) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537232) (lf 16376127604) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104127525053) (lf 134151559610406) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830097) (lf 878301994572759086) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151776) (lf 9297996777246626889772) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 747672307484622856) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 127555697705016) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11342520455) (lf 3244369) (lf 7969939296925250109496) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 113262784577614) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 983124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 129752305074196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 100065222246416) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 860290892853379092) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 1098976173398310948) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 1080953531236483100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 7895981175048344272936) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 891817742196850748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 1062940778772955174) (lf 909407) (lf 909407))) (node (node (lf 1335331) (lf 927848737836482614) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1008900880974118956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 747672310303211528) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490079) (lf 118760409858116) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 118761349382226) (lf 1597575)) (node (lf 127005875298439) (lf 107214866645050) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328519691862294538) (lf 131953610063926) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792478765) (lf 134149546344456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286283) (lf 3539291) (lf 9002956967253887303740) (lf 1286283)) (node (lf 96218744414351) (lf 131954482479188) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672078421) (lf 113257751412814) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 756694357259911184) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 8265105194513416765456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 12819185706) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1062960569982205988) (lf 2072701) (lf 2072701))) (node (node (lf 14832607389) (lf 1080971124227833896) (lf 14832607389) (lf 14832607389)) (node (lf 106115557073053) (lf 11274977320) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258181) (lf 111063492853834) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 8117396148228301717546) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 7231952437086679138354) (lf 13221568645)) (node (lf 57728185999369) (lf 927848738507571264) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941725) (lf 981886981401952314) (lf 1941725) (lf 1941725)) (node (lf 16175177957) (lf 1062924286098538504) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3424615) (lf 9003002007648207601732) (lf 9731956875)) (node (lf 1089973376620322978) (lf 1135026963804553306) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 9298140915524447191126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389332) (lf 91264834125860) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14563942549) (lf 981891930814890000) (lf 14563942549) (lf 14563942549)) (node (lf 105565532897448) (lf 9297933718055750565916) (lf 105565532897448) (lf 105565532897448)) (node (lf 1135030266232520860) (lf 655423) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245757) (lf 765703201487142950) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564833) (lf 963864889196724268) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 1134999473396580392) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 1044956066809110620) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 118759201898546) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 9003001997752602951730) (lf 13355835527)) (node (lf 58827026571307) (lf 14362632278) (lf 58827026571307) (lf 58827026571307)) (node (lf 8781650092016033906830) (lf 1135012667536113728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 9002758786880050085908) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023081257508872) (lf 3506545) (lf 9003002015344788996178) (lf 1225023081257508872)) (node (lf 7852236857) (lf 9297861653864642740240) (lf 7852236857) (lf 7852236857)) (node (lf 66526426882133) (lf 1062954524547579912) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 14093533220) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 10940022812) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 138548935098396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471083827036192) (lf 882810542271004722) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513899808129212) (lf 828753596270444582) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509830161) (lf 927848737299611694) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 846751500763168776) (lf 1908841) (lf 1908841)) (node (lf 3424531) (lf 108864268189756) (lf 3424531) (lf 3424531)))) (node (node (node (lf 756683911430455428) (lf 3162451) (lf 8560262128882793775160) (lf 756683911430455428)) (node (lf 1417261) (lf 981897981551394894) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 131955757547606) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303419347177) (lf 801722102901522452) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 990873288258060308) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 972878680487821348) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 1134996726765027356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 774711502937882664) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1062954528037240892) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 97867943788586) (lf 2105583) (lf 2105583))) (node (node (lf 1368227) (lf 981884785264377910) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 9298140892434703007788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 93467615510536) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 134153572876356) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3375401) (lf 134153707094086) (lf 155655)) (node (lf 1368103) (lf 1080971125167358006) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 11677630510) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 765686708812726280) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269899) (lf 3359063) (lf 8707908139066776682552) (lf 1269899)) (node (lf 1351139265865949226) (lf 113262784872526) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 51133264076883) (lf 14630715482) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541480) (lf 828743700665794580) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946329107) (lf 3473791) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 123154966773776) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1564708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 103359462211620) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 837761900606865448) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 819747496795750440) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 111062083518506) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3506487) (lf 120960775323736) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1008908582051905594) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 105565599039546) (lf 15772377291) (lf 15772377291)) (node (lf 13429734148749317144620) (lf 8707664918298619166728) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119761) (lf 3408225) (lf 9003002003250161090620) (lf 11611119761)) (node (lf 1071961176664260774) (lf 981902379597906006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 9298167932724164952142) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 8117513229723985657876) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 878304191582781456) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 9298167898639304491024) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441811996) (lf 909820589593149482) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366077) (lf 990907372917112868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 878301994438541356) (lf 778273) (lf 778273)) (node (lf 1135012671898730668) (lf 11275272232) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564549) (lf 1062960569982378058) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 8707755008982864412714) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 7231970451485188653106) (lf 1543577607)) (node (lf 128104447402121) (lf 1008911880586788928) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 123158187999296) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 801722100888141844) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3178861) (lf 9002956972751445442630) (lf 13892706443)) (node (lf 3825623077) (lf 1135030262339436640) (lf 3825623077) (lf 3825623077)) (node (lf 119311441649815) (lf 74773166325768) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908754148) (lf 846770192460890148) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14563942537) (lf 1135014318145765392) (lf 14563942537) (lf 14563942537)) (node (lf 94905178124558541550665770) (lf 105563585773596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 14967046232) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 107763280150566) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826971) (lf 1008913530458210348) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 819749695819005996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563847118569510) (lf 81372987424776) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326211) (lf 107764488110136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3359055) (lf 9002857885863061717048) (lf 1122313)) (node (lf 102816082665643) (lf 16107462768) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513271053890756686) (lf 131955220676686) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911023) (lf 107762072190996) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3424633) (lf 9003074076237361938520) (lf 1543675923)) (node (lf 7852236837) (lf 6715389541134645952528) (lf 7852236837) (lf 7852236837)) (node (lf 1549304248956297300) (lf 765693306889125908) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 66528440295481) (lf 16375513124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550643867) (lf 107212853379100) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 9298167905236374257692) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1062954527366152242) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 8117414160427787976742) (lf 1056863) (lf 1056863))) (node (node (lf 15100813469) (lf 1080971124630487086) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 117659287601196) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 972852292208590856) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375389) (lf 120958896275516) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 134153975529546) (lf 1138821)) (node (lf 100617059377319) (lf 1135014320695902262) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 103363220307976) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3211609) (lf 7969876248729490063420) (lf 13624270987)) (node (lf 15906349229) (lf 117658683621460) (lf 15906349229) (lf 15906349229)) (node (lf 51132995625029) (lf 138553498501216) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255348851) (lf 8560117993903508357140) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312403) (lf 105564055560256) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 927820693713305616) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 111057050353700) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 1098981670956531748) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813397) (lf 13087604776) (lf 10805813397) (lf 10805813397)) (node (lf 68723570745373) (lf 837761895305265192) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 909835989198389318) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 120957688315946) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 127558113624156) (lf 2483101701)) (node (lf 57727112241189) (lf 102265521111098) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663173) (lf 9298023806540972556346) (lf 1663173) (lf 1663173)) (node (lf 139104396091627) (lf 8560136001704948105224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1417349) (lf 3514795) (lf 9002920942854914785348) (lf 1417349)) (node (lf 3959873587) (lf 117660831383638) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 1080981565829988436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 9002983966861419020308) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416376981) (lf 927831143100301328) (lf 12416376981) (lf 12416376981)) (node (lf 8120705081) (lf 92369446043676) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 12819300408) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419772) (lf 1062977062656868388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 878307491996762156) (lf 188431) (lf 188431)) (node (lf 1135012671898615964) (lf 1008898681950863400) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16443580645) (lf 972892974609006674) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 9002983978956046925866) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 9002857882564526833714) (lf 4764917767)) (node (lf 127554691580040) (lf 105564055994432) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 981890277923520576) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 945837291111481364) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 8117540281008563880010) (lf 7600842263877932630150)) (node (lf 4094058517) (lf 1135039058432458864) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002144061571270) (lf 860290892048072712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 11945787428) (lf 8121147495) (lf 8121147495))) (node (node (lf 972865490509791368) (lf 878296495806578716) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399648923) (lf 113260167282716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 15570108511) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 120957419880486) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826959) (lf 107213927415852) (lf 1826959) (lf 1826959)) (node (lf 869299194305118368) (lf 837764094328520748) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 7748299118475156291592) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 115461069619256) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292462395396) (lf 3539279) (lf 7969903268128231079992) (lf 1188972292462395396)) (node (lf 129205167055019) (lf 16912769148) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 14630469716) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 118757188632596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363716799950966112276) (lf 8855211853688846254096) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 801722103908155412) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 97861903990820) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 981891931620196380) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 94569274638376) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 945857083193573432) (lf 876647) (lf 876647)) (node (lf 1007679) (lf 9002893904764476096550) (lf 1007679) (lf 1007679))) (node (node (lf 12953329809) (lf 12215148598) (lf 12953329809) (lf 12953329809)) (node (lf 1459212463387459588) (lf 11543707692) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789388457) (lf 91268592222216) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 108864805060676) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 15570108496) (lf 1138823)) (node (lf 127005875314855) (lf 927843788759089210) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 113261912113206) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 120955406614536) (lf 1941613) (lf 1941613))) (node (node (lf 10537279627) (lf 3391835) (lf 8707773033276978577468) (lf 10537279627)) (node (lf 61026049810471) (lf 123158389325908) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 963883575726997582) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 7748515297854340235284) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 123156241842243) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 1080943082922999824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 127550328922148) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 1062957271447273508) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 981877088682983464) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 864783495485456424) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 1062958376529264710) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 6936777505910978658346) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 134155988795496) (lf 4630814725)) (node (lf 31338833158153) (lf 12886237248) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611397) (lf 131953878499386) (lf 15906611397) (lf 15906611397)) (node (lf 139104127639725) (lf 8707754990291166740488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154255887) (lf 3260771) (lf 9002956971651933814852) (lf 3154255887)) (node (lf 133602945163411) (lf 1008926176385433690) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106488855) (lf 1135039055815114836) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131093) (lf 801731996492808228) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139159) (lf 963859940119330832) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 94568469331996) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 13154115652) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792886373586534460) (lf 6936741474914936373286) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319067) (lf 927848737165393964) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 8855446054063609479208) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 990910671653404760) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 107764085456946) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 7969939293626715226162) (lf 11208302727)) (node (lf 1400875) (lf 13826023502) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1135012667535818816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119))) (node (node (lf 1225023080250851336) (lf 3441009) (lf 1062970465587003472) (lf 1225023080250851336)) (node (lf 7852154901) (lf 7084252365015470014480) (lf 7852154901) (lf 7852154901)) (node (lf 9076798001593970114710) (lf 909801897895477256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 13288128548) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878685320413320) (lf 878304192388087836) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 138001394393243) (lf 123155772080156) (lf 138001394393243) (lf 138001394393243)) (node (lf 106389051217826615441096736) (lf 16375513183) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445872513900345131228) (lf 6936777503711955402790) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346525) (lf 878304193596047406) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 105564659515436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 765686706262540296) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 129754720993336) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9731907717) (lf 3260753) (lf 8117513249515194957880) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 963883580894396494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 16912449620) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242064) (lf 134150351650836) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 102264245534736) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 882786897200971796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643491687329514818043960) (lf 846777889042399268) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286173) (lf 1080971123422527516) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 8043555127638289121320) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 972882535489667132) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 9002956955159259398182) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 100066497560630) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 1080958476085788716) (lf 125357547602052) (lf 125357547602052)) (node (lf 128108541542568) (lf 8560036922513145774088) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522847) (lf 120959433146436) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 120960372670546) (lf 1204363)) (node (lf 6715398561535624495238) (lf 963872585778118714) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 12214796342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 7231925392399170682888) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1417355) (lf 3244381) (lf 8117540273311982485564) (lf 1417355)) (node (lf 131403384971431) (lf 10939727956) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076821) (lf 8265105228598277226574) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 9002902902068126203924) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 774708755769425936) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 963849493148254224) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 11409285162) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084829) (lf 127550328799268) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615939732) (lf 1134999476013858856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472877) (lf 117659019165736) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 846770193803214890) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1220741) (lf 3473729) (lf 828760193340211250) (lf 1220741)) (node (lf 10920940896786378440740) (lf 105564055699520) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129757137682628) (lf 113262583201856) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507057823917) (lf 9002956938666584981512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 3506535) (lf 8707908145663846449220) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1135026965952036954) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908754148) (lf 1044926379994693668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12416360585) (lf 1008895936393117712) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 100066027552796) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 778320) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 8707628905994274553894) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826977) (lf 963877534184423468) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 95669054717996) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1062970465587028060) (lf 7047274567) (lf 7047274567)) (node (lf 3252619) (lf 127555295051826) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 9003056040948131495986) (lf 11208417415)) (node (lf 32438747488267) (lf 14362894422) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 13825114190) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 93468420816916) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3539313) (lf 8707854113463434182744) (lf 9731956873)) (node (lf 3825508373) (lf 6346436645261274316816) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769431) (lf 1062924286098661384) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 14496235556) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644179) (lf 13087506460) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 9298086840443081441308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961569) (lf 882803389875388466) (lf 123709890961569) (lf 123709890961569)) (node (lf 9335178535360133824700) (lf 8560118003799113007142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092321) (lf 107214061338670) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 864785694508711980) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 882780298319003656) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490067) (lf 111063291478076) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1138699) (lf 3227987) (lf 8707836081472738623544) (lf 1138699)) (node (lf 33538124898341) (lf 1008919577168183374) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 14362280022) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153054011731837160) (lf 7969795161945964691476) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 113259361976336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 1044916484390510612) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 990893079265738788) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020239958042) (lf 1135014318951071772) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362575901) (lf 9297933724652820332584) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 891820484734795844) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 101166478721066) (lf 2105567) (lf 2105567))) (node (node (lf 1400995) (lf 981891933365026870) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 8855446056262632734764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 6789167505832317108232) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 13288210502) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3424553) (lf 13556645962) (lf 155659)) (node (lf 30239724216359) (lf 100066497855542) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 123156980039726) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 8117333079141820743688) (lf 15906726091) (lf 15906726091))) (node (node (lf 1400971) (lf 3408215) (lf 9003056044246666379320) (lf 1400971)) (node (lf 12684992683) (lf 1135020366734786638) (lf 12684992683) (lf 12684992683)) (node (lf 48933972369477) (lf 138553095848026) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663525096) (lf 7748461254658811691028) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1946329093) (lf 3506559) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957911) (lf 131951059927056) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 778276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 972880879511109668) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684861595) (lf 878304193193394216) (lf 12684861595) (lf 12684861595)) (node (lf 4094009373) (lf 8264961092519480180776) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 1044942872669577284) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 11409162282) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 127557845188696) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1008913531397734458) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 864793388674187322) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314407980) (lf 6936804508817045258248) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1286289) (lf 3440993) (lf 9003056046445689634876) (lf 1286289)) (node (lf 1071961176664260750) (lf 1008923977362178134) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 1135020364117508174) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 9002956945263654748180) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 864780748316999696) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 6346436651858344083484) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 990885382885965866) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 1098993765584617508) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 837764099630121004) (lf 221207) (lf 221207)) (node (lf 1135012671898730652) (lf 138549740404776) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 120959097602128) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 8707773023381373927466) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 846774591849726002) (lf 2617319431)) (node (lf 128105521160329) (lf 1008913531800387648) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 131954281152576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 846758097832935444) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 3195245) (lf 9003002008747719229510) (lf 11745222791)) (node (lf 3825623061) (lf 1135030264486920288) (lf 3825623061) (lf 3825623061)) (node (lf 135804116164807) (lf 860280996443275272) (lf 135804116164807) (lf 135804116164807)) (node (lf 16913440996) (lf 909820588183601188) (lf 16913440996) (lf 16913440996))) (node (node (lf 14564139169) (lf 756694358065217564) (lf 14564139169) (lf 14564139169)) (node (lf 94905178124558541550665754) (lf 864776895999770652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 14765514844) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 108862791794726) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237135) (lf 1080958479508570156) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 819749698234925100) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 108863999754296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293831) (lf 3408207) (lf 7748515317645549535288) (lf 22541129293831)) (node (lf 96218878664843) (lf 16107724912) (lf 96218878664843) (lf 96218878664843)) (node (lf 1513262256791076880) (lf 13825409102) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040714415) (lf 108861583835156) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 3449251) (lf 9003074085033454960744) (lf 1812111379)) (node (lf 7852236821) (lf 94567664025616) (lf 7852236821) (lf 7852236821)) (node (lf 15101272279) (lf 12819005460) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 828760191729549348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 963859940924637212) (lf 14698127515) (lf 14698127515)) (node (lf 4362575931) (lf 6715389554328785485864) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564909216) (lf 1098983324385181746) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007735) (lf 8560136018197622521894) (lf 1007735) (lf 1007735))) (node (node (lf 1319057) (lf 837769597188259894) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 119858310889516) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 990866690986508296) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391773) (lf 127555966140476) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 14093533264) (lf 1204357)) (node (lf 96218610196615) (lf 864793393975787578) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 864791189650931766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 107761266884616) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3277145) (lf 9002893916859104002108) (lf 11476885643)) (node (lf 129754989961386) (lf 117660831105108) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045651) (lf 16107110512) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679251) (lf 9002839851673342902292) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312389) (lf 117658683621443) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 963849490866536464) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 115455096930340) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 945863679390810148) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 927848736896958504) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 105564391079976) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990819) (lf 909835982755938374) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 127554758180906) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 129757136912476) (lf 4630585349)) (node (lf 31338833174537) (lf 107214866939962) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611403) (lf 113262180548666) (lf 15906611403) (lf 15906611403)) (node (lf 16175177963) (lf 9002857859474782650376) (lf 16175177963) (lf 16175177963))) (node (node (lf 1417373) (lf 3539297) (lf 1098986069003206724) (lf 1417373)) (node (lf 3959840787) (lf 1135024764781297750) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1080987063388209236) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 9003001981259928535060) (lf 8389566579) (lf 8389566579))) (node (node (lf 14563860629) (lf 927848735286345744) (lf 14563860629) (lf 14563860629)) (node (lf 8120639529) (lf 756690504942682140) (lf 8120639529) (lf 8120639529)) (node (lf 14832853149) (lf 12819333180) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 1099005860212703268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778263) (lf 11544059948) (lf 778263) (lf 778263)) (node (lf 532543) (lf 1080956277062533160) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 990907373118521426) (lf 15638241477) (lf 15638241477)) (node (lf 17248952513) (lf 9003001993354556440618) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 1044936279962468488) (lf 1135012670153392192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 1008911876090396736) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 972858889278357524) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3285391) (lf 9002983996548232970314) (lf 1187857)) (node (lf 7852236851) (lf 1135039060579942512) (lf 7852236851) (lf 7852236851)) (node (lf 8191327264458147414166) (lf 882810539452432392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 12348489764) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429716) (lf 819744752848519196) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 138001394393267) (lf 10469670940) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 15839256684) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 127554489745446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627507527822) (lf 1135001675037114412) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 8043618180232095678508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 8707529810309797806088) (lf 16040911047) (lf 16040911047)) (node (lf 3440907) (lf 118759604551736) (lf 3440907) (lf 3440907)))) (node (node (node (lf 1188972292932182020) (lf 3178833) (lf 1044936275599687736) (lf 1188972292932182020)) (node (lf 129204361715851) (lf 16913031292) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 15033172052) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946257) (lf 120956211920916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 774698308798349328) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 67626206978123) (lf 860288693830090772) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 972875381952888868) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 1008895937198424092) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 7600833269868454576168) (lf 4094124077) (lf 4094124077)) (node (lf 942183) (lf 1098983324787834936) (lf 942183) (lf 942183)) (node (lf 974959) (lf 8707755006783841157158) (lf 974959) (lf 974959))) (node (node (lf 15100813457) (lf 13087719478) (lf 15100813457) (lf 15100813457)) (node (lf 1459221259480481796) (lf 138550008840236) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582820) (lf 6789149491433807593480) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359007) (lf 13153992772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 15838576720) (lf 1204359)) (node (lf 100617059360903) (lf 927848738104918074) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 12214501430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11611021451) (lf 3440987) (lf 1062952873400860732) (lf 11611021451)) (node (lf 11142328850567594852366) (lf 131948912214051) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 1008919572671791182) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 7969876226739257507860) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 138549404860483) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 79172890951696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 129749620613156) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 1098986069003108388) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 981891932425502760) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021037) (lf 9298023796645367906344) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 1062958370959122502) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 6936804527508742930474) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122437) (lf 3375425) (lf 134156257230956) (lf 1122437)) (node (lf 57728185999397) (lf 13087801408) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810629) (lf 12483231802) (lf 1810629) (lf 1810629)) (node (lf 15906726061) (lf 8707773004689676255240) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301739535) (lf 3309923) (lf 8117540277710028996676) (lf 5301739535)) (node (lf 133603213598867) (lf 1080983768276009050) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151174) (lf 8265123247394833252438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 828753594659684388) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805747849) (lf 963877532305375248) (lf 10805747849) (lf 10805747849)) (node (lf 12416639145) (lf 8043555121041219354652) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 13288333382) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 7305676356389798494246) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319063) (lf 94568939421740) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 1008898683561574440) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1044953867785855064) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 111062620389426) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 8117540267814424346674) (lf 13355786375)) (node (lf 32438747504683) (lf 1335380) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 8855446067257749012544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 7231871355800711905300) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023081257508878) (lf 3457393) (lf 8117540285406610391122) (lf 1225023081257508878)) (node (lf 4094107685) (lf 85771570872336) (lf 4094107685) (lf 4094107685)) (node (lf 1777753) (lf 105012487913480) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 13556596772) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 864780749122306076) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 131951865233436) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 860288695843356722) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131196) (lf 9002812839971183280166) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 11678277678) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 864785692092792876) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 9127100424) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 134152767569976) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11342520453) (lf 3293521) (lf 9002956965054864048184) (lf 11342520453)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 119861129461846) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323209296) (lf 6936777493816350752788) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 105562780467216) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 891794096455729172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 882806686598234148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478020867438799962132) (lf 89620667629596) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860077) (lf 8264916056523206393896) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 990896933999181884) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 9002983976757023670310) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 107214598209590) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1135001672419541036) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 8707610875103090622472) (lf 131957033582760) (lf 131957033582760)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 127557442535506) (lf 1335435)) (node (lf 8486322024707362447522) (lf 963877535123947578) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698537163) (lf 138550679928886) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930605) (lf 7453286321284087955464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279621) (lf 3277149) (lf 8560262131081817030716) (lf 10537279621)) (node (lf 131403384971407) (lf 13087211604) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 963883578008715342) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 7969903248337021779988) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 819744752043212816) (lf 1761431) (lf 1761431)) (node (lf 4362543159) (lf 8265123208911926280208) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441861204) (lf 860285396771553322) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 129749620490276) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270363) (lf 1135014319756378152) (lf 270363) (lf 270363)) (node (lf 139101174472861) (lf 119858042454056) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 972888576562495562) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 8117414162626811232298) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1613957) (lf 3506497) (lf 7969822200036403380274) (lf 1613957)) (node (lf 10920940896786378440712) (lf 107215269298240) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 12885590080) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 9002983960264349253640) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3211625) (lf 9003074065242245660740) (lf 11745239183)) (node (lf 1089973376418857106) (lf 1080987066810892384) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415315) (lf 1008926171352268890) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908754148) (lf 1062940778772611108) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14563844233) (lf 1080953530431176720) (lf 14563844233) (lf 14563844233)) (node (lf 33539064487979) (lf 7084387479601361141788) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 14093639762) (lf 794719) (lf 794719)) (node (lf 139105067049149) (lf 97867675353126) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269911) (lf 981879287706239020) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 783720898799976492) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 129754318340146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 7231970454783723536440) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 14631329882) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 53331750412305) (lf 117661569302606) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 97866467393556) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 3277173) (lf 9003002018643323879512) (lf 10805715081)) (node (lf 7852204069) (lf 92368640737296) (lf 7852204069) (lf 7852204069)) (node (lf 66526963769429) (lf 1098983321566609416) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 14764703780) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 927831143905607708) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 963856087936303132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 945860937054306354) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445872510601273245884) (lf 9002839861568947552294) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319069) (lf 963877534318641198) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 891787497707962376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 12617121852) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033517067) (lf 3277139) (lf 9002983986652628320312) (lf 5033517067)) (node (lf 59926403964965) (lf 1008919579315667022) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089988771729391762) (lf 138552827412566) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011731837160) (lf 8560090972305744085012) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 3383707) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 9664364560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1062954525352886292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 1044936275599491108) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020038606868) (lf 774711505823563816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 95668786282536) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 909834883244310596) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 103365502009386) (lf 2105535) (lf 2105535))) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 9298167914032467279916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 7231889363602151653384) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 118760544075846) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p34395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489e32e867e9cb7079c0704e579cae396a912c1e307a5488e0f483d2a443016490d8220a43f1e3c15081cea43b01842eb840ea437031c061802687e30f641f852198a7e1e942ab4e599cb21224251849f1d293dae1b592189cb3396424b84931d2d396675184ab216111fe1f3847e9caf395c72c84ab1ed5395e24b84931cad486628c91eea42f0ef405f9116a42b05bc05d81cea4271e742a1920b08da224c44a88ff11ea228c44391a7034212e2908c5ab0be9483e3ce84df0a3247e4906c1d7115e1fb40bd51818f3a137c8fc81d723011fb642187eca3df07748f7520b82be1c1423684f4a4131c341ae455b8a7e156a1fac03b07e9481e2a5854709d148162e685f4a407196432b8592a4030eec08e8312a3ff058401351fd8a7e1e748d386ef23f7229c472c8e711c947e629f81d70a32155a8fbc5cd0be147d675790bb092a436a8f9c7790f021d5223fc6a708fd3dd63d386410ead396e72d8f75092a3db284dce932136125484751f19ff639d424a902288ff03fc23f51ef8a7e1e942ab9163078d47b62c1801b04450d7e1dc835ea3d706d40df814a901b20d440651e9a3ba479e0ef81bf0339479607a8480a3c7015411151e18a92152c23d51df8baa17443c751dd83be052a8edc3e701ea11fa8ecc70d06bd455e3d39156a3af1eac1e851d587ce11fa3e5c8c111421f2a8e9c1e702a5474608e8318a39f0f8c2e5840aa15b40148068441203142ae85590ad088242ba8e6c1fb0b9a087a8e5c0b505310d861dc8360a3930ee43868360a38f18440498276a38b1e4c359872e85530ef415451c3876e078c1e651c18b3617928dfc2a5237b1994330859287db0f641f643d58f620f528ddc59b07e146e608f84d0a36f06d40df814ca36b0ee434c869d06b9098e0fc807f04c50fce2d083f2909b228442651b3836a06fc0a951b18b6246be3a786bea35b1d4436047e3906a1f8a8d5c57f0b021c625ecc5d717b146a6084817aa34f137c2ab51a5876e1ec40f883d0a34702d48d0c8a90fab23643ea80d6a33f1ec40f883d2a33b194c1da80b5052d234e47988f511a5466e1cf91998f560f4a8cbc6530c3e19d28cac7990789464e29f87a108c615628c8c1ed07a5463e1ec85a107dd159e3d8856684c301fc13045678a8e07c42b350bfa31e169c2d190bea31f3c542cf8f1682ab3b4c1158f4482a305440db815486030ecc180518d805e0fbc03487c98f92211a8b0c3af22c1462e01783eea3130c145ec5187804e048415a8316a30b20dc408c8ff1021460e721822b1ca946060bc917f914a45f647a87e6a2f707a48bcc11f02a545de38487070b2545d60f69173817e03828b8ced91e9208ac708422183f608825ecc1fb17b145be1158f1ea2db0edc1ea516b8b5a17c28b4c70b0a621d6a8b3c15b09ed115e2a680cb08ad459629f81dd22c215648b1c83f115722b4455516183ba0f228afc03d01de009a8aec11d03d20cd40a9515b8e0a057c1a3515987721c548abc6570f1d455635380ff0579454e34b86c2a27b15cc89e8628a2a3170c02783fea29f080c035914d8ff21f2647787c8a29719743415149809201b23dcc84700921ee43e4806ca28f1c343c751458f4e1d528a1d12b0ff5232611c82028f7b1ef44648624a2831edc422513f8ae644f646288ed116144ee33891398bfa189289bc1e9029d1f860ef814e8f7f212c3df87e1021544d60588183031a073a899c351039d44c61f7912f8c5244b6424912b91c22322894c19101be02c2893c6e102520c5a42dc85b11da2112892c1370256073a891c5a5006612ac1f951218d4a1c5c15f511f8dc204a4268511d919e1f8288dc65b0d0544660dc81b705521e1c18c51178cba0aa288ac70b0a05444e04380b08c57151c2b346278b9a090c185805d044515ae315856b0c4d1a1e09c812d039d1a06340877b0d0d44462fe862881df03c407781ce88af199c22b5109877a0a9a3afc54d0cce116a3aec75d0eee1d7a87cc1ff21f1000e00180012211443e2a6845690af228442b485191da216a3dbc7b710a13b1e2ff85fd1d8d202e476880a90a7214c42e51078bfe441a886c11f039d21fe3df887ea217179445fc7b9117d1aee2f2856f0d75214e3dc8852a21317f420c5107918a18a2431c85b11da2312151c3bd05451f0e3e18862900323b4400510587c20fd2881c0f50221440635d84e30ded43fe4548c2b91b21f52614c123024e009a090c1250242009a608c11b0232009a1e9c3b707a52f6e34185ab0d092f66030822297a3152420f845697130e440f183d2878f0ebc1e346c781e60af2360c6c70af21b025c0cb81065a0c7c1958b8897032e04608832117292e06191832f17012f3e5ec837b06ce2f3c5e8850b17992f6687e8c2906de2f642858bda985330ac2858c28a1fb2f5c1b78c26961f2c5c58984dd161d43e6079869d0579410e0ef811d02a5080e0fa82029dcf07ec2c082b304490b0e161904321f23c34162904c85873b9c16d82c305ae3bca87bd0f705b60b5c77250fb8efe1ddc0b2835ea1f30b2416f8ee8a1eb3b441698fb2a08743d4773d043059e0b9477350439e020b2c82150f79d9e0b947eb50f59dea40e41699064a1e73fa43388fe68efb1dfc3be90f180b201740e750ef866e04740a850ed807a0442752c48709323a92875c28105063b0a874c1dd0789) (ReplayFast.packedGroup 6 0x446c219910ea54f09fc79952a5a43e1562951c5cd04414a8693d83c6a53f14cc94ec1eb0ac94a6e0f285370ac94a662998564a3fb07948fe52978b96114a923c65b01821a145ed924708b14a560b38504a5271944223529182b61454947c6fd09ed4a3620f8504a4eb075c93a525b8dfe23d4329825711a22044414925b052d4a2e46d8676a51305248b65287883e4a160b887170a094a0e3c384d2a503075c2ac527f83aa49f63d183c6a4f71f5c41f5279817e442293bc7a5078d49d68c99273a2fe05f2938c63f223549be05f924ea4db1e941e3926ba2c61562934c0b7088d499e61580d8a4cb030490e52638b5a17d2930c8d70ced237642088dca4bf07bc2b2525da4a2156a92dc1a906914966029807aa4af0524315525582b61bf423684f4a4a7149c23d52519156236a927c65d221149363339108a497195414c52498b5e491e2e585f4a48b39648f8524381b2465e8cb8676a48330ac3f4523f90fe212a91ec38f057d48ee37e84f491a7234c3985221838e054a90fc731242b233c4525213a32643fc06c520b84663b821eac3b707a947f629a8564901b21343f747f1901a1fc28e8c8b31145014e0288053039d1f063e087eea39716ac2f851bf83d245b28ddc1b3116d469e06b8675232f1f6446e51958cb6116233ec65b0cf9463676985a51dc9462e2498e64a30f190c8a5518191ae19d28b3c65d0549459607f86a7057d455e0058017022144d61de921ea26300f489a51298776461a88cc3d922611aee2cc86ba854f07ec15350e98d9e484a484c5192301241e26f91fc920b0eec8e84903877a46fa480c3d9231923fe0fd922091fb1e748d348f58f2a465a479c3af22c923be2a4921491db150490548e7805e46ea384c70922ad23861da91ca91bf0ebc8ca43f387b20fca46cc3d9231509863008260915b1ebc34148a18a82459a44cc1bb2231210e01b912887930ebc1e44297876a0a5a12fc1f904bd10761ee841c8ab314fc2ac43f987b60fe21ffc3db07fd0c0e1d98302841707dc1054299876a0a6220cc3dd08310bfe1d982fe85fb0ecc17e434587620d12238c3af21d10f161d783c487870ebc1e143c1875e0f021f7c3d907dd0fae1ec83ea87bf0f7c23843fb87b60fea1fec3db07f911be1ef846e89ef150427b44478a8a111a3edc8430fb5210642188409067210c41948279086209a3ecc8430fb106ce45681b281db22b407647eb915a1faa435c8ad10d520d645688988faf22b43eb4009906a00223ffc8350ffd1f3641a87cc8f8322843e048919142224243bc8a110ed235e46c88d690d32364434481791b2205a404c8d91011171647385c48f8b239c3e2488191ce220240ec8e7103922264738888919f23d4479489591ea2252415c8f51055203e47a880e916723fc45947cf91fe1f3a449c8ff1125221647f888490cb23fc432482991fe20a240fc8ff103d22f646788de913f233c44f488f919e223a44ec8e1113921ce470887290bf238442f488d91de2232438c8ef10e11fce47687f28f6b23b43da487b91da21ea3bac9050ee922ee4848774917324043ba48b7920e1dd245ac9030ee922ce47e87748b8b22ec2e248b1917a17122b9c8b50ae51fd645985728fe722c42b947f1917215ca3f7c8b70ae506ce3f981b28fbb1fc40d947db8fea06ca3e7c7ef036503b63ee80ec8f8b1f6c07640818f9e0202004c7c500111f063e080088f771eec00447b58f6a00223f3c1d70a7e156445288f50fce05640bd88f30dfe1cbc45188ff10520b541a3c3b1068d0d261d8834889eb150427a44b78a8612da25cc543097112ee2a184ba88931514224441787ba105a20dc3dd083510561ee841488e70f7c23945578a7e155a2a9c53f0aa5155629f85549d4b1284752521983ba4862904c3b924110fd61f083f4a22b152488a51d7876e475a1eac1f107a9478e0fd91e2a373152c8dc51d9877247628f2c3e723c946262eb9188a327076c8c951618f4a4582131c60104c5448e1ec9122a24307fc890515b8762456a8a8c3db22a1445e1de9116a47316bc88242a5877a0a92155c3bd0555116e2a6845a84e307f4138427583fa09d2139c1fd04e513fe2a484fe88530f9421446c783fe1b1a22ac54d08a9114e2a6845288b3153422c431587760c5218cc3bb06310c6e1dd831a88f70f9c23d436387720d8a1aec3b906b90d6e1dc835a844707ec111421f83f6087a112c1fb044909de0fe8276857307fc15c42bd83fe0af2241c3e7090511f61f3847c843b07ec10e440d87c6103226ac54b09a9134e2a584d289a3152c268431387760c4a18bc3bb062d2e261dc8b88858307fc16042bb83fe0aea15fc1ff057d09e60fe8278881f0f8c207440b87c6102a203c3e3080d10261f1840889030f9c24044cd8a961332267c54b099d0f3e1db83ce87a30edc1e843cd876e0f322b1c5470ac5487632d8bd08a0f152428345038a92140a280c5490a0114162a485048ac3151c2b0455f8a8e157a2b2c5470ac947b61f1921ca3c30f9c8f051c783fa471a2c8c59123d9466e0f1919aa23f152c88f515583fe4552893c3bb224d189e0fd8626a46f16b435f52358cba1a12919c0e100b20882918c1d301a206a40bb42a7843a088c2e882a6a45f06140e7522d80660fc2915c5810d7d201e4738806911722b4445482391ce208a914c059039d)) (q (ReplayFast.packedGroup 6 0x50be02092f4a85b1d3c360542b839206ec0a654298d364d2aa13c19921d950963a686c0a8471d343625421810e09c2a0fc4bd23b5507625e85cb0819506e34a80eb07bd506601c92f4a82f010488254158b6a0fd2a09c74f074950462d783f4a81f1a6c8f2540d87760ef4a05c055043950263298674a80f0dfc46f540587621bfc459540386e60dfc61254018f464b060ec92c0a7ff4ffca008c6308c22c12a00c46308ba2bf29ffcb0718ca117c64453fd806a0fac96ed2dd04054fe62c0840b27f14fee0fe81fb05494fe623c84d4a62f1a9498b53f78dfe1cc2838ce8520e20ba477c535f804e486c9af53f583a605f29f9c7ad24bd4fc60f787ad0c554fbe0dc910ea7db06fc283531b81724c6a9f5c11f02994fa63bc87870cfd4e1628686fd0f2e075c982838b27094f9e0f483cc87db011c017806d0f920fb29f2c1710e2e140a9c3c797270d4f8e05d80bd004d4f860b18161264f01d499353df83d64a663d49298a7bb49ec1e453db82b21bfc1a3536f83e24dba9ecc6df06354f5e0f28562a7ab0e6c1e9477d8ef61df415453d383b6117c99f53d185524b7c3bd8b88a5fb0e3412b92fca79f146c0be53cd846a3b829e5c5a907e1487e1bc921ea7933b8c11b9032a64b382c7e982391d9d457e04381fd22bd49ce22e8b56a1cf075c0ad850f211349cc2ab508583ae4c925fdcbfb210a1bac8734bfb8dce1bb484449078d62241a59bcb3717f6143c59d4b378a1a146c59b53c7846e409a9e2c12909a94a9637e92a4a7871b3c37940f981fa03e40e753c1877205940e753bf82ca0d829decb09191e118463353bb8eee1c4438a8bdb0b254ee633380cb08b14ed658493b5191d4dee08b937aa76f0da4958c25725614ed62318c8aa7670d249d883c6a4ef095c1b4870502be49dc1a493b1905620e29d7c0870c1209d29d6d185052d4c8e1cc9322a757077493b46a18d420afa971c52d25c54ea664593a79612117c63353a582ca47629d1c69d0d854d960ad851323514ad638292b4a64b0564382850f06924d940be45f991664c922fbc5f70aea17e29d0c0b703a6117c8d09304a65b0594996533d8f42076c99e4217818e085c15447dd8fba035a9cfc03701614e762d886bea6fb199c9be539b8546071c18d53998c1e09da9cbc6b9206d4e5637e8730a7270b4c70d51218f02448418b486990d222a29c8c3130db60afa9c7c2ad22b54e3607982b8a71704a42695389823e134a9c3c557270b485439752a58f2e4a929c1d21b05514e061f383e50a014dfe1568fb2a6fb032c15452b584ae467495a8348a6f71b5c180537988ae471c926536d883e4db29bbc6b902123aba9bac79503a6187c8d35373822e1b5c8dd537182d6073a9b7c7b10ac94db63bb877b0a0a4dae0e0910e98771bfc37e8c3aa6d30ccc8b6935b8ef21dec9ad5367a56605f29b2c7eb10614ad64158812a43f056437f92b502f9460630f84630f2e464c90f88a90ed246029b1c03d22254d8601e80b08fcf146c3f3535f84ce44229aec1c10a094d6610682a505461e1c9ac47c38892111c2de87c308354d6e10682a926b3071c18c53578bae01842065301871e4c02926c0cb24994d5645f88469c7338e4124531987724c629a9c03900a6009a9a8d2150aad4d3e0e080e0a69b0e049a1534b8b5a1b0a946c70b25194d263208682a4db077493653318aee161c36152b984ea09c430892b89c73038412980bd0bd608942c986db225109a613493309be709fc7ce4de39c72378c1168df2a68f22544525345866a46929a1c3c702fa4d063f5883ea67f02dc06b533d8ca202dc8d3533ba02e0a0c76c529b8f524a6a8c3c7ad230d4ce63d3864122954cde3d79222a66b196c978533383720f4a998c2b1004d4cbe3d79190a65b09948e452fb82b24bea995c16102c6009a994c169039d4bee1bc92faa64f01c4013519983da46623eecc2b0fb9219e44a8866a64b234433a532382ca4722436c0b50fb321b43ec80d6a6431de43c0875aa63f095c7bf531d8db21e3a98dc655088d4c66388835f262f1a843c7531583c64c4e3d783d2a623195414b530f917e1fe23f7c83f1156156a3e1c7c30fdd4c3638a8360a61702d432991a6a6130e143cc83c6a60f02d406b53058a361e5c2ac53038f56488a980d22325ff09943bb877b06c2070495d52cd870a4b3297ec15925f71bfc1a452f98f5a159297bc60904e54ba632e80bf0d0a4ba407052f58b6a4412886c54b221947f63d691fca5e71e6497752f18f5e1a12977c3c70e624bb64678838a5d7043c0868026a5d3091488b52718f4e49c2973c25706914b962739178a5c71c2c0b3928ca4bb497433a521f8f42487c8c952e18f5214cc92f52df85460aa43308276a5bb1ffc42750ffa1fe156a96dc0b504ae035c8ce92d990221f4296bc1c702954a7e3d3929ea5ab048418c52d3863a052a968c0b908914b3e28d80a0a59b075428d92c8a56f1ebc3ea52758e2e141a3eac1e9256d02860eb8463232649d445481a90fa9025e0508097004d4b2e3218680a593118c93652c7823a0c5a934c65124d14b163d881f1256d4b0e05a92c1878e4afe93d80d6a57b1c440b482b706c54aee1329108a57305c428252b7867245b295ac73125671fb447d52b182be1c141a452af82fa490406b52ad8372071c0a652ab80aa0882954c65b0182) (ReplayFast.packedGroup 6 0x79c47793270a9315249b854a583c60f42a51c15b2945155626c88ed268e1552a51c1d702f952863ce93c2a93f22bc4209160a93b1d3c1d6541b8962506aa4dc197010e0a1c9b054998d3a351aa4bc69d0d7d439e3ce90e6962b3264657845f162952561cc8758a92703cc0885491832e4d82a47c017057952360438274a91703cca44c19721d9521e01a83eea90b065c1d654838ce2154464454818fda22eaa3fd355238151f6182821ca8f718fc1d6547988820ff2464c59d119151de2ce8202a8eb182413b4d1f8d3a347aa39c1dd0f4a0f248b19218a8e308cc1f650ff88be02dc0ed90ff01b151be27884ef237551b6020946b8b664412a34c6090c9903ae27680eaa8cf1a74a32c0f3057d518e18290f89ae71a746b954618dde239445a43fd809e170c1fe545f8a720672a2ec19b0ead516634e82bea88f0054058544386960e8aa19c22b07d94c4605c9310a85b18fc33f488d911a211a9d6c0b90caa4eb2930c7a30ca2076423092610791508e3d08463232649469288676a4c3498441e541981ea120a8f0c69b23c14f5e3cb87348a6f1ea429b93d6a5df1e6437e92ee99a717f42d08cd2a79707ec12553c58a7e145c35888fd268747ec3795273a4e62d328a3c7a7228d4b7619b8318a3cb4d542f151af8dda08c42f24ee781f247526e0c3051dce0af26d5c5cd1ac9369e41583469b370d2c18282b89b2b16041114d9184ea15fc1104ccb8b2e332c6c6d30f0405362e0a38135039d35ee0b385069ae70d2c15f4d6b8b7a01241fe47858b7a1e126b2c3050445355e2de85e49a8f0c1415e4d338dc24f12681d23f07e133fe27c91e499df00d49e54cdb829a091c0a746959a6635ac6828cd10d2a339c25384ab19b533ae0ea934299b7354c6b98d468d2b1a5468d8287286d1a56695869505a60b4468146958b5200d41dc83b70d2a33ac1f8884f0ffe33bc13d827f074a1d3c67f46959aae0b441dc83b719b63592075c0eb0d2933be2d4803507760edc10182c5044e0cec6774d5784fe0b442d4803507760edc1f8884f0ffe080c16e82270676355a6b9c3b9076e066c3a883a68d2b1a542394d6b9ad634ba6b7d449116d35ae6828cd105960b8c6754d638bfe18a2691c84111d534663cf83c899bf03d48764cdb8e9e0a341d24cd19a0a331c6688ce699af17fc3124cd387e244b43124cd185d2354c667c3b9077650c2663c3b907764e32466c029040a09223fcc5bd0092178c035846107f900a60148d2b28ae34623dcd1430c491e16024944280533414a11859d00521ee43c2803f085a10dc4668cc704061fec3fc912b117e333c6658d9b1b4e444439192f51b55333e6e087b8919b1ee421684390f0a00a468294230b3a3464a238d951b22363433885fd0c4a23343ff8203044e08e4a068cd0998f508c6828d19044e08e46634ccb8b7a19c42f147858f0a1ee2661c06b0f96178a3c2c3e90f0a34123dccd330f7200a468294230b3a330c11c92dd2859330e3dc80291a0a508c2ce8d191986080c1138cc7a81a3322661cd05284616746b947b99a0a34641dd83bd0f720154112857f28663414a11859d198634646658d4e8f7300a46998d1904f6359c68294230b3a511c1f7884510a21ee46688cc704fe336c2198cd319ae01fc300844108311ee642787ff1a3209ec6b380291a0a508c2ce8cc3288e08e43dc8d23199609fc6bd47859a3210e42168785235d00a6682802d006a00a416282d31ac6333c97a8cde9ac7341468c8d631ad6362ca0c8d6ea88711041fe542d9a0a00b41f754239986352aa09c5bd0bc5214e4298418a35f34cc6e0c4391a9d362ea2b8d8b19de0b446ab4d8b85ba362a6ccc69b23a907260e481bb02a5330e1dd8d19077a1734112800b247234cc68c83bb077a47341228cc91a0a16a41dd8d19077a47341228cc30b9a089402182271ab1330e01a802f1985362e162945719d535e63e483f09aef00bc1f887c900d535d61018d738ffa21341f74d718c021fc41314d69847600bca274d6787720eec1de8273288609c26b0c0f30581356e1928c209a3f16c4a114d098b02087a679c5870d7d332ea2b8ccb1a12356ca2c82cb1b1650b46b84ccb99963412666c69b23b5332ea2e8ccb05960b441628d1f1ac21b0401a94470e9e1d346b98d6919e635dc0a08d7509320fc43dc8ccd1ac70904a064d619a3e00d4a238d991ade517c1208cdf1abf01246acd44f07dd347e1dd83bd044e087ca0685750b02347c6e0823919bd347e68f91af1af1347e11c8cc89997515c6b38d631a3e089c11c940d1995347e68f80351abe080a68fc3b9076e09eca1a8d1f04fa504c6ac4d5f8b621ff442683f10d861b0434d874d1abe12346b0545f87760edc19d545da8ae516e1698d2aa8b334241698d5aa8af0ee41dd83bd28ab0aec15c858128a7005c1125451810e09e23c2c78507721e341dd83bd04f650cc2bf8613044a0054138543387720ef413d827f04e6346a3dcc02d0f7135ee1dc83b704060b44165827b19fe50cc6bd544f909e51363e6806ca897180420c514da29a080aa24c545017206caa23c3bb077a51162eb80610449510e2bf801504490fe62de83f8a88312f4a1fc057081950f603f8601083550ee34d86bca873010491c543787720ef4a10543587720ef497b5433832e0e8a969c1c903764b4aa18c69d0575))) (q (q (ReplayFast.packedGroup 6 0x56c60e08362ab5f07f40ff8a412a46283aad6c113063553ce29f94f31c4556ae1f393e5157956a63068272ab4f005406392dea73707f40fd81ff273556961be9364ab4726c44d78592ab4301e408e833723a5562eac58150ab3f07ec124559d83b6117c2ad553f865a54faacdc1d5070a237c6919578ab3310ec34055978b02161c3345595a972135218ac5390c7e4dc2092c317062a0494110559382da09d2ac8c1c701c1563e0da83d2ab1b18fc3aa417b8a3a05eaab0c7932ac1562e08f84e8aac3075cab0558982b20dc48d455878c061932ac2c1fb03fe0c52ac1c60d291956068fd86f4aac30e2c28d86b32ac2155aabfc8f10e5d22e62a192550dfa225445c557d8b8e17c2abdc5c70bdd52c633194b0aaf31e4c35886f2937b0f9c1f189bd1a662692093c4d1099a049c205557787ce0f8c266557583fe0f9c3538592a6d30ccc9b4820d113155ce5f4845d17c155c64e589cd0b2527164e189c50b2555be1738f2aaadb0b54777476383fa07ec5e946f99852134a37ac6f90ec61bd2ab5c1db10d155a606681ceaac71acc3ce956295ab075c56a55678a5a1412ab2c6b9021212b25d9c6b50d662ecaab1c5532ac3229c45288e5119e1bcc3b391c4aabf022c13a52b399261ad463a417b8e5e4acc0bd555d8dfe0d12aa9c8e5119e1accaa95233a55648ca298c5312529556e1a58272aab31e742ad55578c761a02aaac01d002e0332a7cc12906354f5e0f89298a6a34d449eb520d822e12e2797d4f925bd3bc690685589cff1e745dc4e519cfe39447788f2e9d633ac47908e4b05aa3bb2aa9c72d0ece1bcaaa8c8cf27ad553e02b84549de30b541748ef0aa9b1e5c28b8556aa97149c2af55498a360e14a7b5547837e0c6aaa2c50509fe05ac8ea554386f61fba935c7a524d611c2a7ec7a10ab5394673f8e50a82753f40e747cb80921f2ca09554181f6073aa9fc37d29ed453e023914eaa7b04a418c553b97c211845734d75806a35d26ffc02d006a37fa92bc1eb24ad54e60cd9370aa2b03eca8a553783aa54d61c288de9c4b11745bb4dcf9b9e0b44712418182b64d9c9ca417f82fe067c0c054818a7e52049e755338212483a8bfc51b260a45fc0c047e78f2e1f9aa98c40b018e0a8aa97c19b075954b602e8222aa1b0214a86552b889e10f2a94d1650635549e0b1816d075554962968754aa4705c41b1552180c20882a83c05d2a0d53e606194f8aa3f1dec3ea551d878a546e69186f6a6871acc9a1855aaa331b449e254fd838253f4151551782e2059c1d55515869a0afaa89c2ad298554463c986b30de5511e0059446aa1f0d2ca534eb585aa3ad2a86c1870161542e12385f6aa130ce42fb48039006215c8a855078616088aa82c1490262134a3f7c1dd0fdd540e2739388aa0321143db83fe9bbb00ac6ee54ff91c623ac40f8841060606841e254fd86a2023c96f54fb86a209daa7cc087054553de90c916308e11fbe3d287ef08e11f2e3e5806aa9eb07b48b650e58dd24392a79c70523a153c600e80b0a9df029c1d6448381f2120aa76c20d25b91f2601787c8a9d7015c8e74bf188be2fc23e4c06b0f9223625efc16506bd235647288d497a702fc1514bc997920dfc1b38bd297932f241b98bdea9d302fc0f080e0a9cf03dc15e406f805e213c3e6806ea9cb015c20551e5a3ca0fbaa71c3370d8d2e5e5cb838d1655523e182948f1ac953862bc8575060a359400b82c0a3c30584080514f805a453a773d1e11dcd35c61ee8d70a6bf4fec9af53bb8f064eea894c58d225144662d091188aab142c2aa53c58f264f12952c50d25494ff62d493fca67b118499e53cf83ae4f3a92dc37724b54b0e0ec92c2a6ef14749bb50e989ba43a23f3c3730fcd532e24f94ca9c47075c71151a183b64682a51c50f294548b62cd922ca28f0ee48a354df8b42444289dc597227551261da94488efb031c3be54dd83b24c1a967c38d259d4b260ed92c8a4ab144c92a48fd8a7e23f2a43c5a9290d536e3d7916ca9430494a5048c9805a232296ec11d25b94f6e1bc93daa65b0e5c996530983aa4c22982c1d726094a36296928ca5cb07ac97248e787b2239a130c1f904c111c63d28470a75f0a2c9d754d981824652a6bd4d729b228c41b5897aa9b30db41c28952a9af283c527837912ad53560ff81fd29a70e94a68c3ad02ca0d8aa67c59b11b1533625083f0a99716941f854c981de0442211c423018a11529c5c6e12715531e2d69204a98b171c2e4878ea7ab078c9ea53c589be4f12a61c6d1060153060438083221121a62ac886908912c0e6408b0308be3182a5fc7870f061aa490154bd8b0615ec2f754bb80be10229fcc01702464fe2305c60b085152e62e7840aa96f1e343c3854b024e134ca5ac05b039d52861098318a79b4c9482ec23b2799414e8298e7d0596393a829c2e3059a3bba758ceb105a20ba48294eb19d420b4c73d4e7f9d6241741748e7e9d630b4c1688eb0a29f08ac8a74cc9805208ac6644e2ba62e0afa2a6c54d0182073a711c50f0aad227626e94a090fb227443e4de59bca388c1658e2a85db0ab417654b3873a4662a58c65f0b2552be293841f295b4db42b281b5037214143c1910ea34302d423191a123254d360eb87a5269923ce3d288f2a95702dc2308651089152a60f887b10ac5529e0438276a6e31dec3c1875491df) (ReplayFast.packedGroup 6 0x58461d0864b0eb920860d0819f10410c0641d8837104620a4b088300acfb0e74981552982524e2c88f95212a5159ee3c187770d0559e608e831aa7670da412b87a30ca659e414b81a303524ecab3cc813102220ac41b8349033e49f2b3bd311263621ac40c56758bd617b48bb53ada75a4eaab39c5cb0be541be1f1906eac73304447748d591aa1bbaa66c02b299949de0ee9276a1d3142c8744e3d8b5238f2b10c6152c7131663ce8c5898af1e6c62b52d18caa4b429fcc6d927f1532e01794ca8a631c2c298553d8dc254f2a90c5d72a414e961cc93a4a8df1504a375573aae6588464584d918f959c67a782291dc14f1e9e38edcac9f19e4b27566f845a3d02837c5cf0b253d6e8378f5b045a3be2b36c6232cd744b41f556698c4621c44635667ac3e1bac3769034ac9b08b47a85621aae6137cb26557398de31cc26e8c6aa973597424f84a11ce9201e403883aa8972aac55c846d153547c6047835701f605ca8c6c0572971462e09881cea2df3b74813822d1e9531366278b470a1e3132793c0551bdd13f604884fd02e52dbe5b78b789c9b39347938e529c9b124c2558e4c9ecf3d9c8c591f09e5b3cb47f350bda17a39d42528e64a17b12a42538ffa9ee73b6480a822d1e913cb6768822d1e852e161938b848fe3174410f42618c021fc41304ebdaae62faa75bcb6b16f60c9c5b34e3ba066386411c8ee29c4b3dcc8b78e3a96df38945b74e8f971e2e2c1b48b6c9d0f2e645d0845d17453a0e5c78b6d07022cb246ec8dd24f92e1e5c98b87064e2eda714c4a507e1237646e96208f8301fca25404f809e1f026fac1fd051d37a67418e8f09263a1a5e0c33106522f026ecc2351bd9374e13f8f7a9ba33adc6e88de91ba608c46ec4dd19ba208dc1148df49ba337447144eb79d6e08ec11782351d793ade7968eb704663bfa796c23904563d7271ec5a10b363cb2718c59d0b4616a485e4def8ba208826e8c22d1bdd169e8c685a70b523fea6e6cdcd0956125483b4dcda0d6125c8334dc99c6237246e684931ba138c671884ab092a38f2718ce33092e38c2793c4951e4d59963388e18acc709fc72e56619f1609fc814565fa05612ac736565d9ff63fcc2518e649d73482c70b8eb91bad482eb2e920b1d65597611c822b1e9d596e70b82371bad3d9e8f8849709563fc275cc239045a37b26f8ceb91c5a376c1168df09d733d9c78582331d713d9e11582391ecd106642d84189e1f3c3c72484971e2d596670c8dd704fe37eab2bcc7118ba117463756559c263d2cb29c22b1db9594680b827f1f0d43ceb198fdf21e62faab27c5c72395593626d8c789f1f3e3c7f3827d1dc1592eac8934f01c21534ade56499c263b7411c9026ac8f13a4b22c11f09a958be1b5962eac832e945d084dd1739378eb208de2ac872e945cd84df17415906b20823304723aeab20cf1d04563dc2addc84d07e50a7614e95baac7f30440a9406f80de2362b01c1ff2c0558f602480471edd3d1e02480471e8d57fe35395feac7700c46e456398b4242fa6fecdfd04fe3762b19d0eb2c6558de7708f8f04fe40cab1acf8104fe3b4ab18ced504fe3e0a612d631168a2f541ba8c24a1d743ac7c8827d1dc558ce7bf8fe904fe3b42b18d63107020dac5e55631966a0da45a0562f82b233aaafcc1d52bf1562eac5814aac1b1e7cb0683c8ac5b1e343c5962b81f211f2b14c2572621589e2768a5eac4b1e8c1e456239fe657dc76e56218f4619d28c5d18b1cd5587e7e790270dd240aa92ec7a124b958760ee87a50ab6458c9d5561b8fd605dab0cc41f08a9564e904959323b112de36784b6ac2f09941cb828e89eb1bf40ad851509e958560f5877b2687139c31548bb80ee094a419c79d2685208641094c2904f0ec43688323055a22ec41388332c27530cb08c1a7068d4e1e35884df0a2e4e1ab07c45f1879583669186f4ac03348ca8852958572007494a4da7a2ca34ca105c04f041520866d38820a52b0ae400b96008a5714ac94a48c38fc6230a62cc79f18b1582e0db83d2ac131acc3c981d9065a501c9e1cd232785581e273814e98270c8c609560583ba156a323c6470b25580eaa08026abc3094c1258073044948a63c6878b2bc248a41125601819a5502affc0ff090157f69ef86c0abf756f426a55f98da20c9ca8e55f78b5235d2434c79710d157d63cd8c50abe7558464855f183d618aaae5c6792b9545368a6806cabc70a3c1e98087036a578aaf7c1d52a3931663c98c58abdb03fc69955eb86e23092aa0c78d0f1603dcaa055e98b0a162c33455e78d3a0af2af2c0c108a9315e3ce879f18ad1f262d487c8aa3b1e7ca8e4063817a018aaf1c783050e0d7caef55e180ba56daaefc60d04f15776287851918d9576e0f7862aabb316b4abd55d78b5e55eaaeac5cf080d57262ba95c8aba7528489446f9aaee1be2ae8c36706fa0dfc5a15591836e5642ae7c32d183957366208c4909b630fa8bfc1d722fd572e2d5957aab9315dc33455c78b421f22ae2d34102ed56de3c687830f161decadb55c38f1a1e2cad4c0850106073aa09c78d0f160a7414f9412a2671e343c595a92abe44caae0c00b022156fe07d834d057156f602d840aab77183413a550581ea52229bdc2ad26f55396a729504ab73023c0e755b7a3be0892adac2bf06354d3e0da934eab67009401192bd2405)) (q (ReplayFast.packedGroup 6 0x345c09f8cff07d6138c4254cff893e129467f44e3913e223c2a1853f09c633a467fcdb51b5a33fc6cf4d178ce6341a674c5410a7e5baa339c2e919d1069668b96db2d9601943b981a503621d9433988db0fae034291fc493247d345e68b8d14a47f0fc491f846e9b4b36f42188da488df15042a1868f08dd345e2d58d1690fb15042a1868f091e5bbc43e846eaddf150429f8723091e147ab76c089004d5bae391851eadd3020cb73c089221d5b962a285410bfa1052b71c06b0f9a21e21fcc5450a860fe2b70c0f5004d5b7e3d6855eadbb01241fd56db8a8a14fca4396c308cd5b2e2a2853f2d95584629c9610adb31eac1e7441b8bfa106a6b4c0471ad109860fc8260a4d7077493556d780c25b5ab69c1eb0ac143c687882249cf35b4c17482d31cf11a8e3d7865d0d461a12b6bc5d708155b5636e84d2a7330d4c9cc56d39c920b5477556cd8cba445cb6682a4ada315fc2bb85f4a5674c5c15d4afd95fa4aca351c7af0faa1a8ab62d6c515461ad456956c58d721acc54f46a3a33e4dbc32e87af0d061d4c5ed83d50a8e0edcb6285f523fa190ca62835307551a7e351869f0f1d5b3e36c878f0d461352792c4a509263c92b66c0c304ed5b2ea4396c308c95b268e785cb2b7a018488b56c78b9a088ab62d6c105495b0e43988488d331a6434b878ead83090c90253c383b21e7c9e183c8ad7f074c1c6817cad7b1c341b156bb8dfa144439556b983b20e0c1e356b783b20da41e3524b8172492ab5ac655040e2382323c5ab0bdd18d631a8646ad6741cc83f849320d15ac63d68684ad5f1e840ed84630ab55ab601f9238ace340ac81884991ff559beb379671046e08c475956ab8ba61e3ab54d4c50bdd5a9eafa85f6ad4b173412456a38f624f52b48cbb32d2147fea0191fead433ae41268b6cad3f4d5c15486672ba9058e087810d077a486c0e7816325d55a769fd802724360154154569197621ae45dd42ab83f60aaab41c011003201ea5cecb9d174d59760ec83c6a3ff312c1b38c38996b144423690da995b4f7406b48d5823a052a295c1d92c190796b2e81e50282065c65a852b11aa2bf635c86b318e5235687b8fea8a5732d40f281972536235496280af17de312c63a8c9306f61ad47f541e5996a597427380ab23fa32b41f09105085a15d42be929b2d22101c0f28c71191e31942958c9083cb02ac65a8cad07c25974882857d09ce10b42ba9691080e4a6c05381e515fe2bf45848b0b0a571ac485641e583ca14d40558cb5195a15941f0965d220a15f42738579085a1ddc295847b0aea5a4420391ff215a408c62e8c5f08da31828ffccb5195a597421c80ab220a139c1f0857d2d2215e4216853503ca15943bb852b08f6151c04d80af0aee5a0c3bf8c112536235496280a723fa5a6cb1990eb030e073c059969f0c3e5a748ff9016ad3f312cb458c68ad3b187c35893bd202d5a6e5f68be30d622fbab4cc5810d855a5e2d685ef0b024d2ab4ac5b119e61932b49c3e507c216242bd864d08795a4629a81e50aca1dfc3bd809b01563044b2e84e7015e029c2a39691195a44c406492eaad234414216857500b6114ab47c69b08f5597e34b934aabeb09242e685eea1fb16042f74cb5a5361b02656c0a72d1e2bfcb2e88d5258a47f4b4790fd2536139c26b8c3f23fe32cc6569609196947feb2e88d5258a30fc0ec83af015e14d40f285650f224a6c273809b0156118462e8c7314ae2f8c6358a5918ea52bc60885430d9e0e0c6369691078e1bf460288370ca622ca87ec8d5258a02bc053809b015614d48fe81e50a8e42f457f8a57187e2f8c52c90fd18220dec96092c3016647fc60250fda1fa1e8c3cf8cb2a1fb57d4b2f4bcda1fa0dec1b38bcca3ff0ef49e081cf1e5e083c8ff569183ca151c06593c126f15a3e29a90bcacbf42f4629565d8a6a07942b054b9a972597cb2e568da5425a265ea837f17dd4a861bd8389189549ee2c386c6878b4a8406d40d383b2034c93d83c4935f26bc4d8802691ab14d40f288d50ac15a1e2c095bca17b42f47fa9031095639baa8dc4a71fe143ce2ba857f0c9923568fe80a70bee139c26b809b015614d40f2854711aa52bc9b7856525361e443bd951b1d1e43cc5ce8eb903f64d5c22993b908b20f9410e82210382071c97580270b02052c23d8305020143ce05780c90236443c9e08433238e0e94a0190f29d1f01ec028805708b1235605580af23fa029c2fb809b03ca151c46a814900f604cc028805527825a1c96f96891d1e2dfc5d18b9915be2e3c05a968b88c25002b44d53b2cdf3f4cb378ecead0f07942a387b12d0d235605791fd014e23540cb8141234a17dcb448b6d17462e6456f8b8f08c202dc1bd9400ad134c94a9dc32b065e312246ac0a7015e139c26b96892d162fb45b68be317ca2f84a9d879b0bc21ad4367865111aa19dab45d68923fa029c2fb84e709ae14d40f2936f0aca4a6c3c8951b0c3e2e74100968b08723b8a5cecb9d174a2b7cb048b8ead17080476f8ee11c863b4c2f084a718e55a2605791fd191e31c45d18beb0d6a08040f28ee525321b02b43c3b7029249640c383d0ad0b144435891f480b7103402d910ead07304413b948d02ca4f043be921b25d604041a5819cad03015c03d551b989632445858ba7192631fc0ec83310bc21b3ca8d83c8acff3fd480e84951cdd) (q (ReplayFast.packedGroup 6 0x15142a18465083e11bc2708415192913862a2854308de119420f81a5193e14fc64e80011aaa14f42338ca10d623252237c465083e06940008d550a8a14f423784e109c6119c64d86b9194d138e2378465083e151429f8ca289c311bc232841f034a00240008d550a8a105464d446f88ca14fc2a2841f09ce355435a8c9688cf4a643d4870b03765634b54446584be0fe220ec6b5197d105e0608458882b36ec25284a91b0e505c67e43fb8f5a4a721fcc5430a82355465c8ca90a8214fc2a18cb70d624f7c65d41a58a82150c0d28c770a8a150c29f8527083e32721f5c5410a7e32020d2c1a504bf150429f84e7190106c66368c870d6232120d2cd550a8a14fc293852d083e325c35c8ca481db172436c8592801300246aa80ed034a34d2004c4370012097c0768d550b3200041fa81b119b1097e07686711aaa166400085450a7e097c1fd846510ea227c67484a9220a0104670425f9aaa166407686710e46105c00083f5085a3352004cd5501da06946c28d5501da069443e8d8100121a9c6ae82d31a1506c61fd8d12834b19c42cc808100fa0694438884722462364233843109c103b66aa85990d2210546c481a51b7206c425284ab092636f46808db104be12f46cb83f901da369212fc0f50a8614fc23e852718f106c62cc8d89034a36e42a1853f07d621143db887b07f211bc6cb8db1097a138c0d8825e882b1a443b88d35086610ec69c85450a7e35542cc877307d6211c43884650cd6212c44f884510a200042a0856f082a10742fd876b0c9a349c38d851e8ee7166425284ab0926368467d8daf0ade03b41fc8d93283e16042c394410ed6336469388d910b61072076c5450a8203b23b8cd430d2235542cc81a51a691dae2a28541294e5234942845718c11d9601f91048d2310e46a845c58c0e164a2b8c87310a915be2cc828b0ade0fbc4228851083a34722b7c0351a0d119e66a84671b3d10762a2854100fe180420e456d8f52576a290c7a90abd119e09f8cf8882f17f4b7288630c450fee11c86710a8a14fc232887110ee231c46085e90bc61acc2b6862280fb151429f96e508ca019e438885c8003000403385af0b660fec340867100f90fee2d98d5080fb15142a0853f18ca3224a578c8280cf00042d78d150b6636fc2ca8d550a8a150429f803f086e10b46dd8da30e465b94430885d10a2227c43888c50a42119c8888175019e09ec13f91131a5100060008d348013151429f867110fa11946c0886f10ea1edc44f83f919d235f4254849b19ea507c6c140019aaa16540048067000201f40198417094a06941f5884507f621ec23744178af216546de8cfb0102069443788711b6a1edc42383f907d6364c249941f1b5d01f60008595247e01f41f783fb908a211c3db887107f202046d88d971b7212f4271825f887a107c1fd40818a8a14fc338846480fb150c29f849f0dce02041f840018b2a15142a084e1108a1edc42883f904be104420b800100fa01fc68385710ade34da2b8c2e5051a0a2c690456f8b2a48fc0d28d3f1a8615e42bb941f097a138c942827705d23392271c5410a8631da270d48707d61294689425f9a6e16540d28d391a8613842718f2504be343a271c035247e34fa270c5410a8612f41fd841f18ed0fee2a2854318bd019e6aa859500ce124c12fc46f10fe212c1f540678876019a076c8550f6e217c422841700020fba033cd55001214242bc85950a8a150c29f80ed07f2069403384ab2246211c43884650ce236c46dc8d97097a11ec0d8c527195506962a1853f093e1b9c1f58081911a1382033c5790b2a151429f806707d6211c438808081db16542a285410a7e21543db887310be211423283ef0ce2000420b8da480cf15e42a2853f00ce020623286711b6234046dc941f1b2d019e2bc85950a8a1504437887110a2211c1f78001082e020467f84311b3a507c6c740099aaa06946a685ab198a2114271885100123374b72843119a900264238871108a21442a2853f1aa25b942338465001210c46864009819e211442896e50b2a00240338d7504f609fc174825f010310c467c400985d2150c42287b70a8a0fec0fa80cf10a25b942ca802f247e212c44788bd109e1f341ec81ab035e06c42e282df00da089c11580090ade1a4468b876501021ed4076857104f6097e3398089010e3492004c2d3102a06c43b98299105a150c3db854507f60b940fa88512dca165491f880b07b21dac0d581af068e1f142b880ed001202042ff825e8ae31dcc3b888e9116215c23e2c1f50ee61dc40d581af036209fc30c80810fe61ed407688b08b8b033c47285430f6e15141fd81f50b2a00bc91f87cd07b21dcc3b881ab035e0b7c0368227045617142b8827b0c321fcc34887c5001201f4339876599ee33c4676918919c519ce0cc93608ae307d442896e50b2a48fc1ec85790ce615c43f986170eca33fc01e81990282440c6b647658ee21d942a1853f220115c62b88d109a2f07d442283d90bfe09fc3f98d118d5e4462662c59511b233746628035231d138e425889f09c6337466c84a519d1138e42287b70af216542a28543005e48fc271849f094a12ac6da8daf19f6507cb6e8d9289c7212c44f8d5119d235220d2cd550b2a0694422948707d6448c24f8ce1027e34420d2c87b034a124c23741a5834a2144b7285790b2a) (ReplayFast.packedGroup 6 0x1dec93c4d07a0ce12248354d019d36126c74c4cffacd615aa139c60904e533f60dc82a899f71e9c3424cf9810e0a3a67bc7790f0e1a1267ac641051d09cea3a827301160aa2679d0192022127c7f74cf181821192676c63f0d0533a6304828b294d33960ed955899c70474a964ce18dc253e266ecfc105a239d2410c8211e2d13e627c95fe99b316fc8d74cd58b0215e42f74cc58446473402c9108997f16d43624cbd85a60b941748e76997732ec16882e3209932ee74982cb1d010f160ec8381078932e619c93e6996f0dac93f417d82b20de40be41818a2a0602655cda7224d32a62bb8cf2994f07a49444ca5816e118495f4ca38fae035a650c54b26390d1e2c085790be90d161ce931285fb0ab445388a3104620a41a38345034e095417e82050549327e3d686430d0532763d693f308761a0a387c1e30e1d32560778111025e48ba0d1c34d0581036e01c96e081ab03540d180da98f3127424d8e7498ef1e640ad851519d5318605b968a98bf15649a384f697a3196c34243cf8f5e0f3a5c9c45f260923a61ce96d891bf0b5477248c7a1e6472a462c7af29e9230e2ba922a91830dcc08a48b184e2022cadc4895845208ac705488f9bb23d02446c7a12d5e118c9284887ad5e118c8d1487d83a64b6a43acdcd1bd121ceaff8d32905b1e1c7938318904f55dc26881cf01ea4f8a410ce79209e0b4474d481f81ea134240dc5830af617c23efc5850afa17c23dec57f0aee17ba155c1fd0555178e9c595212a7911ce1de87ad0cba1e3a20cc5bf0bc50c0619282071e810bfe8b687af0bed013e0fb804e85db1064a4342eb8f320cb446f883b2aa620e20d7c79726a106ae347847282bb167411c88c9261e355a08ac323055a1b4437f87930d66207c40d88e311e20bb417595110de21cbc3968031093a165c08a882d27b60d1c1a281ab02ba17fc13f88270cda042c3de87de822b1acc37f8793055a0c8c40f88f10e5a185439785090da2238c37885970bb6206c1769511093a135c175803102060c0441088df05e2208c17f94c3045a16fc08981af022a209c327866d10ea21ccb698c4f10ef0ce489b487390e652a419d81eb029d21d624e851b0216230c2f14873976a2e4c3d7867e90430c8c1568820903f207c414961290b7548406596d690ab5abc8b19624902b144447647c5912a221a3b8d2030d0900260eb908880030024afe800082df172c203416b82de05aa3b5c0372dd91c3e1cd93128d23047c1f5c1df029906969b3872e801300242a2853f18c500260d2800900024db43a186c0834b00240d283ea8cbf07b41e645c58b5a17ba0f7c1ef0ac106963d481a48adf4bb41e344e188a613848874427a95e31b2004c009253a06942998008883b0c9cacd400980021b042a0853f0a86002465b80010a5a150429f8543196e1c2c20f95450d3615ba12fc5cb287d002612f85410a7e320400481b92685105669186f084bf00240e0928d034b1b040004009834a2f4400481a52c3212f4000844b0ade06c629686c0834b097c00440818d3646e2004c0090a8214fcaf88c8080fb0f942d885c480132f44004841f00f9002600081a50d361e1cabb865f0cc600242c9407d800216d42d681b1010235fc6c3867100f9020604096e51b46343433896ca81032144422885d10e20204a438d14836300042d88d50834b1e1c3b5841c801314fca578a60800306940d884272a9606c42138527000206940d884270f8a1ddc6aa85450ac206d4282869118b900060d281b1084e10543bc87c5001200046aa8545220a149c00580410ac206dc26991cf0e1e317220ac427036215142a18415295e327a20ac427036206946aa85450a861dc440a86b1082a157c315852903722f4465044159aaa20543588427036215142a187a9082920562a28543192a1f1621394af03611dc621381b1034a1decaa5470f9b6e128c67e416b82d6009a348c691093e126c2448d8509f23602348cd83092612946d684f91b69109e2a2853f18c606c40d280011aaa14fc34883e70e1e11d45308c6f29621dc42008593084e443c0e0928d191a1ac46454771a962114c22c8427038e5b542c9470f8a8614fc63c46918362107c2a1853f0d2206c46aa870f0d7232aa348c1b1034a107434887870ed71e0c22593ed09a11a460d88691038e2f42348c1a5083a06c4268878117a213860e0844d0a0d107626784cd038e1e1c22c43f98f5214cc2af41b187d606946aa854103620fe42af41b187d614cc6aa854103610fe63d481b0834b150429f83f9034a138420e8d548a3f114c22a8787038e1352233c1c10a0d069628f83f9034a00042a1853f0d221dac1f387710f8a32f456284668f8b147c0d287c50a5a16623e2c3f90ed6150c29f84bd18f11dce0f3964a8ee3150c29f910f08a6070425e928d19791dae28f81a507f21a442b7853f0a5a3232387c56f0a8614fc2968cbc8d23355427086b107f214fc645459988a611543c1935c8adf13fc280878326d514f60b892748a3f0fe42708d550a7e151435a8ca289c714b427f44e187f214fc637446788ea52c220ad4af19410fe62738d5507f2149c2a08543197214cc65486b119750fe627383f9034a52b42738009000235542a28543192a15142a18c9f0a7a10543588467194111be38787130b25119632d910e834b069400480011aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x3bba50dcaad06f204545618b93150920961f183e7146628bc50f83230da2544426b84ce8fcb0ecc3e781b30fca20945698a33071646a450d4ad382fa2b4c19195129c7b0ecc98081d31bb21fb43ed8113022e38f47784ef38f0e0a92778c01b05e2160c111857b0026006c2c1807b0bea3ae44c99589130d3bbe00d857b0b06004c4cf807b0bea3ae2556c1170226467c1b28e7d143e04545564e7d87c60f9c27384ce9c7b3a0473e83e307ce4b143ea8e3d154d3a061f183e7156238f43ea4e7d87c60f9c95b87d51e261de426a87e7143d38f63bc84d494bf05d401080130161263e1f283e7142614f452f40a1946e0734777892b0a6605d40de8dd90f56488c28483650726263c29680a115722a0c9e992412945263e0e98a7f144e2b0405b846102b24aba233c7ab237d06f60108589037a536c1e781b9072609dc92741bd8f56163401280210b1206f49b482bd1c7a09dc4c7924f0ea64cca0dec7ab004216241f283e7037a0f4c1c9873f04ee39f4233924e837b19741de81b9037a3a0488b878f061a1642777d67d146d3a6e5008d33154d3a4e30f93f69243248469989368fd31c3c5c496cc839b24ac51b81cd0fd139e673c8ac30f422b2a73cc79b0f3a2b026f4c1e3073e475a0e6cde9015e36b40f1858d003600842c4858323363a4c32e87af171245b413b87192d9a541c88482230382073473c4e93815e15ec2c4919b0c9a0f841f2843c9bd3466cb62858d0af6466c0f186bd1b5a0ce41e6819713370f841f283e7217a4034818902309da2a4a4c7d22704865b323f4ca370042004c058899b131e3bcc1f083e50fd237a473b864b087939de7498ac69bd328dc01080130162263c6ec8f1520251fa66ec8f15260238c43f4499b9d360a1c77747e983a61fa40be8a272742285a3f4c1d30fd245f461588a5260a4cfc53f498f8042004c0588ef31bd2074c980827b1bb20a442c680250b120f5c8cf86a3050e0e7477781730e323bc44c789871336267c13089929bd34b149808dd91e2a37a47928e772cfa28ca73bd305114a45f479193cf294639da792cdd91e2a4da40e987e706e23c9428794a30fca45f441488a5271e15643ce8a089e4b0f941f3967d157a1f543bb84fe9e470d9465c4de9a6d2074c9808a27140259f45638de902fa1f9441482ad27b53c561f083e5087a190c7898ac108c229fa789c45f08c62a0a779cdd912c2008400980b107c20f94779843c9e23254469989689de71854321936f12ea4cf44b84ef1803615ec2c180130a8e0f540f887b100f617cc75c82232a0e39e2777c3e507ce4e0427f81c10f06442274dc3e507ce4e0427f81b50eee0f4a749c50f15793a0601085890f061c3413b91089cfb009400d80210b12160cb66827702e6088c92781b9039a071c8b68e79861a44d273bca2302ae4e02729c65124b938f63d583932b1e47626f4d3011bd138c671885150a362ad2718c9710a1a25b26f4d3691bd225544a888c112f137a628d8a271402230456148a19142147428d8a949143259428b897090cf4a4c43388a08d5b047c267417b82121ae40bd426186f2056437f83b10f2a194423080b70a8a14740be921f034a1f9430e882910ca22cc35692fb252652ac2e082609bcb089c00d801300f5138e1f283e70e16138a6ecc66707c60f94065845a9b9b0f841f38dbfa1ae42dc24990de9b77196c2294db58f02591a6d6c16727012a7e4b2828b8516059c5498165143607040f28a951b7628fc6da87a5153e36b4539845f015e26e41b492c09b5b0f8c1f2845b0cce277493b8dac9b774c546dd4dbda7a64b649884dbb851607040538933153e079454a81db07c20f8c1f28a9b0f42118c22a8a730ca210f430a91a6953f0f8c1f280b5016e2a7a6dcd1fd1b6f02bcb494db5814e24ca3afc0cb0ebd36c687d92249b5f27dc6998a8e953f29cc3af89dc85170a2c5518a9f071236b605789b8953f2a7c0f28a94953f0a2c5519381152614347f2428b8b1a15ec1f183e5153e1b0c3ae8dad0e1a4efc3ac828b0ef61e9c3d587a913722a6c51f8a9506f6029c229832d03ba11c44998ca514e536b62bd858d0d862a7c01283e307ce286c15f81df033a0b0c0a0813d025a14dc2678a95151e1b3c26e8de51b5a27dc156905920920b947774dad863a0cd419b8a3f13260d9c0ee951d04723c1a6d3d45922ca03ec88a4da58dfa49543c986b1112655fa6d1cbd926f936865b5832d16f5367e0ef93c09b3b07a43d78d97866a45b26c9c36d270d363e6c782e51975363e6c78e53059e39126c7c2cd05ce3bca6c4c5b117f9361eb6184689b0b1a7c2404355aa2e0d548d54d838d061a146c0c5cb242135feaa48b2c9afb081c7ae4d75829245ba6b6c335240135765c588c1174d355e22e8b989aab139c2b34d5183ae143c7784d4d80ea58e26a4c65b2319208673c88208c0b146ca9a83852aa220e2301c6030c0a1e3a6a1d5a92ad133f667e83d299f7197467d4d3f9d5a393c1698e7c9a730b7c16b90a29a6f192431b85929a6b0a6c99494749a531de48b64bfda37a164c3049108835f1ac40d74bf18eee1aa2576caed17e22ff2693d39907961e3a692c26f0cc249e2690c0ff223d347629691149a2f3c4479184951c9d345634d84809a2738c471e8f150b2e3c4a688c39b2385343e87290e09a1b077c0b1814e9a17) (ReplayFast.packedGroup 6 0x1a8e4cd8edd0b1a15ec01085890b060f9416b82e313a2521c422880b139a2534351837106fa138c0508a37138209d4a5489c50a1e43341318faa939b3b7416b82e313a257dc05489cc93a325e41f09069027a3a5a4e6cde512f126d61f283e720ae4154276905093373b744bc83e5136a266c16b82e320da04f474f49b592f20f9c16b82e320e604f4751499b9dba266c16b82e505c625e42c6857b0a721b14756813d20fd266e6d6962712f20b5c1719079027a3aa23dcc02d0b461ee410149879016098a4bac97514b125e676e8e1307c625e41f389871f9e09244cd8d3314ba0f9c80d858d004a0b147dd82bf067a263c2368a589337006c2c189ef044a0c7c05049879c2625e41f2900907ce406c2c6857b1336261c7dd82cb1fc60cdc4f782ad131e13b481289ad8ea21b124c3c58d004a261a4cdc58d004a40ac1698fbb130f0cdc15e49798af6263476e965304723d2c90290268b8716a4101420b8b86082a4bac3e107ce396485c8ead092a43624b4c7810ead256629c932092ab076c3d287e50ab622a461582fd27a629524a4ca0d1a662ac23f2c45f0f17295417ec3e307ca36ea0e6c11f1cf9029628d81d70f2e136492a93470aad028605080a5039a0bf44ac83e707ca1e2c29e8a4302b6294437e87e5148e1e5c1c581d702f628fa3f2c0a1129202a43f249498cba32723f2c0a1014a073417e83ad135a0f944ac8a510716376451d857b0b120f8c3f2478b814a02840e682fd12b229441c58dd9147615ec010858907c60f941d3878b135a09dc93787e59496193430f9091212a110484b478b815202822c8c95512fa23044a842fd8b1a009417e9301057e02fc00d858311d616441118bd305521dec14391908b231f5465c877b050e49e217ec2fd256e0ce403c94bd04a50bf62c89279017e0aa417e81ed0036160c111833511d60d2c1e6470f9c6239dc4be46a387160e1c4e84591817e07b43bd83d30b22504c3bd94f503da04c407045918ef653d405f83bd0036160c151951f054e359447542fd83da00842c483ab04ee342c1e941cd814a028451b84e323320e4c0108589296609dc93c878b017e4b7c3d594f503da0ef4012858302e6073c3ea9506837b0e1c8d440a5814228dc2c680250af600842c4919b037a36b405281cd057a206c13b86bf24f21dec17e9224839b06f46d6919b0b1a15ec9b486bf039a0bf60cb96c51335073605f8021014a4f440f0801b0b12160c1e983cd0ef6359493c881b04ed06f605281bd26d2078405f801b004216242c193d1039a49e413b8391103635941e641cd83c21e1c3bd878b0f0653d4912830b031644d20dec58d004a00842c482bd014a206c13b92790ef6066c91240a1946e073405087e5037a1644495850907ca0f9c35185350e1e4c041cd8d1123364f5418e87770ef635ec17e8cb9133d0bf617e88c11972261a17ecacb158628bc61d919306e60bf2387c58d05e2009415e870f233627444e688c11352206e1c88db08e1f14e42bd8535125616342c4864d0a5e206c362850907c20f9c3878aa303323d9a40dcacf15822ae454d838903b61bf49c38aca8e1f187c1c49181272e2a52351c53500360bc42c18227044615ec2c68025057a24ac2848dd90d460804387839b1a22206c75c813d23361afc3f4ccbd19751c3e2c6857b0b12160c4da89c9138a02dc328846103b6464ca1188a90472499a351c57b0b1a14e436296c51dc9164649581bd12ea37644b084610b1a0bc401282bd0036160c2c8822312920c847e58975129225e440d86a30bc23ae49818751027a3942351c97d129225d42c6857b12f2206c35f85e10d6640d22c8c339125606f44ba8dd912c211842848021002616444be88e9016116461ea897107ce07a48b683cd0ef225e41b283232ac6135c26e91b912d106f617881bd0b224adc4a445918f5e19742c481e30e1e2e24a6d96cd0b22090c34241bd8f5e006c2c48583044e088c3f4801b0b06089c11191170d4624ac6ec896112e2117c351897103724c4c1b294db063a071c28489791412558c4be967d037928261f183e709ae1374267896893071e6c4c147e5814228dc3f281cc930702dc23086510bc2490a412c5e128451f9649585090fca209452f819b13052696186822293072a144d283350b1a15ec506838906721afc50489830d6608047864a85a6025a8c3878aad150a0cd45024aad866a2802542d193114a233c19a8a0d13d2282437f83732389269619a89a494bf066c8e148259bb21634012896112a207a49b4833529b625244ba8461104a4c0450fc2bf11d520964ba897d0af616244a6864d0402187c78f47e58f56466c4a881e91b2d028651b81cd0142297c980892b1bb21f9405b8a89142e20944608a848fcb297c980892b0a121f944124a1b99ba3b92412c1d30b1a009415f882511d6282450689e90f261bfc1bc817b13ed23ae0f48335023a34a418b4825804a0f941f3815702b6056451189e90a0e0cd408e91208fcb376441293010036160c1f283e705e20ecc3f2815702b605645118a33142e141c37d87770f0628bc3ea922307161e4c36891c506461acc11188f711e20a9447288b305121bc432885db244e28aa412c3e307ce14fc2a1854514fe29dc27386ac8fcb0bc498081d31bb2006c2c18e3d115e23ac3f28113022e209450d8e810446)) (q (ReplayFast.packedGroup 6 0xd1454a8a93151e27dc3ed815f14e6068441f88b70caa2774050836d0dc912ee53585dd0f261bfc1d889d107c60f9c6998acb0e060d1454a8a93151e057c3ed8a73034220c441f88b70caa2774050836d08e20cc41a4831d132609549ac41a19156222c41a85570aa64a3c0d0844109751f6e4e88dd915860bf44ee893315365abc32991d08e070f8c1f38d33159629ac2ee87930dfe16342bd80090d7a0ec41f286b10e062a9c5678ab5102a11b441a90cb218a22dc2228a3b14fe0bf456047038bba29ac35883e307ce34cc17887930dfe1c04552815f0e060ddc9c3872f03ba23c4050882925ce274a381c9d109d214da380cacb0bba29ac1b990e90d9e1ac43c986ff270e1cbc0ed81dd11e224ec05094051586278432a8a7a8dcb0c9c23845dd801229ba1ebcd3309d10de60e68ab0822b002453781150a3a296208ac37914d61e4c37f8009067a27442c6802507ae0d14b6282bf0e5e045447b89f711ca1bcc19688eb146d138e2a28aaa87af16342bd80090d7a0f841f38f6702ea34a2004c4e3051600221a2ca6b07c60f9c42a428b87c20f942998d0b08790026535828b07ae2ad400489c101522ad42ee8345146d17764e88955127500263ce89d107c20f9431f82fd14f6177449d80a7087a25b4284815906ea00222eec9d12b3a228c457881110825adc050962913c10f5e1458a6314b218fc19e858d0af600842c483e307ce142c1eb8539015e09dc2ee96470d8647ca2eec9d10a6e3eac794827f21b90f5e4ae850b03ae274453585dd1a050a2e5338e7914d627441458a93156a0f5c53d8dd915862784443893a87af14fc55183b113a2194437288b30e021c0c1eb896d03ae14648fc85dd914a45f4ac443d788ba1944488871b153e2744b0288af108222a446b81dd07ae0f1c92e867706d217742ef913c8dcb11744e888a323f2581454f896c85170a2c531455588da4832145ce7914d627442aa892b15860a2c328865314e6276c874850b014226f41939472851739e42aa892b14d60f8c1f386e508ba1f6c14588558d9e1b446d7428b8e0a15041d889d1116653cc45189652c0a14e4145839f146d1f6e73c855512561b9422e87050a820ec453589d121d2142c2a988a311661b241f183e72c8e55dc52e46e595860ec453589d114e643a44de86d129e6029c4b0455582be1c142a083b114d627440ed84632d5e228c37286cf0aaa1f6a372c9d12d5e228c2a08a6b07c60f9c3728a8f1a6627dc36887db916619443298a2f14e51b964e896af1146150428587db0dca1b4445986510ca629dc6ec89de8dcb2744b5788a303b635ec45994230dca215444380a113a51f6e4e896af115e228c0ed83e307ce27646bd88b30d92135408987db016a02dc6b74d7b8ca2194c6b7c9bd1bb2274a4ecc9d12d5e228c0ed86d11166194c4ec80a1064e21524f2c6510caa27926b2c32722c12a8e1f183e70d9e1b445514d29804a004c0884d118f2e0e0c90c92152729342e010801325364b84683c64b0161284ea4f9604901b166c91685bd10190d160f483448037274467288a91856076c00d930713b1006e4e88ce5115e21043ce829101425adc9d58381003526be495845f08c6295417e8a6680372744012801b0042004c4ae89d914260cb4aa1932d135d340e3ce8e22997b1eaca7a4cbb9efa3b3c13f8fd4910f076c4434c3b866a2b4a5c9c37f065a11c2569c58d004a2b4a521c3e507ce22cca0286fd14852b4e475923d27cd27563cb96b922c656724e4c0bf1cb526861f283e71166501437e89d50a7a27822c1c58d0af616242c1957113422722412c65110492b3e1f183e70d9e1b4474d4acb8a8615045524ac387c60f94af249f38f5a1a0a4dec3e307ce27cc6998a7692430f8c1f38920934326841da8653116e1b3c36889bc929314f4519489d8f3a27441f183e70de62274368894893a70f8c1f389d31a66277a556c3e307ce1b3c3688f10955719546b74aa3954a34cc4fe4a9fa33628da542c48b2165297e2428e9494a33b3cafb8fc49497341c24f848720ed06fe0df814e948f0ebc1da80a113c5290e55a853d144d28fe3d18676947719443298a7f1bb2278a4e8c9d114b2136c53549d193a22972517cdd913b92826555932f126d274626b89b4939b194c54149c5a2fa20e41e049b98dfa1e6439749b587c60f9c3564987acc23b720e2c1c50f1d03ae01a85a91a0603aa4bccedd04523d2a4bac74f290925360b2835a8d470b941718eac8a6f1a8c1b28edd0b1a00942bd85890b060f944c3894d0a6e0e641d0839f0a6214e415f89c5138228dc4da82c529ee142c4dc494d8b1a15ec3628979129a04f44ba49878026009408889750b1a15ec361494d8b1a00941f083e5129a0b7c1629059219e42e415f9487067a0d2c42289871f5925362c6802507c20f944cd9069057e521c19e834b108a202c4a6499ba07e0b4c83f494da0da098c7cc46a39dba0f84351908d290e2124895894d13360f9c84c83e521260f84846858d004a15ec00981110d8a3a4438d849529be26e432590a093370f9c84c83e1211a16342bd81750d8a14e484e848d153d2536851897905be0ba4830813d1d211a8e76e899b0d460b5c17282e313a2521c424912b129a0b8c172858d004a15ec00981110d8a3ab24a6c02500260f9438d81111d5a3a7c3a694df1d55) (q (ReplayFast.packedGroup 6 0x23dc47888e5148655e432a89e3065a02821e7ca5914d61ac42c6857b0d7a124c1e7836507ae0dfc51b43d785820f9c5358acf148e1e4c1a2854514b227441f183bf03d202844f186551486238cabc831d07a21de4b2343cf8b1a15ec35e8a5914d61ac4249837906ca00941bf8a37234a050415e8d8e86f30de41b2837f268a28da1bcc3e307ce0f5a160c9d114d60bf452c83790a2e0b044578841114e2394b6280090b1a00941f283e7172628dc1e782bd097627a429e89fd270a206c4a844bb8da20c8cabc43cf93a229ac17e8a5906f2145c16088af10822e4c51b858d004a0f941f383cf0a7a287a1e7c9d114d60bf452c83790a2e0b044578841172628dc05088a911ae229446788a711ca22ac45196c50f3a0d142a283cf0ece1da43b686fd134212ecabc832f132d12ee19a92b715a62ae447a89c0879f0cd40f4872f06ca0e241e887af1876160a1bcd6c50a9e296417e858d0af61af40048a6b13a20f8c1f283e7146614f455e850b0582229c472889d06460cb41978a0d146e267c6998cb915620e44236853b21b50d1652c8a6b0b220d145318a5905fa002453589d10f3a29bc28b83790582229446796bb131d0de6004898f13a229ac17e8a590a2e0b0445288cf114e23943ce8379068a16342bd86bd0dfa1cbc1b28493079e2962249c9d10a6e0a0c79543cf94d627441f183e507ce591c27486c90ef21e1c699957908b627bc18e832703720f4451b4379868a296417e800914d627441f283e71512285c53f87930a7a14fc28b82c114f6229c45188a511561bf444488e51126233cb5d872f06ca0de44de86cf08da12e40d3923a86f31e4c4e883b30da21bbc45b95790cda0c741938a83079e28da1a2c1cd14b20bf42c6857b0d7a002453583e714de0d1435890d085fb296417e84bb06f213cc004853b09d6263a17ec5dd06f213cc2a9858d0af61af400483e307ca0f9c8628441092614ec29e8a27142e0bf4af28588892729ac537879307c617742c6857b0d7a0f9c8628553088236cc279800907ca07344c78a5512ba297422986cf0c9e22e21bcd6c509e616342bd86bd0dca124c1f3837921b5124e00483e507ce1c3c450894886f30de42a9858d0af61af424984410dca27442468dcd0e030f8c1f283e70e0613a2372c58d0af61af400483e7039a1774537898f196a29722eec59114d5124e1f183e70bba129424990c28bbb0f8c1f385dc89e71c046dc84f28bbb431424690c689e71c042ee96c51b5a154c2c6857b0d7a29ac1f083e307ca0f9c3728a47156a10f42889685196a065c30a90db154e13cc381c51f14a91b9638085dd2d8a154c2c6857b0d7a0f8c28b90c708821b9452a45dd814e1772380d6c50b1a15ec35e870102060f9c1f08f668e0316342bd86bd07ce1c040cc8ea68e0314bc29a83790aa616342bd86bd092a1c04395846d0e051c061f1844103323a72279c44309e611b4537800113a20f8c1f387932d7623e447888ab11661b44567845f08ba48644908a37265e28246998a0486f30de4380852f2d8a16342bd86bd07c20f9c85a83790e020f941f190ab0e5611b429a87038f1629541f183e507ce2b0c28f89370e062a9a395c3e307ca0f9c53d853515860bf428f8ab512761c0e231944a8e030de42a9858d0af61af41f083e307ca0f9c6d696c5217642ac85a84ed14f61b9617e8db68bbb02bc6dc89452d261f9456343798aa616342bd86bd14d60f841f183e507ce0de42ee86e50e021ac44be95ab0a2642cc854846d08822ac428f8a888e030f841f390bb216a13b44b6851d2b551b962c6857b0d7a002453583e11466288c3588511217517762c6857b0d7a002453583e107c60f941f3853d0b3228cc50b86b121550de62c6857b0d7a29ac1f083e706f242d42c8c6b114dd0de62c6857b0d7a00241f083e307ca0f9c1bc90ab097614ec29e8a17144e2b0c17e8589924a118c51544bb801212ea1bcc00914d60f941f386b1146614f455e853b08da0de22a9c58d0af61af41f296c5201912ee0e6834594ba11b44c742c18f3a154a0f1c3e52191068638683971ee904562c68025057a4e92004c00903ca0682004c5dd14d604544b286b10b1a15ec00486bd067a00941f0801307ce044415f83730b22426c47583a68343177408a8009067a29ac2c68025034225c44b286e5146e0afc4758590834317740d08dad03c62a5455a85110689078e0d08dad0bba29ac0f18a930a1a12ec46089f683c736b453585dd0b1a15ec00486bd067a0094010858907c20f9c35885170dca47d425d80a1058209e482d8faf067e065c85241a194b2142429781a114d617741f183e7068a078c364964483c71b94050852f0a121c040f189e10caa194c53d82fd15711c063728a370a7e1ac43c986ff076227441f183e507ce22dc45a88b328c222ac47288f10aa655e4397872b063a0d941bb86710a3e52943d780a7015e2bb20f1c6e501420f8c1f283e703c6147c4f289cd13b5078e0af86e5146e078c28486ff05fa1c041b293128e031ebc358879313a24e1c39781db11ee23e447288ab106a55e42a9928f063a110ca7a892e8dcb1bfc0ee8d92868b177453584bb118228020d0c4bb0bba29ac4e881a1068a2a9c5678ab51402155e2aa87c510290d162ee8a6b0976068438088c113f106865658a6b0bba1e4c37f83b113a2) (ReplayFast.packedGroup 6 0x1e84328919727a509862598934822f275c13081170ec61f6c450845f111624fa08bc2610be6275c08b81ff03f607f43b193fb22ce0a8c48d87870c9e1dec3c1893f016607049cd83630faa248c3d081fd124e0774155891d06d23e1c76c827f11b90aae49381dd1246247c29f82ab06d6111c4a1831f24d6112628b8930888f0e8448c831f24d60ec628c893086d70ecc0ff81fb03fa411c7ce88951ec50aae057836a822f17cc4eb81ff03f607f49fd82a30f0e1e0c0e0939b06c6045c4c28981055a3ee208bc9d7022e28d4a8f93fa822f09840ed853f13ae0ec40fd81fd0556045c22393ab194a4fec15187870c9e02cc9cd889d13e1111e15581ff03fa3ee419f8f86822f0cf41df81fd1142222c08b836506da1db43808acc822f02dc0ed81fb03fa4fec15187870c9e1e0c0e081c72736280c08b83271591045e3d283af08e249ac3f7883f0a12135c4358449088e0fdc20884d30a0a2aa455b86d7022e51ba155c9d704c20aac0ff81fb03fa4fec8b382a30f0656c451448a1876207ec0fe916715010aae0ed83b103fe0aac93693ab194a28541f18a790a1e14344af93a5150d0aae1d881fd06ca0aac50a88a1134e0a3c30a933c914307f499e828105063b22130c26113ae0ec453e85f31332222c55f86510a8a07fc0fd81fd0ec64fec151893d0fb61e1c3bd8783016607049cd836313fe289444e87d5148922761d981ff03f607f43d181d91f723e1c7a488958682223e1a182f505ee46ea445c1fb03fa459a2f9c9d703f607f48b385f290ab137caa6482dad7a0e8a412c6c9063517ce4eb83b10ec620942f987db127e117c54045f38afa161411381fb0be63dca412c9d70ec6089c13081fb157e1f6c3ef8f728fb709844eb83b1104a1f6c49e482584c2275c1d8846308c229f240aceed1df20b1c725436b924e248c1b589188fcb4b2493687db88ba24b23e2c36d134d1efe3df894b06d6269a3dfc3690702254a3c5c9ab149e0ddc507476d938e29241b48a28855707fc0fe835b06ba07043c182aa8aaf0db4b2e43b18196199c155426183ca275c9fd81fb03fa0a8c0dc877b0aca275c3b193fb03f64df40fe9167054606e43c3939b03fe07043c18363038e1dec2c780230032007c00885090c56135c94c852709021db43df87c5016210ec13d828f06ca0ec45468aaf143a243c4b3826115510ec64eb93fb03f607f48b382a30f0e4e6c0ff81c10f060d8c32783b114421e2c4a943b184f615144eb93fb03f607f48b382a301661e1c9cd83b10aae25ec5668a0b03a6056423081170fb9155e1d8854513ae4fec3c3939b03fa07ec15180b30c9e459c37f855715222a644b189f502be1e540e993728aaf275c9fd8787273607ec0fe91670aae244c4b58ab704c3074c130455791da155c0af889b129e1fb49fa47c59286247c49189391262155c49a47bf950e27c45388a75142a155c53c478b93ce28645148a3107661b5c3ca88b88aaf1b5c2ab476d8f0e56520c0c1fd051e18540c0475983fe429478482d320951cd60ff81fd072e4822399c51513711cbe0ff81fd072a2532395c58f0afa1b0a387c39d03fa33d2381c1fd0e03192c14746ef8f2a3a4a1f1c17107c51b96004809525d519b639a87610e65177615883628b23173412291e28b1b12f49ab458986be0d6c307948c8b070304070457b991a2d5428a8c808aab1974416448b9dba122c76d45538b7e167411685e48a6f16a42cd8ee089d700cc27544f39cda31e473744eb8f7e0fc2249d0f51fd5111624f848921650f9e24d8499090a42d21f2c1d703aa074c57d43e383fe07f438b836287c307540e9892687af00240e380c50192054c06d814e879f118c98543798f4a284a1a2c357057d0bf61439398858304fc129428b8c860a3a0f1c6d70aa9073628c9588837b2254447411590a21f02050c7830eb100961c894a480431ad419693c2803707a419a87ab07260f42009c02f1ab1002600d801312ba274453580a114c600244c78d03115e210401283e307ce008429b89b109d252cc6998a371aca27ba010c9d114d602845318009131e340c452917d03ae2964289815b0379006e0538013814227441f183e70026006c29b84e91a66009400480af022a26a200dc0a1004a29ac531892b135e006a009c95d014227440108013039a13a429b827b016107360108013016226d40e6850905160b04012864b03c50b060508a6b0e02298c4958a67104a26320f1c3e307ce047c26a87810ef200942c6857b0faa28dc0f186c30ead0a2e1f183e7023e13543c3877919da00920f1c0a1004a002453589d1072e54fc51341cd804a00841f0801307ca341c21e40a18516009653780a114d60d142a287930dfa27442c6857b0d7a0bf452c86b1058214446d483cf2d7623c41eb81e3088a22cc36886cf004a434c1bc81cd13f10b061e78a5914d61ac43c982c1068a151417e858d0af61af400483e307ca0f9c5138a47159e14f455a96bb218223c4521844521910f3e1e78a590a2202821e7c3cf004b028437e8024814300244c74025814216342bd86bd05fa296453586b11b52078c1a283d7088a1e4c2a2872f11e222cc52c82fd0b1a15ec35e8a6b004a004c0f28111155a042475043d787c64302050ca5914d61ac43c982c1068a151400489d107ca0f9c5138a47159e14f455a86fd0e5e)))) (q (q (ReplayFast.packedGroup 6 0x7fc0fe81812412045c12b8a2503fe07f40c09209022e095c12c825b06e207f4b1981ff030248247688433087218fc7ee8fd914523f7c22e82ec850b060498182f703fe07f40c0920906b60a144d5435b8e06060217bc27b03fe07f40c0920906e214d2142c7bf1efd060600f8011030209ec1ad80b1050a142417b8181022e0db49f9836b0aaf095c508436b8afa162c0c0827b0c9a0d6c17b876d0aae0dac0fe8fa10c3e28a44b98a4925f64ec4984436d86b60a1417b85570302045c1b689530a36289229ac1fd1efd0d6e08b818106b60db612b81fd0eda3dfa1adc18105ee155c142827b0afa162c3c5864d23fa289428b8a18850b06040fe88fb06d60bdc1ad8a0f050a1db42ab8fe50a6a14bc5128a2103ba4bba1adc76d0302045c0fe87ee850b0bdc3b68181022e07f4142931f12a50a161ad82f70eda155c0c0836b022e0a14507825702b24bf4418882f10521fac40b88f12d7e1bbc4938a4924ca4c4451c428586b60bdc3b685570302045c984883f106e20e43f588111052203c97e828506da09fc0bf8f090a4e10dc5128a191e0612848f7436d8aae4c2441c88cf0fb61db42ab866d0d561d62142c2f70eda060408b81fd1f3e4c4450a828505ee155c0c0827b003e004430f8a29016210c4678435b85ee1db42ab818106d60db4398836b0302155c3b682f706da045c0fe835b141e1fbe12b8f9f0fb710ec3c5436d822e255c4b589530dfa095c9db815f276620c4417882912e620d440b883709ee4c441b6841119e2257a398ca4114421e64b17435b82b61db42ab879919d50bde3b6855703fe07f41f1835b112a059417b87db11ee07fc0fe835d0eee0d6c0b283e30aae1cc4284925f0f8b1fbc28d87c48e6307fc0fe835b02ca060417b85570f32055c1ae86fb0eda33ac39888fb8c2a58ca398c7990e6223ec42083c3064e25da47bc18103fe07f41ad816511db09ec45cc01f113b004405847ef92d614344b747c58a2a2aca17bc2f70f171fbc0c042f783fe07f41ad816506d6255c2ab83e31482145444a89eb036a055c1ae87770df61db408b83b503f610ec2b2904b1f3e3d9452282f7052a1e5ca40476d8aae060413d836b03fe07f41c1838d0f1625344ab455783020dac0ff81fd149e155c1b48381146225344bd45578302045c2c781ff0afa07f42ab8a3104ae3e5476282d30d7e3e8a2abc1fd1efe155c18e836b149e045c0ff81fd06b605944bd81d5078220dc1f18abb0a822254505835d0df60ed40fd8ad10f3e1b4445982951e85155e0c0811706d6293c0ff81fd0eda095c51883e306b622540b28abb02ae282c4bd854103aa0c7c2ab883f07811db60ff81fb03fa3cd47ca8f9705e64804505472f907e1f5ca6e81168c0b1bec37e86ff2b5d155e08b83b503fe07ec0fe831f20723d647cb82f5052606ca1b6c7992cba4c2448c42f990824c220c0c36b03fe07f41b68181139e0be43e2838506b605944a542f98b1e15f42ab418186da0be40c093cb03fa0a3c2be85850c8617ba0c0c58f0afa0604057897b06fa155e2ab86bf1fd5060605781808aaf07fc87a4181863a0dfc39781d50f3206040fe828f03fe43d4a9b8839119e07543cc86150c0a155c396472f86fe163c2be86bf0eda25da2abc1ff03fa1bec37f835d144a28840548643295e248c5148c6114290db61b6836b149e163c2be8a4d0d7e1db21e8c1ff1f650db61b589ab113a0dac4d58a4f0e5e0e2c4ab42f986d60f4417c8a4f1356283c1b9836b131202a41b642f98aae02a408b82f907a20dac2c781ff0afa162c0fd858503fa273c4d387c50f323d0c6988ed11efe081c14a822913460f0c67088371376501445ac6cf2ae1155e17c83d106d6155c4e789a7123a1f143cc81d92cba34c445a455786d622741b6c01903f600447a18ed1045601ec70642f987a2045c1da81ff03f607f44ce897f130a0db43cc80a912363d0c6988f7f1f6602d40ec8557052a0d0441f88370366501408982f90d920c6c4c047c58f8a26aa45ac83f106e045c1da81ff03f607f47a18f7f1f66081c14a82930682268ca0281b311431b24ad6436d933a0db44c2489d815e535a223c0af12a50f461e8899d112a282c0ff81fd06b605944bd8117040e0dac52781fb06fa3d0a1e8c1ff03fa0d6c0b2836b07a2111c1bf8956888f0e2c1e8c36b022e22741e88207088e25fa44ec1ff03fa0d6c0b2889507c627ac3edc9fb18ee253a1e8c1fb03fe07f41ad8165112a0f8c1b583d1088e0c8419d8f58888f07fc0fe835b02ca0f8c4c48995128e1e640ea818087a326ac4df8c7712950dae0ff81fd06d602a465c889d12fe111c1ae877707a1111e1b580a9113a045c3ed8cb912fe081c0ff81fb134e111c1568f548fb715f42c5836b265e02a432685f30fb522762be858b06d64cbc054864d0fdd22560ff81fb03fa0d741ad87812a8d222e4e588c1134d1fbe0fe96328fb707f4b1989a286d732e41b5476d8d663faa380c1fb0fbe3ae236bc15902f519464a785f383fe07ec6b643d1822e163c0ff857d03f6273c0f483d113961afc19a86b31346081c7ab8f6905963b021b5c011003201ec2be8585131617d41b544b38b1e15f42c585852b4511c61158e0c851707f4145437186e2269c1c3895286e30dbc1b8894a888f111c1b98389134d111e4e7836f14610dae0fd8eb88557) (ReplayFast.packedGroup 6 0x76c29f8117016a0cf40cf815f06ca0ed40f9882904b6255c4868a3901ae1f746de87d10fa60974408886522fa492c98d81772946012c08381050f75138e1578a6085ef255c95b8946855b1c3c3f3894284c322e40cfc15f09c60e7c536815f09c60e441cd82af022e0d940cf826114fa270c51282572622204c415955d055a17cc4ff426182be0e441cd839f1422294c37f87970a7e045c1da81ff03f619541308819116e4c4412b855b1376338417b455b8b1e15f42c58585116909863eb93d2833f057c1b28117076a07fc0fd892d127a247449185450caa1e5c37f8257262220644098817115621ac415877525a2557497382ad033e247c2ad8ce104c1138e157815f06ca045c271892d127a249c9d5926d107e21ac98d8411111611244a1488b82be045c1cc83a10a62248c48e92771271138e0af811709c61b144148ac514fa0e641d08a251386095cb3b93110822204c298882b276e2aca414c11702be0d943d292c28d8b057c1b281171472293c1cc83a1141e26ac12b967726221044409853110564ac452044e394c228d43cb815f06ca4b0c08b42f7939e222c4d142af803e045c1488019019a079417b95e915022684566893f12e6074c08b8547076a163c011801f0b1626a41db81f10f6226bc51486ff02b20abc0b98719039e1e3c08986c909c61e4c56442af83e20edc566854702be163c2be80110a4e52a43628a99192a4dda0bec15903a6151408b80b502be0d941da81f301ae1f743e887d3102220a4432917d2622492c9ed931b02fa05dc12e804b055e145408387bb8f76217ca1e49af83a6057c08b83e3071e2adc4e3815b0a2a5afc920930693532b3449f811702be0d945248799258526860f2801f002202c43d482f7127e057c1ce8a49153214cc0f585631592135c27386b5065a4f0c55442f7a53e07942be858f0d7e07fc17b8eb0933f079449e4999a4b6248a4cbd25b14492656450814c932716ac326498f80be52d24c6c7a125012626049861104e926060ef819c92ff3c3416a8ee892fb0324013497783b64e1a36bc6ff0dad25c6a9084572dad25b60ad81d718bd25ae23181db2425259e266938b0db20af24b2c5850afa17d242cc5930e1217ba401c4d92c3917a6401820a8bcf513442c45698bd215a42f3402b805601b22e7c5cf2d55258e1969601280d00260048d4c92c30024686495d80122ff24aac0091b1125460048d368c6b002431a494f80124e0a06dc00901b51dae004876a88df002423740ed801203b20b5c00902d51dc60048770929b0024b4e494b80124caa4a4c0092ce9058e0048162928b002496a493b801258fa49bc0092c0509a60048268926b0024a5848ef801223ba499c009297d24be0049326925700249f0492580124d7a490c00927c5246e00492ea922700248af4911801246f2487c0092775240e0049352812f002404b48ff801238e247dc00911fd23de004920291c3002448148df801245da090c009024122860048c10912b002461440278012009a2c9c0090b2520c6391856a904b20940fd8eb92cde225409e8830912b07ec75c966f027a3952412c1030e5607fc4128e51045a223e46f8ecc9063390c1168e70905f057c39a83a112a520960ff81fb101e3b041688f56901f07fc0fd82e91d691fbe5348a6109ba296a3edc5a112011efe3bc862a8f171e0c34241c5838607123b6c1d907911cce1c28732839b075c0e6444589361112075c48d01d51d663298a3e8e630d946c7472f870a31da381c06527990d6ea09835a8687163c1a146efa9aa057a149c58f052517760b485dc8b8700d42e145d1999234120d1c0fb0345150638595668a6b1ebc8a5447383b25892223c54708e50bf604382fc87a3000469e437180120a4408b921a86db0c74b33435b8c1a44ca1a1c6db2ba50bd634d8ee6852b07e46b842938db644a2145c5d1245108be0ea95a4836706f47598ecf045e375a0c0d6511db1057e08b81fd05160a5498f8293052a0a2c0d98181022e0ed40ff81fb0a7202bc31f835b06e24c842a0815f06da247405a81db068626cc32a845f27a61f743e88113102220a418d88e122b60bd44d14343852649c40c0429386da06cc0c0919b05250d060af92b4852707f4149828b07a2111c14a8117076a07fc0fd81fd123a271c4d580b50ca607643d1927d1efe3d0c698883706820d0c3e7888f1166044c41289a2888f0a54145811703fa4c7a145c28b06db029c0d9436b8182443a145c36d06ce0a2a1adc1810f4e06cc057863f22d226fa145c36b06da0d6c145836f13550dc60d980af23fa270a1b6c1ff03fa0604904835b06da269c31f963286db06cc0ba81ff03fa0604904844686b706cc0c0919b06b50dae0c0919b03650d6e0d9818125360d6c1b3835b03fe07f40c09209124628a451281d908c61cbcb12832d14590d6e0d981ff03fa06049048a0f06de02bc4d541b386b606ca17bc02300220442176c109126106ce00f8011016206cc9708180852b07fc0fe818124122842149c28f0c960602142d3ab230a0a6212dca0f02b2255a0d9c1b30302192c6fa81b3850a07fc0fe81812412045c0fd825b134e252c4e1815903ae0bb41e88f4306860a5414982ad134606cc98189aa85db07fc0fe818124120dc20d9c53f022e0ed40ff81fb0f4a4eac41f883703662284459425b850a)) (q (ReplayFast.packedGroup 6 0xc7495b920102ee007c19689ea82ef0bc4191801e820f1ddc3d386ee80971c2ca92401f940e0c7c5264019925207fc0fd801924020cdc3ef88251315006600f872b0032036200fc01f0be627b200fc04b0e56041c05c8339022e007c103898a820f007c0ff810682273ee480c82d31db1012e39582f1022e007c103804a81b30cec5c080b88097262c00cc5850afa17bc08b80b50e56057c1b2829103fe07ec12695e100ca0c740a4813d028628d40ec83c1107e1f5c06c804b0c561ea400c8a1a820f0bcc7e082df1d99007e0ff81fb003d035e0ff8022817307fc027cfd71d9e0b4c7d8404d9d523a9474c404b94ca24a42318a608047375c9c98e08803f3cfc75982d31ea5006600c8aa10d662a7200cc6b90d6a2b42008c01f14ca004400c892923fa294c22f8a60802322e44ad864314ae008c00881090222163c0ff8e431cbe1a04169934b19b9007e00c892908c2294a00cc15f06ca045c0258019009a02d40279401003d013e0ed886c803f012c00f804d0172006493494ab009e045c8d081db09de13c49e980d7185622a4a7e40d783b6045c05a87a10a7e194c1da93d305561f743e885db096a2044459882505320bec2f4404f809a012c00f80b924d200640ed8117016a1e84329804f1032236c8ce8299281219dc2df85db0b2e035ca1e886110ba221c8d1889f117e1564412852309be179206bc1170ca620648ce92690f42236ca0486770b2e035c082cd6310c650f206bc17511d902e60af8117150e28e41ce839f072626cc4af887d1429013e0ed8117016a328a026c01f0032057c08b892d12860134493839f073a0e4c48c891d1246095c98888190fd60734498404d803e250c4968019022e012c329815f06ca1f949d581dd11ba20fc41b883d10d6204446b931b26221d642088597111624640bb850f124650f412b8851220d007e025801902be0d94027801f08921f9200fc117124e007c48c93051152235c47a891d009a1f9c491404f809600643d0811703b6013c1e780b9022e146c8d040b98c3e045c32980b50f4202e406b928b022e02d40ed87d9022e02d432980d710320a648ce86170c3a1e8429f83b503e649a4a5583dd00fe041411993d323421f44286871f11661f0c36a86d30bd1041608b8819233a49a403f83dd016a194c14c85bf0bb6185c30e87a10a7e0ed40f9896b0a1a1c7c412943d0f8622dc42e86cb2215035e0ed8ca28173057c4af8a39073626ca027c117009e012a00cc1170096057c1b280b9016a006408294011489006606b8019009604140af8117158a25bc1cd8391132e270a082c01903ca256a06bc01902be035c1cf895a81af02e400c895b0e36045c05a804b02be0d94a0086c4817300644cf8918803f057c08b839b0722266448e4019822e0a44025866b2bd2194c00f8019019a041c06b892d127a248c082817d12861e5405c85f3123e23044a040b982b2045c05c854502be0d940ff81fb07c2249c1e3883f106e5124408940502260a6436482fb0636247a0bec91d02b2057c1b2839d07c2249c3d183c705da5712082c1590a8e045c329815f06ca496c12b89432cee4c443d4841110262044415883711a20d2465b87610df61c14493867512720edc0f886150a5213fc3c794a90eaa12fc17a40d78096041c08281d3022e02d406b87d11022467408b8557096504160af817d073a012c0828a3482fb074c025810702be0d940cf817d150e28543ca86d714e105f60e9817d158a4b144ce866b03f61f7c568920b130505f612d825d258a24540be42619cea397c1698e4284bb4b14512425b8cd6096c4c296830e01096e3ca81d30cd6057c1b2825b0dae264212dc7df1049067e0838175074e057a083c107033e1cd4536419f803e05d444e417782ea057c00f801112860e5c058410780961e541f1833d022e194c0af836502ee067c05a81d326ea041c0ad86fd02f626da0cfc79502be0d9408b8939123a1bf428a861f11a623d20bbc04b0f2a0f8c19e81170ca6057c1b283b504f60e3c1f0819f125a24e449385450172056c37e851525de0f1c433861d107e20dc41a886b102222cc91d92d1262217040bb419f8f2a0f8c0af8365020a2904302815b02f628f20bbc6930529041608b804f816a057c1b2940080970abc532819f009604141308a6102be05dc12d804f0e1e0e3c50a93a11461013e0ed853f022e02d40af8365076a243451c8a0f0caa0f8c39a8a41149e056c28793050f2e181402792a484b7057c1b2926d0a36143c28c8a1907c61cd455d417782be0d944a9882f07c60e3c4bd89570f8a49b2083c9a707c626fa027c869270a228c4b68d510bfa22cc35b804e820b012c0cf82af02be0d9408b83b5123224b4485893d1246075c2a280b90caa0f8c49c815b0a1e013448e81770726250c9828797254a1bf44349385114625b46a886210c3622cc027c6af101e104c08381050b82013a0bbc15f06ca49b4493404d87c624e4287815b02be0d941c78735124e250c3d2926b270a0b846a8404b833e2994157815f06ca09840258919127a0ab449383b124d9012e130819f14ca057c1b28117076a07cc05a84e30a7e076c025870f01ae1f443e98c2b102221948be88a904b6056498294a30f9e05dc5438917020e041498d92d12622013412e87ba84b70efc08b895f05ee5ad4328404b89c6) (q (ReplayFast.packedGroup 6 0x1d9e0ed89770ece4f124e2c8c11915097612e850b0a1a2c624e1cb0d08ba2c4a4e0cbfb1a1d26fe07c91d48e971d2c25a49bd8336444a4ddc4ab095242da4dbc4a10946127485d49b59d16420c24b907493671b7c36d859286a30a4408b83bd04d60d444d8c8a1039d26be3cd879d191126ae1488117053609ac4a9427384e60a924d4c6090b25269e25a83630ab61b8a4d2c351011e51d24d1c291022e0ef43a486330c8a18742c949a18e7a1d2425a499f981a0c8c624499d877a22843e8499992921d6a4cbc1bb039603824c8c0e10396592a4c7c08b019925fe4bf898f214e1bac84f498f8dd21bb48514985805e166c3e5498398de57745a7497fa0ca418c373906092f7021405849798eee0d7a4b9c5d5134925be10280290ab60c44301859292db05a40e7496b802e25324b3c5a11b0e23624aec1c1037206724a1c95d12862d124aec38307022d6a2a3c15f017e257432e926f269e151c674402b848647da002c4a1299a13ac42780050f9a00aa02ec08700ba4d8236ac65d298200dc4a683bd02be33a436a8169024203dc2c8835f0eee1a124b1c8d31c95258667d92a092bf2e5c1c08383166515c62b8846880bb021c29f818d00ba155a4adc1df22191f96a6586e70fca211a4abc0bf01be478c4a681690fa5254e45086c8928f1d0430d40198dce127c00c94ca921f057c4874943871a312a4a0c4c5081124fe2cd91e4927b050c098862081d3022c0744939828624c609881ce925b0c14a224929808e16fc6614927806e01542c4d48d010e15fc2c4827092471f7cb6b4115805e01ac08a87c6921f243c1b0491f8fbe53aa48ec4f1044924660a28133039d16260af8027044a05a41588588922f252c0e7491581e6009a45cc7230e523faa0d2c15b0dfa0692447c8b9111d244e028954e921b16d4a1d490b85ba0b8477248b18c42009a3f0c8a10fc1140e4588ae682d705ac2814903a712203a47ac5eb020d23b616e8ed891bb1de43c3868291b7046408048d1823a2342469c2dd05c23c82468c3190b9217ba458c8b117c122e61748cdc916f58c480148b59dbe3e3413f902e9163117c5f4489da28620c2445c895099d0236048808d0bd121fe61e8461188d21f63d78ca690db25e47e743c78cae0f1a435c2e9214521a62ad82bc90cf1a2415e4865920a17242fa486395ea30bc22f8c3290c32b7c22f8b9890bf2bcc22f8c14847f0c94103823e90bb583c57b4859961631a422f8c8c905f17f41ee859f0d1e44fc89c47f58e1605ca2b9cedd1cda0b447dd40079dca3b5c7718eb31dbe3b6c0fb859f0bfa0f74276868f0fea15cc42f887f000d20ae1db87af0bc920a617182e51ce9209e69f82e905a2416214acbed17de2f945ea829517d1209641282dd058a39ea412ce8505a240f240ccecf05b2390a40bc2d7058a3eca409c2d105ba40fa407cbed17ca13745f448078a3614345a9416d82da05a401347e98cb655f23f2c8bf0ad11f7e2198cf08fbb0da4b0e47d983724b5a3e9c3bb023a073a1aed4d106b91f460f380bf039d1f3e3f4897f1c8d08fe11f880722c1105e5d18adf1742105c6ab47c58b5659ca3e1c34b22c91eee3d485330ac51e5e0f5811f2c0d1e3e02e8059039d1dd607f86a71a8d035e34780d68edb17c43aac183039d0f7e1de83bb07be00a239ac2011dc11c7e32d910f08ae557a387c3b7061a0c2c3628709811e073a382cee50e0340d411c8e1a8df743f435e42ab8556263a2e7c2ab0b9d03a615580e88ddf0aac42c46d785564aca36ac2ab1a691b4e1558d428c070aac30146cb85563612364c2ab1b3d1b161558d268d6f0aac4b046af8556362a34fc2ab11611a6615588268d270aacb15468785565b3a33ac2ab1c55194615596a882c70aac0b14621855656a230ec2ab0d3d186e15586988c2f0aac8784605855649622f8c2ab299117a615591248bcb0aaca6245c18556451a2adc2ab262d156615593c08aaf0aac48940f9855603e22a5c2ab1205151e155931880a70aac0294545855644d229fc2ab2261148e155870889e30aac8ef44ef85564562271c2ab0d0d03be15580ee896b0aac3c741cf8556073a259d05d2cb5120e0ea837d138a08ba224c2ab0d3e120a20dc44100925b8c23444138556263c20543e3855607ec39b87410c66477c2c943e180aa091495143cf8b020f3a1efcc19040e301a1e7c5790be10f1e3178682835716c40d5406d805a011c115806c8763090c6d5439f86960eaa1cdc03902210d260178d5e85f709fc6b142f78b5a5b0217ac4b122a106ae304874f05121932003c41b000e06aa179c4dd18fd0aae90382ab1a890bb61988d5a855f16b41a386c281b3036464b42ad96c22d7c26e8b628557151c2a59572852b077426e86cf12c5097658885171641096e00a807a83e7137c8fc419f8f4e4d22091c911129d041e317863b0b2503a604781432315036622f8461195d035e074849507bd02e64b38123099d007e2d694968033212c42388bd117e1aea008c0110032196c00f80b912ca1a1205cc01f00321cac0ff81fb0ef21ebcb3c80d8803f1cac00f80b914d224a40bb89ed00324adc00f80110cb61cac0cf80d7048e1a043428643020d067e36892b70cb607ec032824d0bb628d43cf876d1076239437886b314da05f63d38cec82ef07fc0fd83372401007e00c81ff03f6) (ReplayFast.packedGroup 6 0x20244388811107a11ac92591611801288e93783e11bad255e43c809506ee49bc04f92a300865484a6c92050b5a0f841b0866b019e1f6c6ef8dd51bd637f42ff89571bce10c46f08441187a2e641988c66812b0d8404a8ee2943f180442949f5acd211a204ac09f06c2341443c837712ca0d1c335967b1d861f2c75985ff012a22b40f6882b0cb623dc2d68ee512ae22d42188ed710a622dca75964a92af168425287232cd9214e03f844110a651e204ac3770f960d8475980cf012a596402387da86c30d841bb926f013e4a8c00b80150016259450f436192ae0d841bb809f019e0d1c3e58f510b52011c1158ba51aee1ad49a5903692af0ddc937895707c259624abc3772cb20d8404a809f12ca0d1c45688f70b5a40dc3d794f5027a10a61748e72812b23741bb809f2c66037406f8347012a10a43e9811d2a2a0c6a214c09f067502561bb809f197602545c086830f0e24121b0c37724de027c4b283612546002c00a8017143d0d86335809f2da225941bb926f10f20d8421480cf04fe3ccc3e580470456571a214c3772cb10d8613f80cf01ba0f841b08f330f9600d48c78845108e1edc4388469087e53ac45b94791f0a0224004842890f306041bbc09f2da209eca4694a7242e02fc043865d0b9a0ddc72d409584f6027c1b0963312ca1e9c04a83ac86ef00dc4ab429d9142009c077814e83c3078414e8b3f06ee2d2a001c44108d221bc43c88510f9a000c0344985971e58745d049619f863b3c1418fd4929b2e3c5d08b9916fe0dec9d64941855625040e7490f97023f3a3e5d6351ff104567688fe71c1a08e408a47c99da23f9c11c8e0c871b375c1b4cdc505a238221b0cd1b1a9e09fc68243518b921b8a0b4c08f04ee09d40b4865d12990a761b48383168507861c0838d06ea30b204fc7c9013e1a0403c824d040a00a41a8932f019e19ac113827b08724d3c3c587cb06c2309414e81e10bae592a3e5d32f12c24eba14ecf8f053a09f47c78dff1f0637ec2ce87ca8f93089c1a88079013e0934340866b019e248c08a45899cc60ba47f5429d9bae3b544c28ed2822b3b447f38e0d1fb6167401687ca813f027c03c8351265e033c335822704f617ac1219217053a10e49d7934f132e243c2c48963184a0784b2584330f923acc6eb8ec31daa3b5c7698047088204523e4c27d1f0a3e0c6fd8dff083516267688f431c1a3f6402387c8853b027c12192170bda01e41a8932f0cd6089c13d96332b06262467886830f4e4a840678fdf1da23d0c7f48e0d1fba011c016841b1fb6473c00595c7220a3f6204fc07906a24cbc0af822704a609242f685eb013e19ec33c8547269e56449d7890f053a16244b7862f13e9162613d8a4318490a7621c8ed11c1a3f642d480cf00dd027e03c825304920d44997822704f658cc043829d0d061e9c5118a45042608342c4809f12852916511827b2c66021c14e86830f4e4cbc4a18a43a69e081401481e129d2283a511c0cf1fbe3b447f48e0d0b4600b4511806f1fb1288e067866b085a33c47ee96d708363f6a493d02905063b7236ac6d5124d283668d827d1a0927c6767827d1ef9258e76c827d1f0d1dc66458c192bf22d521a8c07906a249bc13d8771256e09ec50692b704f653bc2f585ed256e01e41a8827b0f4e4d3c72d86830cae029c05183a32d7a07fc5114771814e27c231cc7a70c721dc21a8c963275e0d446744a058066390a4fac317147a1de43c38bda92c7258c90b89f504861a024fac963242e09ec4628a05229653a44fa4a05848a1a024b1c27b12c6560c456496384f6560c50248d392c6234c16f8ea094831884a484a3f8c0e443a093c127038e443a51ec9b3062d28ee0f494da947326cc9634a378bca4842515c13f145528d60e386270551253e04794fa8d8b0ef4362800d002a0074b63894e94670d2c15d8587294d28c64d9831a945f1eb4af84a2d8c26164a515c141049128a6882843c944f283c1244a25811e09da511c593257a2482510d20527b1287e49789211cb528763cd86f6943716942d496211e6128662d6873b0ca1285e2d68a158c361afa509c9b71d5d2846044845a941f173430b4a0d814e51ea502ca050d05282e2d5864721e61d2439e8650941352340c04a079a42449a388c5cb2da913be1dc84b509de1c42501c61301d926c63c08a0292db22844b6409581ba037c01b892b012a26c2502c7a729dd280e30989b2940300dc044876b112a03e426847178e2e548a38cc6030e3127fe3d3867e93fb191431989b293f7186c9ce458b8b1615f432649f9a24e4d5a4e2cc33138a30624fbc3ab03da555c04c80a3269e1e2c97880e106c656cc05e81ff004d27d63d383ac93e31a044cb934f0c7e1e2c1d689ef049a1ebc0f689e68f171ddc3c549ef8666094a206c2ab081927b600e80cc93d7186c36185750dc527a63c7821c93cf13c430b49e5a8a60af23a5c43123e51076368841c8e7f1cfc3a549e19ace06e44f049e3aa8a11ea4f0d55f0afe185a4efc9b3096927763c0834f062d0d761d282b306b9276e02c822292d700544b549d9806e18124ebd641171e2e9c6bf8ba086a3079c05f80a306a1274e13d83ac93a313c411149cf861a12d205cd15501711c46388859292d7002c4b549cd99421b742c94833864620ca4e5c50d1a21209e69f88272ada3caa4e3c58704ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa524b3c32f06562f724a6c93f023a24a41138067281a07ec03a807103ce253493780bf0fa2023c14e494d844e019c0f3807100ea503449f811d1252053c0fd92ab0aea15fc51c80f3116124fe11380670f8e5ac403887df125223140018223064a24fc2ea813310123f3a494c131044e019ca068075129a0f84b688928929b000c0338131127e05249f88d9d00e2089c4b987df27120a523efc7df2dad24fe113940d00ea01c4111821d0afe24a693781690fa1019e1138003242e24cc1a3896500ce1e1c32c865b11ee16b441588c510db2414180482b8006052409e94e527e2203c1bbcedd1cda0ba48154067993a019c1bb88c5242e000c1808133044e24cc43283190b5623721bbc06710da24cc038806706ee473c11396d112ca000c40788090ef22f6c0764377918a089c4b29411242e01d403881e70006536449b825f0986172c09f84bd06ee498c7b3892880cf089c49996d1068e485c03881e70006052409e8937239e019c49f87af265e0cd450b894d104e455415d81a32ab6255c356882b134d255e1a782ba929b000c38c493f800624cc14a8149044e079c038893702621c44a72921111b924de4b280c119e2536412f92470ef21dfc5004933800624cc3c386590cb659bc0a494e51aea4fc44074933acde0524b5880030e3245ba3efc7df0d010c065e18bbd06022f52494cbc517ae0c045df49238f1e088248fc6b52159240e721822d1ca9070e0b381c292030df459a48798f3a1ad4ac081f2905b186c9a5471997c62fa426f8bec8def2fa45de8bc317c24584103882c838b1e0c3ad41c3838607140b2871884772fbc1c28b34846b1bdc11d8f0b046a38b211dc2370476376a37bd0631dea08e471346f58dee1bd436786b317f121c6255849721150f0e3cf83c290df1e04501485381f21202416d1852495202626b8902900720b41d640918fa60244497432597822f741928bc68ee70ee440446d58dc213a20fac94b03e9151e5ea961d17d10dd65ea8be917ca200c5f1436397aa2fb4af78b3484674f9423f871681bf081410f809f805213c2033c78928563504a75890280c70c146c883628013309c1ba8b468007000c31f8063265e000c004809f01be4ebc950806681bf19ec2d592170b9a151a033c063013e000c0048fdf0cd6033c7bf8067132e172c3b9409f8012018c997815f01be037436a809f141a029c04c81e100e2045601b896d004d027e36a926f07c2000c03181150866027a08ac91f0005027e7bf8fdf1e863f6c50f8fdc8013000c004809f275e21bc90b8063000619ac06789230229027e0048063013e19ac067926f1f1e21bc7688e0d022a1674016952104663d0a004c063265e002405389428013000c36a843900c649bc06e815f013e19ac6978fd910a601546f796b1014e026421d80090af63f92429ced110a63e3a36ac0df00c6000c13d93af0daa485a033c4331fb6019c7ee486f80c64cbc950485384ae3d0a403c21d0562009a2bdc57b100e2d6c2878c8690432e9c5d0851b165920260b68918900b2e9c1c18b8e8d3311fc92244698a362d3a1c6c4a91369018e1c6800304f6018c31f846925e245d4ac18698896712cc99247ef89ae45e4b204699814e27da343c6872daa164a11ec6dd0bb1018e1c68003013e09ec31f803701be037404c807100c607eca0688a1047a073c4d282a680c701c4001843b27e610cc678809901ba037c01b8cf70c7e555c13d866b019e53bc1db92f10f5e53d443e86591a92539403186c10fde1a623e3c65d1e4d03ae7e28fc91fa23ec47e680eb1d9d1a6649b802701f224ca2fed4e52ae508f603a8d9d047a1f4a2b8ced91e9208a47e5438d814e0e32220ced31ff60b4c7da438d800609ec2208469075619eca7a8571269e45d421d93f30cf20edc50b84390b4e028c72d80bd013e4a8cac8843303da19ac06789652422360c2e4882b069e17f41c68f47120220822fec0cf02821a64ab980628ae3000c0f6867b29ea0edc04f827b01ba48444988355105511a6053846888d70ee40e7415582aa383a031c063202111a64e984418c7e000e0018680883700f42f8440f96622ca41938b2a87bb017c08f840e86ef54f418c894500be0224678840e86c34a9c7594281886e4fca12bc0350b7e08b449f4233846624a211ec071125607d60b683a8812b3ea413e909680cf110423480670f8101fe76482811e0901ae3e8923280c73d2c7ff900928f211042b84003813e19ac1a3896506ee49bc04a803f249210dc2d79411014e10b49f985f5240a23dc2e4800304ae018c7658ebf1e32287c78d406386c20264067841b047a018c01380e3201600b40fa963d07ba01fc3da87c710de01ac234822b08823dba20dc02d1e7a3e947d3822b08350d867c88df71c6a287c71b4257a1aa38947d48b7f165a2e8412b851b171617045d34003813e25941a380950b5e23dc4569205086e4fcc92494d9085a029ca08837724de19ac06780031d8e21e47618eb3116e214c76b423d81322282001c27f0b4608f41b08f3b1e6e3ce4024800286c309fc115894c847b38147008e071c0617f42208b4d13ea146c631409586c23b8c04f837724de02542e6846b047a1f2a235c1ed246508f643c837724de027c04a92a3008648142ca820506c2176c33580cf12ae0c7451189672b8e236411e8847100a) (ReplayFast.packedGroup 6 0x149c23e4a4da15e57dc790490b9216390c16f8e7494930b447dc4a4785d23b52522c2e71dc9154e2a9859d1b1923b64768e6888ff3d9c23f82609487290c77045898b123b42463ce6905d240621fcc3f9118d285e50b8ae8948739c4174903485d71d34b4a426185d60982343d2830d0d08ee11d8bd493bf0eec4ef4a3d9b464ee2519d1d5248928b692691c70ebd288e36f92aa89f3449c27c8d329443146428b8b5a86e705941b94a1fac9a3b8a50bcbf308c62fd2509d14107f9280e24690d8940316cc1fa49f7a4e62d524facfc51cc212547e649f3ace227cc7f984a5204927ce24f849b1fe9128e63c84f3094640c24f7cf4d205a08b476f49e18af219324e4c9c91fed0db61b6961f1fa61b9c7eb49d3926a116210bc217124927362f08fd293933d141168ed2938b3f2c7a08fc71efa287c7e449bda81a0154a0580bf054d26ee7388ee105a23ef202ecd6700b90f8e32283e2936f0e0496049b58a3a55924d3c11d2b69008626d802087af06e41eb49558ec625520b1c1df02c5269625189ba933f0a1c4de496d850e28ca4abc29b13c123d64b688f485f7168c17d48e18ec62382352c6a512ad07ce3ce81f2820f041c4b6c00300211d8e3b18010813f081404f45438a864dca0bdc38b02f525961c08cea929b144c6d249458dc254a2134c1ff04d124fe7308ecf05d23f5a49bd127043255d2493c9271fc524a624c8928926724cc4db8d00926742dc85c84a91d2d24ae76a8ed71d663b6450f8ec28b53399476982d11f690ca600180110b510bb61768c0f0652314a494c49f1425247e7fd8ed305d23992180cb8119760c045b648d391a641c212dc00d04b505f634e817c920357444804121862e5614090491d8e2e0e9a480d403189523fe51e81fb0625231651085f4916323bc72d488fa3b6141a436d585128920ae4cf831f2b9d202630e84d0900f2ec45c28b908fcf03ec0e747db90422e849358b8e8ee32cb45d38385171d1d6e08f93890f121a1a387c7711889160e2c18b588def0ae49fc82ba8deb4d040bf46e5a0a63a4478382d120911b164e28c8c87bf0f7c5d045d1912a134214ac295237116a647b8a2c840f2e3c60082071819160e5a08b5b11822cf2278cc9316b21f9c61b44159812081c60e4373811e09e2140ce151e9a08ac76f40038152000c1b980792b3e0a042f685eb03ce396c9a78997017602f405f87d90dca00f4876824911fe03cc30b862f11ba4b1a140c00306e601e4129416986fe2df2033c9cd0969000e033820500520c74001828103ce0d8c1b9824104860cdc72d878b19ee02fc48e94450f4e1eb4053880902d10a0603387af03da0d8c1408241048627bc974934f05164bc21b1c205005201549a7878e850307b499787af00ce07ec140897324de197405f92350e1e1b12140c205005248cc951878b09e1019e140836300064adc033919b164e4cbc1c98b6902b20d945bd85832a662dc21b1c28125c2000c5ea837300f209342ed8281082a396c05e91cf066e0c740018bed17861b44001863f014e237440483628b074b845bb44158f4e4aa2140c28100064adc0338b6c85030c7400180cf0b06176c1b98247066e10549f993f109ce0a04a9784d70d822fb45e18bd52d122bf43cf86f50da253fc8478e2f1e1a16a48a744158bb62fa45f68bc317de2f5462c86d10d6610545c9458386e601e4126437380ce000c5b6436392020d8a175c103111d0a161bf82ea837b550415c4169966a2fbc5f4954917a9019e1138067050a05a42e6806b99c601aa0b4c06702d2089c14288c5000606f4192811d06322194a9e91d30f0e16ac4f984e8837b06f47674169850a019c11381690b9a189c035c2050052079c9a7806a82d3089c1428965068e05a408e83bb242e079c03385830006396c31080bd239e028c053802706e64fcc218934b08e10dce8e7811d044e5b44a46831d06e6135c2e8967b11ba177418d91652c8d19563d3875a8ba318fc5f78bed17d2558459a447197da2f8448f8be287c33b442388f4286e71c64b2a4169850a089c4b2834702d2019c90b81e70b06000c0678e5b017a473c1b988ad11ee16bc5de8bc3040e37b47a88f451e8e1f6a1b9c227067505f634d810082d3019c2e89217050a089c00185ab0cf219ec21989652da2360c0b4932f06ca05f464e843b014e0f841d5928517da2fa45f390e7166905a603382850cf2079c18e8583000632740b4428580ce12cc03389c9100e047437b82271b3a081401481e700ce160c001934f1cb61e2c91986210f1e02cc27880630f4e1eb45e58be917c22ef45ea8bef06e61954142480780ce272437b8227040a00a40f38067269e27a23efcbe906f22f523e8c65d0fe11bde0338eb882d31bdc5ea406783ce089c03880750fa205a490b80030fbe2314033878710d91f7e11387d112ca0d1c03881e7029224dc03387870cb223dc2d6882a80cf05f403347d180ce1e9c11389330f8e1a121f0c80f10120a563c089cc80cf01d403881e7044e019c14a816987c25b44b63926f017e05a43e942959252089c033940d03f601d4038893f023a253414a926f017e1f4404788ef0ee624ac0b9947501f64fa418b4295927e019c0fd8929044e4aac2bf8575147204743e396b103ce01c403a940d0fbe231400182950fa603ec4584295844e07ec05d88071956)) (q (ReplayFast.packedGroup 6 0x136c59145df8cba085a2abceeb05923c5a29fd03b1dee0b4c835451baa762e3c1968ba486f32bfc637845f18b905be2d1889d0405016e02d816e864b137c26c8b1c8237417cafb8ef48013046c00484b316d9072600b8a9c835f0c9475b40098bee28bc004411b86f2046c00483d5035e12cc5d2836d12ea054208dc00903d6054c08d8aa923661f4c0a881c907aa155c55c44cb9746187c5d3440f813e248a1fcc4cb137d0de655491b3001207ac3e991a502be21945c089f11f8506be51783f883535b5c5514009835e2a3c0048b7716d62dec0d491d3023a047c55d41a9951e00245bd81af16d62ddc56e837903522c9a1bcca8f00122dec0d78b6b03922aa48d9895b16e600845b841a996e2017626f85192a7d002600483790352017454787530e9e10e428d4009951e00248e9811f2c822adc7f18f8b04fa3b72004c1af03922aa454791b30a7e06a41bc80090e9e0d940d7805d151e103c1b68bb716622e545d88ae3155e2ee228dc36d13e62ec2004c1af03922aa454791b30a7e0de40d781a900ba2a3c004811d081e243c2d893a30c6623fa004c1af00ba2a3c004890f081f0de431f81a8801300441bc81af03520724547815123661d0439b85b10e9a43e41af8633010259047e790251fc62e1c207851907020022040c11f00ce1a1c3c3808120dd0de60d781c915522a3c8d9853f0a3606bc0d4805d151e05440818379293a0db228dc1af035201740e48aa9151e054408191b30a36410c4ad8b812c821b04546451b92be0de44bf85b128761af434b91b92c823f8a1bcc95f176e2cc45ca8bbb0a361bd49d541af947605440d78de90d822a3c8bd9641021e07a40a9811b22ba06a402e90f3044651acb4890e31c7e42e483f8f77174a2e8c2ef88d8835f06bc0d493e70e9e07a48ae8a8f0fde2e945c18323133506be9f3836503d206a430a8a8f0fde2e945d08821165a2e9c5cd81d7035d0a5602085f0835305440d4819702be26140d48aa9039246cc4ad90430bc60174547964117020a5483d907d16ee2de45b5867106f126160d48151032e06a46f48aa9039246cc4ad8a8f0d82590426eca9115190a564329632835313740d48ab7136106a626e829506ca178c54781a916ee2de45938b6b15ba4b2428c8b70835313742f1801102a20a541b2805d15522a3c08191b3130a2e043e981d115622edc5ca8b3117722b8c54187a5275626dc41f81a92c352ac643289870dda58da557c519259126165588cba89bb0a542f1805d15522a3c8ae917b1cb61372419d17f16f913760f4916d0f5620cc5bb8b7b16f22c9c5b38b7309ba2b72419c9850d820db226ec4dd2d5e118c453882310662df41c98b6906464dea419c6d103ae20ca4c2cbb716622ee457192cf17750a562f18a8f23664f9c4c2963316ee2dec5938b6b13620a548e48b6916e2137c7b549b1951e474c08e811f157926160af8864921f0db45db8ae317622e545988bb90a320e0496448659552054455a8ab090c321845d045e380ba1a0229fd04312b614fa180ce8313090bfe08f938b2daa088a14acb7716d62de456e8b27259a2df202ec5f706020a5482185ab1552054402e8864852b0bfc54782950a7f59044874295860219e433d85ab023e45e438881bb00060044083862f05290c062fb8ab31552493c18085e3208604741dd800300220544547853f00ba02244828787136216b4b208aae957b2ae45bb8b7b16d62aee5b38b73064e13747e74ab9970232ea180cab31552493c8e682ff06012ace55985f6956f07f455ac15123a600f404388a0956705445548003156307f401e8087286e228429f42958c3a0a5217fc1e905fd2abe76e902b05be3f3a556cb6d15be2e645d08b2d171e117c1c0898495572e941918b82955306e491047158e2a184a547c4b302a217dc0d985cd19c6054c0dc81df00bb000ca23805d249e4a8a543d0f7150e2a3c7f54aa788b203249514aa58bca164a18cc9b306312a8ea9e84072976174c18c48d99ad22362550c4ab07d92a7e2e68cc4953b00540b9878e953716bc8fb4125824a4732034c02f00d12a66210843c952b0b7c76e499b9df641fc546899b05d20e4c9c68e8895270b247664a919a723c1c16d8f2a951f0b7c7684a8d9df64184172907e95131f9c15f4a87a1ee3f0a542c93508a52a0e5db846315c529f6b1283c918ae33021bfc37f18960e2c5a24a5f94fa31ba026cea5009a127452f404d9d4a2a140264a819d2e3a8c2468ea8925324a449949e18b0e27821bfc37f06fa2d6a53fcc4b188a14346214a7da8e630fa3e7ce4d1e1d117622e8e52860f0c1c1a681ce8e631cc43e741958f421e54658418b832a062c0e74a7394e63f4a1b0c3611ea129ee39d85e494f319c473941918322061c0e74a778f0e26c2522ca451c8529d69fe8ece8fcf03dc3f34a738ce23f522ecccf7020e19642ec4a71970635745d24a6f8e1a1792536cb6d17da17845f54a6b9d1a3bfc168904094d316c430187370c99291e732848d1cd526f64de8bd288d7399c523900481f7579c34e80fb01ee11ac15d493f921624fa533ce611fae0b547d84a6385c6298a532ced51db6506c7664a6385a23eca530ced114bb4ff47ec4a5babee16a252ccecf1cc20b447d84a57ab2e186a34cc699104d29562ff8ec294a72eb45d7846315c10ad615a831a949f) (q (ReplayFast.packedGroup 6 0x2d745b2845f15b52f1e04180cc978b0b147da4bc1894239a25dfd06b05a640ea5ded0151db208dc7e54b958c861c024c7ced91fbe0b8c7344251918650ec12840d183b24f7406842358536263a118c2311e39046e11a811a962b326c58b8461196528664a581008a870b1482f450d8a1a150a494c4d71251255e5ca8bc88c1b07044ab429f8c1a0a7a48ac1ff122926a60fe89a880c7018c10e411587720452447c46f111d27ae3bc89ea90df1e1c437409183ce02424b7c7451431069628a81a4901b07fc4b7476d807a1db22a1c38323dd0ece1d9854287b70f6c4064937926e54f243cc4df10f118e631c868093830c744e049c3868608544a840d9962a03644e14bbb85b61b1c1614bb98ef64fba5cbc0a12b0d036623180d8972b0dec1b7838918592e4e304959325ed258e4b18fde96bf2d7c7a9429f853e557a5c3c33711a90b3e1678ecc970b0dc4488c91122111fd63bc87f495ab12cc8fb81b285cf076c56a42db85ce0b6c73a82d91fd50b6e16d82e11cc50b9e7e18fd705ce3982435c7e705711a8e43586a32ade393a2b2c45308aa1dec2b24b8383961e34887486b9d2221ac7834b7f85d2375a551c6a701fe2d8a279d3ff15863ae454e44a3894613cc81584a920491d7e5ec875f15452de621c870096c3090c120833708ae2b1c5b04ac388ae54845614b6392fa24d48874b6188a6115402c95b696bf39541748eb2892f4074737849720612d4ea36870095f75b5c22b8ac884bb097457d4b3385a63ef2445c0f511151c06380950b16652b16562833a969b063c0c28052869f0c241a784b496973fdc9fe8ee096671c040a48b32968f2d0c734900f092a3fba5a1cfef27fa3b625a0c3b90571099e1338b0c966331c45988b9a967f009c4be96e696671c04325827b027a1b0457e94b9158240d46388b318bc231ca1e5c3cb0f652cae47094449653172c32341c983920882470d24d11c11026b4f80c701961022592c20f02c5238647096d70aea54c2380c64b0e0209ec2d585ef0b024e742fb8aed844e2bb2591ce3305a63872590cee51ea608ac70d45658372159258fc0ed27112c76afb8dd68df716ac37d4b1b8e6e1d043284b139fbe40641728ed8837b515436b82a103792c4630b824c961f137c63a4b0d86e20a8a57dcb13164a144458f4af591c25482380c64b0d82192c13d8afd1ff63b9438095f693db455c2f889ed02212bce7b3915504c12bb657e8ac095c759fc248951a809b0134b3f901b091a3fca569c02f0066370a1ffc0490b7a12bc1ff4a8f951e31d2568cff327fa3b72567c30528a90b361668a631d992b3652b86c295970b949fe8ffa95934d5c88f9444958f093419b9444958b26cc5014ac388aa114c0648dee95833b94afb8ffa957f12f48f648e1a49a5b5c470968705452af676c95f71fdd2aee106824c856b3bcc15a4ab9890a3fc255bcafd1fd52ad676c901504723842559c37122112ac676f95f71fe929ee8dc878914f50ad647082a3038e0ad41b84aaf955e0b94720822b1ef12abe1728239045a37e2551d521043a1fc402c845a953b2b7c5d18463174119a633484b492fb03144be4a9186ce2d0211ec935047902863bd80a0940759e419d423d880208f226dcb5909b62d42334c09f0cd11f6e5858c9108c231a2222cc75169e145463643e7888a0f9c50184a50fb5280e1f38a0321712a3e2868c6c9507447c19d4a7b823e134427ec77909f911166df84452176121c86d44fd8f021e1c03340fd81fa13f24b3c64b0d811fd63c087870f12019a3f7cc7115fe118c63747db891e42c2312c9671b41064e1028029032606243c786248d43246c8ee462583260624369452b8fde1892283c21f013e1c341028029043e08744f4809f002a005c3fa425188de141a012c0250c7e29ea127c7db065a0c7c610402584a214ac3358a83021a1b046e8824f15fa2a3c555851b240224143d780250d412a3e83590871ebe095c7804a8d805e011c6ac4a83800600441288a7593324772403cc1318b51f6e607832318a50bb617688068ee32d5422f8b4c8deb1dc43ed425194f618fc53d864314f614ac1288a3b1ba229d4004878b08662a0c8f585050de92a0e0019361027604bcae1897f0efe1a1253dc52b0d0127565c78ba717422b7c5b689d5173129d6295959894a313a47e74a4b94f6498a520c8df0ead284615581cf0826031401349f58556073c045802692bf1e9c4af49b193662412295c1b3049228ec5088b810a5609ec528452b93ea092451d8a11170206cc0018009027604bc295863f02d234b45208fc28a5727d4124800909ae28ec5088b810366176c00189b1032e25845b58b7116f614ac56e49f5947627d4508c9050db6172408388dc93eb09245c08ecf14b23f147058f4122aa27d4a1949f1971e2e945c18ba7165a10745cd49b791424772384c08b0e1126c6876899b801e53c2190c32f064230824ccc0ab013622824c2c12f12ff18849b0497581e619d229ec717131214f24a1d3f90826102c00a81728477250c11d452b8d6a14aa4afc0030022266242ec85d0d05243e4a4914491b323dc3414169900a05a45b5489d9fd63fa43918fe490cb020c508485da236182a404c85d18891fbe89683ee8e2329d47e246f5973e2cb45c7872f174d1a1e52596b28bc71c442c980ed10110c9658783251636) (ReplayFast.packedGroup 6 0x1d744ca829521da070405f80c12b7a03d42808923082e1ab475c80a480df018c3b980a900d6079c001806f066a159c8ba865f22ae106c10e80c11d72163cb218fe280df018c0678735007a43b4a4980f108fe3f647f38ed11c1a14dc11c806e80c702a43b981e7063a01ac0018063066a159c8ba857d01c24d3c06089e91d720d8a031c0a90ee6079c18e83a3075a1c3439a812d22ae00f4876841b2926188407a80f1017e018c29e8eb916e91dce39a806b0ee6057cad081e7025a43b401e862101e226743d48a5f16211ea619c90ed01e200f4a49847f09251dce03595a10152079c3b987351676106a3b9c3390e6a43b407980f110051cd603581e72b2205320a9d59102a51b96014820504991b7603c85f68d471c343d487568d2701ac054800903ce054cacf8bd288ff0dfc8ec847e8cbf4fac0a6957302321a8caf386e48be730fc4798c6e88e32f8c2388b9a8b1704240f0457d8e3229b4b2486dc86c7590c1b1450f89f614ea23fc93106fa2a42034c04700d111768fd8a1c868717dc59882ed1fa507d657e903483c32cb45ac85e116ad075e1828d091a8d024607990ec80d702a4035814900f2000c2fb809107aa075c53686251fa5075e03580dd012201ac0a483d5000601e42fb807500e2079c0eb8d4b12324a640f081fd0b1658da0f0c77303ea07847f341d7812201ac0a483d5027e01e40f380031662075c34a929906860eb40af434383ce0244035807502664a6448c814907aa139c09f80710ee622c40fa81e10d260c067318fe1092a3f620ebc06b029204fc05ed415127d0246001806b00f217dc099814909d202445ee830114da02f465e8be32cde2ce45bd8b2716ee2d9c5be81d70da2241a048c07900ea079c0fd8091017e248442d940b2bda2092048c079281a07ec03888ef0122088c5ec85810baa0d0c26a409180f250340fd81e7224e02ec3f3809112e10c06035800300f217dc0a484d72cde0c0465e847f0182117223fc06b02920c0432f8cbd027e01d4038857c860301ac03c814917ba0c045c08d2c8603000c03580790bee0524b3784d708fe0304180447f800601ac03c85f7029259bc099891902ae143a1a1c1e711de214a0d7cbad17221f745c640bd800629b45ee81af1fa502ee43991268147289c129406b80d60d0c26b81e70006028c1db83d5197a53d432f87790eee0d940709173269e02f406087d9020600f42f989e9036611745938b7716de20ca051c06b269e079c8b98343132e564407087d9007a02ec05e8915104a27a40d980c109ae000c4f893df060101ae1a180030bee4d3c0f391730686265c035833513d211fc75c8b6c80d70d0c00185f703ce0d0c23f80e1017a02ec9a79173132e0504067806b0a6e028c5eb8eb900de2c72051c9e9124636441828a5f17cd01ae051834308fe000c8828a6d0aea385c035920b16d911fe1a180030bee4d3c0f391730686265c39a833513d20384060814100063ae4475890909ce4a645cd86c108fd242626b836386c61174596815926060e4c5c548eb86861cd421b936f082d1cd61a180030bee079c39a92990d82107239ac3430676135c0f380e1018202f405d934f22e6000c1bd83011d7208046c8830510063b42180ce870601105e0f380e1018245cc00180cf08721d942ba85772b9201ac4c8955f1d72105c0c046dd96f62dc4593887916ed11c66398c710bc21cd21b1cb9b165a0424484434383ce000c1b1847101c2265c8b9934f01761f6401e94930492283c1a188eb26961b723dec5a7088201bc01146dd8f7a557c40182c288e3135c19c81e701c203041b196ad02820cdc05e917317c2000c66a934b0bb61b745f281e701c20304218847097cb42f45f146dd86f62bcc5e1436386c6094a20ec23b075a2ada1b1c339066e135c0f38003049a1b74070917306c6183411293df21e60eb4b19841c8dbb079c8b98337049a13a419c813502822b1c5f282250afe1b7452f948d09aa1dd49a78be790061cc25f2c1e706c52cee306824c96732ce428c851716752f868e78ac692132e945968b9b12122e825e1cc3f182e2d3cafc8c72883b2f8c5e18bd517da2cd420e8bee96eb2e3c5968b9b09062e7a50dca1b217d2ce65ff851d167127ae7cd8efd04fe4202265c9eb096911762658b2d17462e645d081d708b92dce623961d191102965be8b7116ee2c9c5b980a516e92f76a9e84e894bf15d4b4c49c79306297a047c08f06ae271c5444bdb8fea13524c5c3a3184a298a287c07916da262c5968ba1171e23bc287934c81f304c406e807103ce23bc07c4bd79da6383c8a78f44926357ac5a2458f8b1e24c46f14bd38132028c450458f96da0e1c596437b86f60e1c5a2457d87561dcc2be858f0d7e24fa5e5c11f029d01a6034802f1af12e4e5c99468904b0c4c18b85d52465205641288148be702ec2f98905124236442ee83aa97934f247ea4a69991e2d5caf98c8893ef1e043bb8a68926327dc1c38ebc8e270c148e644ffa7ca471c13b871309fd03e606e80991262045407c8172822b037431081148a1f2e7c2878b2c9783071c080897c93eb0ee40b889f50e2d2dfe7f78bc1202114de29b8ed30b3a3fda05cd38b01712d961658e5e96bb08349be4b419b8a2dfc70d4a639cc6298c7684a198022009c50c80b090d32d044344adba0563eec1698edc88bf)))) (q (q (ReplayFast.packedGroup 6 0x23d67b98abc91d725ac03d44b1896231aa44ec59d0d2520361628fc089df0cdc15d40ed8496027caf040678876016c07680150006004400e800d0cf22cfc8e788f5101a19ec277861d1b6a2034277862f0b5619e433d805b0006004403384e889df18fc32183b9076e255c1d28d2e81db03b4321880d00b6000c31784e9023e511c47540ed91ea18fc3178643101a17ac2d586790cf6016c001801109d2077c08f80ed113a13bc005801700e609dc8828ab3126205040c181bb0a0a028a498c7d50d2a27ec2ad83a50e6123ae321889d800600442f585ab0b2619e433d8439113a4d8431f86950c36156c3ea83ad0e61227621c80030022164c48d86950c3a156c0e1480d8cf64a72282d127101a54f203cc69b00f10aae0e3831713b50a9e0388b7c844b493c15388eb044901d601382ab112a52dc2824071913a01d403848cd919a2ae47f9478d9e863834023878c919b123424c901a8f1b38347f48fd90b42004a3bfc1990eb91b962688a830ef2488a2b1ca9f0cba473212fc19919bd06ee0dd8d5303973414668945a837706ec12f81cb1a59097e0dd83bb076e2e020e5c3bb21f200a41028789076e280a0ddc789037605046a081cb28525a5c8dc83bc839706ec09e86e4837700a4102824b119a04fc039804d00221e340e5877f03761e2449d856312625ba422c80db04bd24c66a087891261097e8dc825e9277233409f84311a821e340e5877f0f1257c48878931a9d64e24ab9492f8b26248610a89b0921316c42be8b1a920f16ac87985ee91e757642d6869b11ed23be47784a709424092477ce6d093239ba315c1650732517a27ec04d00222662266c04d0022152c49d439f88124ee214fc453053e11520e1c0ab1431049e1cf82da80b710cc0e181270cf619e42d58003002223d4317861d0c5613f402d84cc8c57070c33c867b024e23d430d855b0c562b6a0e1c64303851e060dc81c7029d070e00188ef024e178c31f867b0cf20d1c3c0825b006e4e7c03d81c303be014a477c62f0cf619e42d58003002236041a381070b9a10cc21d8dbb2dbe23bc3ad862a91df595443090108c5728bcab945e38cf628da093c67b037618ac6a083b70c8650d438c8439141a34bc34a863f2909016e2e5805b024e178a475c5eb04a522e62da87649163090c54d487f8bee481401248738e9e5a52434c04d2d01214e122883380aa209601b807a8f7b04ec3de4813847201241b147dd809a04344cd47bd809a26123d4c0372a1a096c42186048ee7065c09c812d12fd1d5e19d8d3322ca33823a1c7790f5e280a2c4c5891052291239ac1ef10d11cae3c796c68e4f16843388cfe8e4b01ac4ff46f1821a478236ec77912d11b2e3a187390c362a92356c79f0de11a666e487cf0456395a349c04704560d8a32fc20500521cec99886688c5b01e40e74629835234ca282c4d3099e1de43c085050d95183e01c814e8be717cc5478c6e8b1f15e42ba948e8b17094c004457d8f4e16b439b862d0cf2251c552456d8b5a12d44a48a148a5719c4295453d95120afc00e81528a0321fc57b44ed840a4df2265c6c10e76132a260cc8928e6311a242c4850f4239fa242cbb50f362eda23fcfc51d9e3f447eb84a527f911c67fd93fd1dc907163bd81c488c31e9cb3d875688370054006807b809a01ea17bc2f7027a106a17bc13d2c46595417b902b1dba35041728adb1fc60ec418280f32b7e002c3c7818f0221106eb249622882f065c01e8087050e105602680b087bf12d418486d6877b55cc26b8a2e86c700b48a6434383fa228418943218e5218a2189c27704ea0dc43644295832e3faa138c59314de529a11fcbeb15ce118c5f4420798ba118457f41ef801e005c03d41e78c821c020a9c0510199045e7de8e0904723b3208ace431ce208e46e241058f1e25ca07dd37d0cce273a07cc5390eb903863bc8bf081bb09d4138860f17bd033e3078274818329dc18d40bf887210dc3ae40bd8aea15e44f240a58b661c0204ccbe929ee2f5204bc96d165501e626089be80eb1c9c45c903680e340bc392903080df13b4082404d814e0132035c77b0f061d5a026c07100f201940f3806b009a1dfc3158d410006590c01483bb077a0edc1ef841509be01ba038c997009b013400186dd009a1cd4a1c806b03ce054c02680030bee013439a800303ce455c01e812d0c422454067822719aa4d2c3de4063abee2c8a026c1e700c601c404c80bf00ea01ac0268291022e0a7400e809700f217c40a7811d137a349413594a6812f0a4408b80968133018c0268099017a029204cc06300f2000c026807500d604aca498111018203d4a05966f01322aac1ea96431f9d0296031804d00f201ac0f3814f023a502c08f8119038e000c05285672ae6037434c86c11b3203ec8eb87511a2e204c54040dd97360c845cd8c05166235f460b40c18626288c96340a5927e01ac0f3814f023a20ac08f807900ca000c36080fb0ada01bcab98a6b0b163a2204cc82b06863f3c7a08fd31f9a081c0f0848509120df47e88fd7235a3f0a026c06301ba079c03c81310c42000c054813d00e201ac23880990e561b0407c8115125e1f9c4c59303235a50540264099a97210dc251406f973630fc6028b3118de08fc60b40638d261dcc054806b03ce018c0af806f007e10e43b2842d086e02642ba85b503de) (ReplayFast.packedGroup 6 0x3b541fe843f08663b5c300826307b60cf419f86890a7a3b320c4c029044e3ae4b378143006e0134302848b084e14dc4e486cd00660fc4424912b1e5a24f4074822d143e43ac14785ff273e0c840c489ee884f10e40148eb9006e089c434804d2cde24f4074813d051e4e7c21b842d03ca25747b98455084d122e75c966f029245bc0a1852b0872287c21b8f730ac2122a295c0291d720134b37893d006e1b340988011139214dc2958175032213ac02889948a5700a475c966f009a24f4074822d273e0a3450f85ff0a5508b6799822d1d8514ae0148eb9009a59bc49e939f051a287c13d853713921b34019852b1ee5122e340948313dd0d1621b89ee81d303a475c804d2cde1b340a4813d148616245af8261045a16fc3e1834b091600dc1438ce9133e471c00340e9844e3ae4026966f0d9a050c0748f2d059a1a7401b802903de0d143024277807621a2074c28726621b040148eb9009a59bc074827707324e7a366ceb92cde04f44818e708c9f00a402681450c0914562ac95a689eb004c19d4443a88a447c8f6429fa772262414f4427851e58cc28143b38cb64ee455343af894a39d2103c073029500069ef8c7507660ebc0f5820725f2149c2848001230e30fc2138c6c800307ac10392f90a4e31b41d981eb040e4be428480010886109e3cc842688870ebc61f442782b625945f14001875e0ed41d981eb040e4be42848a2f09ce19ac026800104f6327c3278443162e2be40ea8426888700040e98c3f18e6109e3c986fd070a4c24979883f106e20e441a88b3119e4a4427a86cf0d9a1ccc545882e876707945a743af8026081e02683af1aaa0ecc638839f040d0ebe0f28b4f27be31d41d79309187d0ebe3c483b3075e31c42138444875f20e4467883f106a1fac41b804d0002056c37e8515251e13d4b5f841108ae2c543c98445152e314464c83af070a1ccc221939511661b344174445809a081a1d9c3b30f110ed61d783b518050ece9ef81e5009a31d46028b4f18e20ed405a865303a6081ca57844518da056c37e83b30e5e30fa1d9cc730f2600046aa8c6b0d9e0ecc4598c1711e24d141b291c48f13013457f46a38e025a522dec04d27fd154e1cb86a287771fb444143b9a02a16f47fe43b78b46167481941cb844e1f1cb3741bb805a08ac2a940298396354c0dd941507760ee469681cb1aa6333c01482050f120edc1268a0287775ab40dd43b987720eec4ed8d2b2862276c6958cc7139e339a4edc1bb13b650bc1648d5293b7339c96989cf282a06ea4e7c2e11aa51a560398077004d06ee0dd8694937f1a6ca0f44498382059c22441258b9a04924dec97d08a926b634e8cbe934b013456f45258aa21492438c8712135267649989a51252129c86f499787e6448c81b499581c6009a365c30b13d1025604a8f1e8533194c14c45e3928617b436585e28093382c7e28fc71fa6533c02485bd2a0126167218e7304f60a0c13f89851cc5264634e81ff0b5a1bbc35f498b95864ffa4c2d50f1cb925fe1fa8575288125ce00b800f00f5257e34e89ac8edb06ec3b647bd83761ef23b9c1bb0ee504163c481049287019c4af43f9836e0fe2067c0cf257124463d6911a8de30464378423580b208d2052c63d014921f6111858103f615d4488821c8fa300f4058818d0eab06ec3aa42e783ba013417347638b02250a37bd16114f91b161138ad48d4b1d1452546858ec62e120ded457037919e60ff8aa2859b0d941664659837625fa2f1c15f14810fe60e383f8884b013456e43298b26109419442578d0a019c341401384ae004c34045958dee09822c1c347246d004e99b80130b06000c51d83b72cfa1dca2c1d33700264adc3d783b71496004c99b87af072636740f4825700061a0c8a5911b252a09821eed11b0199004e12b92b70f5e367451d800311ba446c009887d027a5044a758a2f27120d1c0f79237057a28cc0d1c3791d61055e020910280274adc12b87af0d0619642fa85af068e48dc6ce87d10cae193c88d914b266e0d940f483b70006004caea91cf07ba104cb0a800b002e055c0d1859522e2061ca23838f0d8a160c9d3953306f116561fb801117322b7c5d28ba714e221845d080b70f262e241c789f514122cdcab540138b2a367495b82570f5e1a0c3e885e3174a2e9c3598e1b1ff63d1c00945e39b3a4adc12b87af0d061f4457e8b2084af095c51d9337256e1ebc6ce83b70d0a0d1c02d85e323620504352826084af19e412b85fd88764dba12bc5fd1b3a4adc3e8865b0cd625cc7a490151db210e412b8fee92e7000c43045fd9b3a4adc3e8865b0cb21e1c51d897310fa45bc51785fc92e7367495b8eb90f5e1f44342475b8eb655ca3cac79b0f2a324a4b4c4c30811251e80c8ed912770b7c7e54877abea094a3cfc5cb00ce48422e9c4d1099e174c205479d86d6198c956910e8d7b19c43dc447b88f61e743cf8c4488f7322c3d28c48880b31142318c4686ef00dc43b807a86d71014331910f038e06e40e0845308020dac5c183771276181401c84e9029d0dde52f866308a610042028149027a55cc1bb44058cc6443c0dc8453080210142e585d70b0215d41fa894704f652bc94c80370d7a11ec03d822712d204f40a4924508e32bf42384969806e092c03d49478cc60dac88780c503ca4e7a49dc5d70b96092a498c43b12b9)) (q (ReplayFast.packedGroup 6 0x58c9ff827c84df0134053853904d6030c3ae91c7032e529c2bb826f087a004401f83f5136d09ae0ef8539009a00440b29323073209ac277819d0efa246a061c0bf19d2188413982110185188629c80a7017e02843108185021a043c1b885370d9a094a310c0a7127d030e31a81df0a72029c05f804d002209cc884820f0382071c06181630d42067403b8749156618844d188da8c6b077c29c80a7017e0134008811d26b253b49ad86db0dbe1c248f984ef0c6a51d2277c70d292903e63d3865d04ad03261168724814f03e41cc87470e0e029c0cd83a10436032405f804d03ca13bc8b28449133a036450b891f087e032ca108acf06c210f4210844d130a22dc0198a13132d13be3b2857909dd1d1e06482608e0f03e4207c04d002226640c840f981f2029e29c8439019242f4053899c87bb39a41748ed8843718fc3d380bf009a004410d890f1292517210dc7a70e4a54e433f41e7808e513a064c77f132251b431f804d002207940f3819701060864674896301924ffa0f3c63f0a7201340f380bf044e079411f821a8193032448d43138c7e2ca210dcfef2032404c2528b42817f01340f280af07ba272405f81970c7e08fc58940bf817e065c1ee408b811651d205fc0bf150d086601e93a5264603cc1b893ae817f0f740cb80be83f3151420740bf817e14e405040bf809a0f744e4812d13b618cc322919b067608643a381e5009a02bc1ee89c903be043c09681410c66043405f85e913e60c4c0fc89628433043c08681df0022277c4d987070e1a237c4d3821b0bae086448d894b10ca18724edc9c923360cec39f89d9809a00444fe49c98efe0f76057858907ba013400887a914e90f768cd804d002216241cc89c913b2077c057833b2da217dc1a387a704c20c143f682bf2d9a007400b83dc93b31d2439e85ab2c9e5b441ef92051589273e65d92c7170127262c4819b13920e644e789d184c20c1449f49cf831209848b28449173527268cd833b127d268631f93fe933b231c76c4933823a0c82494cae3148e59fa3bfc1970efd0ebe4948933133a0ebc7544995809a2baa234c469191a2d5428e8c6e88d328842348c74932304b409c876c9307121c7f046cb870620222f9c6cb0ca21872155c3790be5049615591090249202e2d685e30b2506364fc8b2a80bf017c00b803d0306063440542378dda08dc8e04975805a08ac101408581060214369496f9066062237dc15f0df5173e2d887410c66173c2c949658d3646c24adc59b07e12506b16955508f924f60ec8cac92730134008810f02560c82495c04d002201dc039832081f7013460280d901f628f2491c50926dd183e08f81df0642183c8bc40e98bb603a20b5c02708ee05aa34fc6510d3d240e3d3881482bf1d3c0af8902892f0d2c1ef448f84920022224c497089239ac2478e74923344ac89d4449892e1244254902284632ea45d78b9118c22b82114cf5b046208a411b8f70846308c475d402980521122365c0290d95245e0148938921300a44c84079805201e203ac02900e9133601484cc844b00a4112490380522422046c0290119234e0148b4c8e1300a438444cb8052132a2bec0290af915b6014856c8f5300a43d4472b80521caa138c02904e10f7e01483de860f00a418340fb805203ea459c0291599023e014808e814700a4051486b805221aa1a7c029069d220e0148922839300a40e44669805219a2417c02913d920b601489748ec700a43b14815805220b2352c0290d49202e0148a1087f300a41fc440f8052103a040c02901011fb60148a888fcf00a43f3418b8052062a3e3c02913ed064601481908f1f00a452b473f80522682385c02912810a76014829c8ddf00a439f46d7805225ba206c02908191b4e01489188d9b00a450546af8052279a34fc02913a11a2601489e88ceb00a44ad465180521e3a209c0290825173e01485ce8c5b00a4377462180521b5a30ec0290da5180e01486028c3700a4357461780521a7a302c0290ce917c601486508bd300a431045e5805218722f1c0290c35156e01486168a9b00a43024549805215222a5c0290be114f6014910c8a6f00a42f4452b80521792291c0290ab5138e014854a80a700a402944b78052148a25ac02909c503be01480ee894300a425a41cf8052073a245c7ad0a4e4a7222ac0290c59109e01487a70e1617921fec05710490fde1498592875f129c1d743e39c86399c7388dc5076e204a1edc1c72bf50d0657f8c71186231b41a08c0486cf58cc5b58b6916ce0d9c9bf434580520f8a133cee1050640ca006c00d04cd0cfe3d78256867b00a4384829c864300a40ef891684cf0074133427d91a650c440a426387ee12da116c0290bd6019c00180110f4e148c2f141ed83da1b0457e8e1a83db38440f68b4f014f079405381f883db38449ef802902ea31bc0fc800301524d3cac8965717c64a342a68c6d130607b40ad934d187d07e66378aff06f2118c9388c70831300a40748ee10d9a089c75c966f028604f402682e9206a26ec171869d1e5a54544ec40e98d9a3ae4b37814922de03a4250849d068a2722074c2271d72013401b80e9045a122c7969681031207e413e8433125507e6014818901d23ae401b8227009a07bc58696810916109c29b966f13921b3401983f1108a1edc4058f2d045a07e40a182e31d66) (q (ReplayFast.packedGroup 6 0x416045895901424e940578271014204140a585b522a5052e0c3819b01421a5c01480eb03be02fc49483f9029609ac0a74105830e066c05086970f0e00a407581df017e01348cd810506761b0c1528ce1023a1f4c2da85e912525a3c6cc801725c60332014d3a501d6077c04580bf015e0284026919b03ca086434d802906764d2c08e80c30e8a1cec0c382730dc20c349f4818916e2294cb2081ae84e707e45014271a662529a014c0eb017e466c01482ed14b100a610c80eb03be02fc08e92c7224e23540a787790f0e00a4135c0370c9d0866057919b274a03ac0ef80bf01421bc410c8a5905da4b1c46a92010dbe4cc43c380372556529c5594219815e466c9d28bcd01d6077c04580bf014201340f2833b023a086405981c104d604143bc8787102a19fc0c48a5315c22e4424292c084d7070452f8a0311060a840e18a628433064406140eb8a7202bc05f81630116065c99080ea82c704b413840eb8306065c087810d03be022c05f80af01420134008919b0bd21db448d84e306e2194407593232662063a075d42128b20c6c1b38a030365022e05f80af01420134008919b03ca1d343a780eb02c600f4096810d132210cc10c808b12fa14c431f93ff12c609aa0b1c1df23ce25740ce86c902c2516406140eb814216c407593a3274903ae21c81df014216c43a7874d017e466c0b191e723d206742f4803702ce05848a984331a2a5164090892905da03aa0b1c1df014202fc057804d021a058c138c12b025e00220b1c03d0b621d04008876d0c7e0dc40b1426ba81e1d3c3a681410dca203c0b542118d3a030a05fc0a101921d3c3a681df042216c43a080af009a004405f8337023a4d6413985e9021a043c3e8863f02c725f445940bf814203243a7874d04224c8c057804d002202fc138826b041e058c139d1e923ce257449541639332058a138c0bf014203242d887370e820134008827d01d902fe10880a1019216c43a787370e821d34026801104e209cc05f827d8afa17c2139c741086618fc1a28b610f1d09c699180a101921d3c3a680af009a0044135820f04de479c4ae80ab064109be096816284d73cbcad381c702c62572108c0a1019216c43a787410e9a02bc0268011275e33a430493a50d3a26a41388211017e092a116cfbf1dc60b44739421b87a246ea103c3d10bf1070e3a2873b094106f60cb963282d740945e78fe2829b065c49340f7815e199cac19323057e03dc29c81c52a560642064c04d03be03240c3814d02d606f4103865d0cb6070a103c1bd015e05ac3c380c9073202840a683372862061c0cb873b0e8a0d940ef804d0022466c0f2821b045a070c3308665294e081c12689990a8908b619b86670516093403b8bc1122d086e0de816b029a0cdc0648187014214e40ef804d00221a6c10d8667126a0a2c2da824d2a56245a10dc0a10d3606f4057816b0f0e05340648187032e0e641b281df009a466c0f281c30cc21994a53821b08aa0524150824c8437081c1f5869102324752103d4e527fe06041ba41c3866e0a2c1268073026218720dec16b014257640268011014203240cb818702d606f42d680af0f0e0e6429c822703ca12dc47b96ad294e0ef434d84e9130e24a456841bd8b8e1e1c33a95d911e6196c1ed416b819202843a2881503be03240c380a1015e14e40a687450bc61cec25081bd039e17a41cc83372862065c02681e513fe081c0b592ad049a12fc32881c282d7077c2f483372862065c1b28011048201dc039814902d6505499894a7054a16a42b988ef06821c62103c0a10e8a0cdc26541bd866e04c408f83510dc61754126414d8192061c0cb80a10e761d141cc81df009a00440f2814d094206f40c887d30a7a081c04380892982184c07685c91015081e39d87450942178c450803706a2094a0dec73b0e8a12842f18011038e020c3ec814f040e01dc013821b037a2054125420d841a2814769420d806a00c473241bd813e083437181bd097e236a10dc207029e1cec3a2861d22361b5c36a80ec829b03240c38197014214e40ef804d029a071c3ec8207282a086ca95861c8437197415095d90495053620780c88147060c087810d03be020c1b8891b09c6028a064c0a10a724c8406481c5029a5a5c0c1810f021a02840ef8a5f04360cdc4c880bf06e2156a10dc21b099a094c09585e884370504160414d845a27fa064c5392642071405080af03be07940ce895d23ce059c0b28161125647a40a68d152662529c884964701922b1a0c7c1df0e120d0a064c9432d2d030e53182cd16ca390a05fc24d026204f44ae892b04990286b0885390141029e03586dd01910286053893f013602fc05380c301421d748f9826b009a004448d4185922a0482050c04d0186029c05f801101421d240c2818f0e7a086c12582530d5e194404f803913b2180c322809b07ed086e050821b0d9909ae0c7818511a6028ea5080a281430284061826b014e02fc0268273062609cc04d826e84e710cc229426f8022092c129944526ae018409f80db223d09ae061804d0436029c05f801103ca2a1c1358249049604fca0889f301b2251a135c6330e9206140c7873d0cd227f4357421b817e013400887a704360c54a16421b80ce243a061c0af043609ac31a8539014e02fc026801103ca030c9b8826f249a0a94884820f038e) (ReplayFast.packedGroup 6 0x6bc2f680670bd6089c3358ff51da6383c2d1802d0252049c3dc82030bfe1fec7c0912b0ad61ca40b88fd8824f089c0338213014e3fd476981af1c1e00b409480030f960a0c7ec949b024e16a20b8c00329363b4c2d180110cd61fec89581710c461c6ca4b85a882e317ec2c9869d0b5104a676980030cd63fec0b787cb05063f64a4d891e824f029c00f80d5128502ee016963a814f17b403385eb0006004405387ad1222157412b88dd2cf623dc29391fd0a661b0405d91cf080e12f42098763288e1aa48f8834d051d02ee05381af0426019c29986c10f5a089c8a582570a66286c576827b2b0659643e58349116d029e03380a722361e9c274967b024e14ec05d86c10282066c2c441278cb6107c27084bd1b7502ee1098067014e446c3d384e9023e06bc01280a323ba1f6490e853a814f13a42f680670bd6000c00880a7066e18a43709127035202ec5ee84f908ee11d427d94a108de14bc2a080a304a20ca40438027015a049a053c129014e13a408f92b700ce17ac2ed88dd043205040a386c102e214ec0c595ff04c1062e274811f0bd60f6c0c5858882e31b0446e85090a5e07e426a83db0e1615240b882b9074e1cc20fcc4d700064554758837f0e1e07e4404421980ce084c46e84e9023e06bc2f6802501465b5c8ee96470a7650ec23b8475057a299a053c0a702534adc41540a7814e00a495b850909ae000c2ed8129101251cc3874129814e1e9c1098067044e0f1c07c8fdf02522d0c7e5875102822bca053c7a709d2047c03385eb000600441b280a711ba095c479890909aa5b5c51580c2842717b43b241f9905653da0d7c105048e061e09f893e825f405c76c827b05061dcc7ef412984f62822077c94b0c39028e2f696c10142061ca1c80670bd604ec2748129025e17a4001801111ba03bc3de80a30fa103be46e84e9027600f4113827b015e06bc0cf81f9041e249407a80ef01960f6a0fcd4450ab6591c234850f156106be001865b0cba20ba0c3c0a1027600f4033800303ca24443de9187105d04a601e82130252449c2f48914829724047e140a18142052a0b0c88f2831028601e85ed2d8209140b081b70372061c0508087011208949c5911f224e19e40d440a1807a000c008802701ea174c2e880a108c9061e01e80670006004400a806102fb237437c41618bda5b041229178829750e4033822700060ef4b11813584f605349b18986819305041068067067217ac46e89090006004433585a9045a030c064827b0d821c6c0e1856b11e6232c49495ba8193019c46e85eb0b5a46b421e80c9096e32a2064c089235a000c00885930d3604d406486c0826b0eb41d187a727ca217208cc17d0d7d0416157811907f6041208cc1050a661b02082c6c12cbe17ac00180110b5a1e9c316856d0d363524b2340fb92061b0207bc5a51c5103ae043939e81b30074158827881ab01343a78048819b013402440a18fea10842e9406f8ee22b5a024c0490d3a07fc9a5863880931a74014806f072e266c15e839306961d4487688b9274616b4024924d250e57fc4948c0501420334125830925b903360c48bb117220cb40c48b7117622ebc5c88ae10f9658dc1b0879b016a51c406840a191721d44014806f072e266c1a58049249a4e8c2d685750d3a0af4a2381ff060a0884129876b087901269d185ad117200a40378397133643b434e82bd288e0e4c1a595150ea21d1439d8365019a0c14188865f061e4d640e181f9054202842578825001212cc1188929157e146c02440a183a24754119892904621c0c25981eb0da6036405093c71f9d03362d68397133643b434e82bd07260d2c3a8874506ca062406a81c3069e1b8412591d5019903562d68189133643b41b295c9161a0a8c01b824d046224a495691d509ae139c55640cd925208c2050c2ad064a035461588a9107a028419583c081433134627898d18a1027e49481891735022e04f822080df00a434e82bf13360a1c13d82bb22ca1d440ff871b011616d421693df14ee070c49a88f72d5a4ffc76c9007201e404c80b8f87076e01ba045c0290d3a0afc4cd828704f600743a88da705764594a3387450e7610f442e808b0142070c1ef83110dbe0334494916b2cde4a7452940cd849616b446840a180521a7415f899b04f60a1c3a8843d0e8a369c00e885d011607fc00b916528ce1c6c305844b126a198c926844f0b5a1fb40508227125208345a580cd1da63fe46658fec819b1c9c05fd5f71dc502861108189125207ac529408b8d3a0afc00b801d0ea2369c0ff808b0142182c49a8663249a16b411088f481431a7415d916528ce1d1439d81c307be0c442b88b4681174594a338227168d00a607581df011602fc050804d23360794014869d020a4c8ca2c943122ca1fb400e801702c2046405985390d864d2c4ae85b50e8a1cec49481350f0e03dc0fc80cd120a459c0c48291063a03ec5708b91090a24f209ac0eb009a02bc0508029020a4c8ca2c853922ca1a74a1886c30b6a24a40ef87ed12ba1cec3a2934b003a003c04580bf0022466c0f281c30cfe0f7c18887e12cde135c5b88a53035d041607581df015e0284998862b294d00a605780a1274a09c4082802901d6077c04580bf015e02848cd80c30e8a1cec0cd81871172052c52c81350b51052e18e89cf0c4904d6477813504e5))))) (q (q (q (ReplayFast.packedGroup 6 0x52247ef4389a8723fba0d8c1b1281d0dd62d696a686b309442c18d15084e17da066c0cd06e90d4e16f901886573b64081832b118d033676c8103118e3b6408183590b620b44360898f019a3ee21a8c58f23ed0d361a68ed9118e0d340a08946869f017cb4b434d869a0d4480781411cd21254248834f1fdd0d461a9835122e20ab455a435186a20dd6734814106990dbe47486c086cf3f2c9a5869d1f720b1476c435182060d442da83599db20b449d18fb886430c84708435584a2172c2e488c327be591a1a9c14906990d467f78ed91cd2263c1688fb90d3a03548d88ca927fa09eca879650869f10dc809434d86823f2c76c82c505ae3ee41a4d48b1fbd0d064768fca867b1aac7f7901119e6256c373947e86573b64081898f05a23ee4194c0d5003d0c962e5814a864345247fe416b8c8a00440b58433150905ae190829f0e9e1d3434b869b236a10cc2b285990a3e591cab9816a86431d3c981431b8bc60d1218cccd926aa256a18ac11d29cd0c4e2348aff18de30fc9648c7085db0bb409c812d009a004c1888afd0d820c4c7f586432d190c4e08694888623190c32c430f974a1d9c5cd42ed96a60bb2183c18913162ad2176c2cf2d2a27840a096d3009a2c4c11f82ed1da2124c10086c7066e2a72176c141027a5a341c3836f0712457461c8b5b0d8e206a167c04d0ee50b365b1868508850b0e17383e516910b062d5814a85633b8c1698fbe855f1b0435c8e7485170a2c32342ad8b5a0aa62e6814a854f00d456942a5806600c46ee42a18afe15dc0a542918a56052a145d6a50bed09f618387ec84f3196c7474097860a025a10bc7c70e82178c2e741af85be20320a7c5ab04a5052e2fa805f0bdd04a63ae82a681c316bcaeb92970bdd036e3f48452801b017c006865d001225ac412400d835e017c0a787af1702053c3d387af00be19740d7800d155246cc88b92bb0e56077c1d3814a801b053c3d387af0cba000c008896b0b220aa48b3800d038e1e0413280db0d6e04a436080e1074e2eea0d7c1af006e197402f88ea825300e409441af8cba053c3bc92c702a203cc01e8216829f017c32e81af029e00e4475414f80be06bc13c8aa9249e053c02f8009050e0b0a13cc5ad285e21fa0d7c14f04f205440d78781222e164489387d303d655cc413427980be19742d692050f020aa20a7c05f0cba148c0a7827900122aa40a892bb1ac109e602f865d00061cd20a7c65d00be000c13c88eb023a07bc01c814f03722264927831109420d64302427980be197400180112da209e41548025038e16bc18c427980be002402d865d061e0c44250827904ca27741474279905a0542139c04d163109c6026801084d7013400885750afe248212bd57511fd09462e2805f24c509161a58a668457180411c827f0d7908961158bd9044a28b2115c22b0052141a118c2e5059d08963af8393044a4934115c21f0d120d5406f42258c22253c1a9869e8433087c0c44213aa7a085428241f989563fda0dfc05f0d0106be0da81be831703cc6cd417d80be093209bd2370b5a1e9c2be88d8825303cc4924123809a2a7207dc87d03110376360893e81930134008811f22f246e40a7805704b6036a05cce1904563b8a053c059178d028e02f8252814323bc732849d1fe50206041899080cf014422d405f8426017c0508081256e028c03380030022089c7368ff3017252e424a80a7203502e676e93fd04f6598449394430ae5028602f81df0146000c008899919b5020610980a3145e17b42f580a300ce55cc040824700e6017c050840b11ba4e22050d11b0ef21e9c8dc943b127d0206ab992b70bda17ac051806700060044113805f21de05443488243014225243d3911b0102032413080b9288e102a040d331010103260d0859481431b0405094b904f611c2050c3ad04761e3202fc05f01920ef405180a10492019c001813528720bda064c05f014617b412383bd1dba3f3c16f82c505ae40ac7dd81271fc5017e06480dd00be00548e780c508c903de09b833c80bf017c06ec11f0192028c2f6806700060044269886f010e019c05184d30bda133c07a86d900060044064886f014203dc005812301f6526c05780b901b903ee00180110146133c07b80f52b8103de07a803d004d032605180670006004401e808902fa022402fc003002200f444a80a300ce017c20188dd103e009a02fc003002217ac205801700be43b2053c8f301f5028e064812901ee029c033800301460b4416e818b128601247d8418b8252028c16e82d101ee17b4a4b8fb0814704a405180f70bda06bca4b818a835f04a405180f7014e019c00189430092062e73082c51cbd04a605180f70bda03247678e43058e0b6476681271da1032606480f6824f0354a4b40c9814e084c06440f7814e019c00180f7024e22d476f902f20620a0c7f2949b05d239ba093c0a701ee019c09380030022243c0948afd02e340dc13f8f928253084c03380a7087a03dc093817104f604a48e3417185060b9481b4129814e019c0018011121e2bf47f5949b0251049e03380030022029c48781271dc63b94252872318e904a61a5826081ef19ac03381af024e04a40b88dd71dc63b940178831225a03da0b8c129014e3b7a094c127044e4ff40518213014e42f2093c21300ce049c7fc40a3814628aa093c0a70426) (ReplayFast.packedGroup 6 0x29c012830a84df043c03f8163021a077c1b88754833300a40cc82ec80ff0f1c09e807f021a043c026801104de2644126897d014d09be05783c7025a043408781df009a00441b8826f05d614521e3c3c7032e32e21e8cc8d190e142c63a41dd83ba0a1218fc807063e0cb461143c7878e01fc12943c7827e0794026802900e6004449c810d021e25f41e381a9271655cc7e786c1152a40aa1e3c6c115fa20ac7eb42eb809a0044592407f815e00a40c1810f2472017c113810d03ca077c0268011032e26640e7837112fa4ffc15082eb2abe264c03f42bd97f627047e7427d84fa0af21ddc02f006a375a1dcc1711dc90ece00987de82bf057c4834231846243d21b1c57906c50c6e3a0831a86cf017c1d9417782ee0d9a11ec58504790ede5b08ac2817700d405d408f8382023a0ffc00303fd09ae19b826a87332b1c1294389877e1bda1b3c337125d0b260d78bbe847b15d411e4079838e01e20dac04d0f51023e0da808e848b091416d41cb85920b8472241059cea3f041638a66813f04fc0a4809f127d033623e8874813f027c360874d0e824a7204fc067013e20cc0268189153a033204fc1050006052404f865b03962184066409f8b6218fca1d8367085e20cc09f8105013d0d9e41280030c8618fc082883309ae015c48985d90bc61ebc0c489d4813f505404f43638b0e1a7451c435395de0c8c5724349877612b21a1c1e92b150a0e5618188812b0e9401483a280ff025403f82831be50d0648c87fa867b0b7416b8e62865702bc04d87e103be060c3ee84cc8633166c18c4325919a407481284871fe90bae36082ea86435924568430ba7fe0012027c04f035e2a4c77242fb86160a6c0e742f582fa1d0a178ca9d266a2182175cafd14990b36009950883fb21f4151416d809a05b4043803d26c2206c079833524f60d0a0b6c03d03fa02bc8ab949302da25e491142678382138c3c04237abca00444de420b991a51cc625420798ea30fc5a7872f18d907ee0ec81fa83ff197432d955480a700540058843009a543402941fb8f3215bc4dc41bb827e0b6a0d5c77b2bc506061688dc482df27445af415daa421fc422c412f84ce3f9a064c0c91fc5044e026823e81933f0c3768fe680cf04142fb404380ae019a016c11f0192134a002c02d131e3b640219019000a16d40168e69024e292203ec0d513590016002802d065639a2002c02d1cd23b64524802d06823b647f780cd16fe001402190190d3a01f40c493fd131e09ec8d880d5030232a4a87407d848225cc6a34005805a39a47f78033019a2dfc02190192022384403e901511ce166c76c8ab50682213c002943305a2263c9fe87cd02ea3d247dc80d504f60c8418283ab06962caa03ec0cd005a39a47088b7f1fde010c80c8ed928660b447a48fb906821a740fd85ad048604dc8fb404387ba00b603e946d02de044c76c802d02de06ac0ff80cd2022405480c86e700fa010417d859d2926013409e812f1c2205740dd83631ffa3d24021826f125906ae49d901882df50bc03ec02d05f605bc76c8fef27fa01f499d8181082e3f7a03ec2eb20263fbc0b78ed9005a03346778847117e212c45e803505f640548088d3b0c2a01f480c833d0dce16e42dd86bb0ad21c8438e820680fb0bac76c807d03563ee41658fdf0e9e0bb20d5c07d0b6205bc76c8fef005a0bec9fe827b202a33bc42388bf108a20042ce81ff0d3a518c87c8f4905e21064105866b1ffa1afc3e385ce80fb16c40b78ed91fde00b406682fb27fa09ec6778847117e00d480a859d20223f2c2c583190dda08dc16282d7078e00e47a485690b6e0ee47dc8fdf03f619ac079869d035601f416642eb9db200b417d82f505d63f2c16f82c52032347c7dc42eb9db200b480a82fb019a3fbc0b78cef108e22fc9fe827b05ea0bac7a49011027a3844a12901902262c4c3f280f31a8e1d4c33589e085d73fbc01a859d019a16fc20c833d0cd60bac80c42fb956a04f45de42f59fde05bc76c93fd267606047ef803d036301344cf416f819a40440b78fef19e6126424390130362403a0b7c0cd202250bc80c849b0912404c12f900e805b033480882fb201e00b42438388805b3b64016901302de3f2c16f82c505ae40647dc8fdf0b5a257a0b7c16f031716b452f814a82df04f4a1c8fef1c223b640898b1328663d2412183050316163c2b191f6805b0bd409e816f05ea3b640168fef05f6403c7088cef064a3f7c1658fb928c60eda192c84510f616b4066901106523ee4a0d832485eb0d9c0b7c1131db240641728348805b0bec8078ed9019a40440b7805b285e4064a088e11005a0b7c7e588b11e9245c4023821f1ffa179c17a421f8b960b020b7c16f285e40620b7ced9202e168c35594111c220b7c7e5816f0ffa0b947ef8113043e3d244ba804d025d087e07980410b9a090c182818b153623ec927821e82df215c76c90172822384416f8fcb005a16bc1a9866b000604bc0b796c122e10d4e17d900f1db2033416f8fcb0b5e40444588f4905ea0c961928ffc85f73b641cc835328524064a1c9013202e1c8c066901109363fbc677884922560b9416982fb1fbe3ee43e18f8686a703342d5805b06a650a4a0b87010d9a2c4a1e3c2df078e40621a9cfcb1db20d4c7e58ed9078f259416b8fde876f50cc7a443998362406407a8ed905ca)) (q (ReplayFast.packedGroup 6 0x85e8aa863f0c8618ec31781e500be013400883a50696266413c84e917b623841cc41858c7e1b04009837f156e190c1d6412d82720134003812d0621057610e805902b905ee3e280da805b004c016407599aa087c54240438c9600440b5844b042d00b6016804d00861eac325856706724c0c19a81e92a120c2c112818902f5010e0168075172a10d4215804d0ace0c2c070804d06720cd4176879d008501d6016804d0ace43cc14d8339066a0c2c021c17b147a0862016c46700ea00b4021865b067d010e0f4916d0ef20f3401682bd069201d417882f92b0e1934303804328d249344f082c1279601dc0c289d3053a50fca93853c830b1e0406281852bc100b61a48075070a002402681e9002207bc12d916d0ef21dec016838304ce11621c2c34900ea02a40f4916d0ef21dec016838308b207045548781007a15321c1d43f236610321b8d52117b24d5c49b911e86930bc400990f285f701341854075809a159c03a42f98b6216ac31d804d0ace0aaa178c28d27cd0af60a787d50f5e21da155c00506da4ed214dc05b120d028647780a11fe907ee02f86fa83c7001c1cd41d5885a114a0bdc2f1000905e6b328e1682c705e4491816282f3069c0bc8c7f1896324c0268021161505e60d3804d0a2205e4ae684db070a05ec5808c7d0d6207ea0bdd25505f2226a0bcc04d02f22b5c5a28b592c122d420bcc17924aa05ec4498c4911e21ae439941a789ce540c3bc95f082f70dfc4a6417982b61bf4620879903aa05ea0b1c04d0ace355426b81630dfa05e45808c7d16a2074c3c9815b02f505e623681e3034e056c5ac86cf097222140bc88e309762cf20f1c46d2476225c44481e3053605e459e429b88da48ec44b88811369058e26b804d161631fc5ad846d03a6056c57e810902c509be2bb85870c0e2a12114c833045106ae1478294832f017ca908366826f06ac45640d980be13d406c8197055609ba06cc05f09ea0af4182805f068e0a8414a800300220a3c137919f0f5a28bc92b829b026e4a748a584d70282139c21b80d9000a475400086991739065e15080030022017c2d5867b032e2314b058ac484df03f414a8cf911ba0bec003826f000600f409e815f00be0d1c91b831d0022004c0a088a109a60d24b60858f06af0dfc249434980be0dfc1f089d684df00f402f952104dd0bee0af805f068e48dc2c4426fa92609ba175d4b906f109be0098a02837355cc17b40fd84de0a5402f82bd22964bfc0dc937d2d8253841a481b926fa0af414a805f22964bfcb6094e1073e28f4561924d11ba09bc32e8a3509a202bc07e82fb02721cc20dcd6c9057a237432e8a3505d6134c14a914b25fe06e40af91ff077a3f8a175c2eb04de0af414a914b25fe017cb6094e10693050439842ebad920a5415e914b25fe017c0dc875709d10af6321829484df09bc0afc5db02bd0a6e3208003002204dc2304295863a000c14d805b018e0aac14a87a72236140c38c83b2852b0aac14a829b00b6031c15e87191fc50af6009823a855728bc14dc5db0536057e31f815f08c10a6e0a0801e852b00a4003801e84f3001c1f541b98cba017c3d78535032e33f2063c00304f658cc150948d294e197451a829506ae031c14d83b1039e077ca2340c7ac6609ec15094a7052a0d5cb3d948d11ba111c32e85c10a6a0014001805f26fa445c0dc80c71012218441283e104f20e0c1c0845f000e067214ad63304f60a84a53948d0cba000c46e86830b8243ec9b1801e84f358cc13d8003010e19cc00f415f8b5a057c13787a704f21ce4148427984f21e9c0e2881484f31e9c2d6873b052109be91b805f068d057e0af82018c7e1b020afc4390e0216c40af887327463f9c7de82cb1dc107e601e81e1809a444a0e5cfe313063f62095ca9d04f2218207bc039025603da0dec2bd1749066607980070221065e2d59204820b299c08282df0395063e4f092528307001c4c04179866a0f520b6d0bd1ece17dc0bc816d1cea04240f082610a5e57fa0b6c6b50d72324c13090bd02da3d9a0bcd03503f239c20b6c52d2bfd058e1a4817882c3013409c812d0cb105360f28c44821f00a436040fb844e03ea077c01101dd043643082010a05033e00e888a8147028c00440a783b22c1200fc0c3003e162203fc55910d5001e057807f021a043c0ef804d0022058c05380070052033c0b286c90d8225f40a68161037a1c2411a84e3036620145d28bb305290586360969b0c4a3f5a0a6c39127cd033e0cb80ce82534e4448240cf80fe058c0ef810d021e060c0e783710c2e00a400380a727ce255c7e181bd0c49001e0869427000d01d6009830a800f00a40a080a700fe058c086810f03ca077c00386c100ea0dc40c184b480eb00a403a81bd2d361c6481540758c2e0e440b6400780521b040268011021a043c03f816303be07940c181cf12fa0dc409e8141014e033c09481bd029a063c3848989046a15fc2bb858700ea0584b208b210502080424d8eb3000e08246024129821a043c03f816303be07940c181cf027a0504053804d032e00444be8371005204a403880810be610b45ff8bf700ea595426c8bf8819f050403f89f3063a029c0b1810d021e07940ef804d0022073c4be802917c606f438480cf0555029e087946b00fe058c08681e503be0134008819904de060c3b6854d12fa) (q (ReplayFast.packedGroup 6 0x15c03b8b3f0d8200743548293056e4de4a22414f811a002404f805f04a10236046809380be067a046c21f005e0234a9080250b66505c21587d908c90236004802f12d210249be84c508022f6418b92cb26f20acc08340098c8600bc0468008811f1b2c281408d811a4d5c120408d805e024c0d4805b0c862d74047823f000600440b6911f224e281c353808d0b26181c23281c1261a0afa046c02f140e447c00180110b62053c1eb869505b602342324093847e190c12085d726ae5b5ca228b2b0196182423293790126016c67b878b2372000c008802f0c76041caba847906be1a548d94251805e092a11fc05b259608fc017800987fa002211fc05b04824d5c11f8cf723710906017805b049508fe26384c900b6000c008802f0bae0184b6b865b0e7e0cfc11f83d70c1e0eb211fc02f0c7a08fc3188256847f00bc1258289165508f612984f28477323c4608335183508ceab98a50844b21c4731421d805e0a2a10cc02f138508467718429206d079e2d782a8838f094c5d241ab807a24520d1c4f11915067e0178252831f099438b41858d7240aa0bec6d102f9060e1f08a6082fb1ab46918d18823b047419480d8823b004c02f833b023a16b44624167acc6390a033c34f00cd02a61528e4880cf02a40338251054217dc46185c70b921704a53933928a1019e03385ad0bee21fc2c186a5005e06aa092c8dd0249055e99084b6825b194c3cd867681534bd41aa800f06b102962e6814b00d702bc2d5806b014a090c2c780a9048617342fb87a70096072409c82608153029412185f70b561e9c8a540a580d615e449f9465009d01ae2d59617072e1d740358553034217dc05280a90862114c0cf40a584864d5ca22912700c20a3c150945104d200f416d4099a9524a1427389890465025e27381e301ea1efc8dc407f800e477203ac7610ed219da017c07f02ce10cc052802f00be1e2c096815700ea00a400180110cb6114c2328007015624c44be809529a6025c15b817d06d6041a03fc07503be0264017800300220294055899900fe03ba096c02f02ae18bc04c807506e6557c0964099805e01d4052818322ce090404c4183805e029403a91fd0c5e061421c81570052000c00394a7087602ac0b289ab03061b040be834b02920ebc0d1418582ae00bc926860908661c7a0abc643005d023e30489892abe119203fc07f005e029400a80030022005c34a4075830a00ba021c00702ad00be021842b005e01d405281fb011e093203ac043005e16c41fa4043805e0134008818f0e021f1c021830b0d461d3c0b585cf027a0842021c075031e0134017830b0d46010c047c18f009a0edc1854075814a00bc0fd824c805f0014219804d031e4ffc1db80750aea00ba03ac18f009a4ffc00880a5005e01d41b5824c805f00bc05282c1049a04f40e3402f8872063c026830b005e04f42c4402f809a063c0b38b79000a08fc0528227005e090c2d3821d1fb238345468f42805f01340c7816716f2001411f843f014a089c10e8feb1fb23f9c70694cf005e21140f387b71e8635ac7ed8231125a1dd422b80cb249a0864047861a843b0dec01492a0843310bc1f387ee842f162448a8492831f063c4b393df2d2a063e21c80a506724f7c0c74215828214820c7c70103ca10720b6c581042a08f20b3c339014b059c9ef80a482cf085c10c816713c202940b68005043a00020b6c219014a059c0f28435083a159c6aa8141031e0d340b68000843b4a74b6982ed0eee139c85e84490856278a10cc1672d29085e0b38b78822b1c140c48305022e0b5408a417b9c8608e47384167814a190c3d6925702cd02960028433014905a642f8c18814b05ec026816910c2062405282171066059a096c63f122e04b20b4c17b042e18fc052804d063a196c56192f103122e945cd8169174e2e843b38ade842f05ec02693ff153a10cc141417b814a17dc02d814902cd0296052804d172a190c21593ff153a2b0c0bd81888417013418341cf8e360aba0e3c28d127e082c001863f039e0a6c02f809f038d082e146804d0d9a073e21c820d0b4e10ec85e891f07e2211c45f884f0f9a21143db893f08660014146890b0416019401b80530002050c09881492a1a0ddc23d81cf016630fc0688afe8417290c10690bd0b4e098449f8b41041611ac04b8189049a2e6a105c7f90f0a08e476b420183d6139c9f5419f833e0c2a0e3c64302cf18fc096c167025a004c04c823b075a1f22096c09900fe04b4009831d009a2cb45c78ba70e5e2e7c24586f510c220845d0921d28e6135c95641678132004c1d682948133190c09680130c7e02640b283a50d82162204cc439025a08044988365255a135c02680130c8618fc002816703ca185418e81c70a1210bc2978099041636ec581880925de143405341c7825a059c026863f04024ab40e380050c760794219943b1b7642f41bc41c7838e18ec31781e5009a00445ed84e8840301340ef80111332073a0b3c013025a01fc321879f02ce1e2c317863f03be085c0838413040224c4065955f06ba0cea0b3c63b0c5e18fc0f28615236e05940b38a2509ae2bd40c496a1171e2e9c5d089cb173d085e2c085d70f3e01fc0f2804d000a0624430823d025a080427492ac840310cc232407f802604b40c281df04020cdc026801104c2085c498899900fd) (ReplayFast.packedGroup 6 0xa4a23805f104a003429684370a66266c9518025063a047403987bd068e004c2408f67011d01ce0018029288e017c412800d086e4a8c012811d0f4e00142998003288e017c41292a3004a00240b0911b05d50056acc800d801a00248a28011801259ea006c077000600340f7809900e603dca2c883304b600dc00888a10252004c0148b8107362962006c099001a002400a81c50caa055c386945113fe0024033828f014500563d3873b002a01262d68290802b1cec00480030092026400680770f4e22e4012808b01be002c00a93e9024103de00483970e1a1952006c7a7001200349134073800601cc12d939e801b019c08e800c81330474049408181022c2a04bc0092235023e26b89c6810307641df80770a360f2441f88ab0102025c0478b5a812f0014004800323fa14bc42c936d2235023e649848b191a07cc63a408183b201dc1df851b079220fc4558c93190e0204646808f11fa31d2047cc8707a202068fe800503b201dc1df851b079220ec4448c93000228bc26b84e718fe11b4131816280bb076c0a6808e803731c464780f716ae006c623808100ba3222040c0f716ae006c623804d160e07ac647808118e2042419680211cc231ec04b92e48037006c9eb8c8f01f20c8c60d832f17464da463886b501ee2d5c00d816b009a2c1c0e98081234a0d941df8c910756041c0d28c830a4e026200dcc8918e2323c07b8b5703e622948be851901f2042419181cd183630d400d8c91071605fa07cc0f716ae323c0408c7101f232440998c8903e622948be96d90726073461a4133826603e604083d5191e31c407b8b571912137cab040f7991e0204638804d03ca001c0ef8b071912562c4d784df00ca43fc63280f902a603dc6448c710982145c2858c9125c6320a0a9cc7103ca32240268b0706ca1d9c0a940f998e2323c0f28c8909be02040ac8c911bd2311c0468b7306ca03e20accc71191e079464484df009a2c1c28b80f906ca25dc8f786ff188e0e4461a40f9991e03dc1968c4681ef4f9c040c0f701022d5a07bc31d01f2322407b8c4722c220fc4558c7103e6323a07bc08101ee2d5a040c04d160e020407c8c8906ca0c74638802919221d9c64740f781f232240408365063a31c40ba8109191e137c90780f714d103e60408c7101f232440ac81e516ae04240268773039d05660f280f90d8232446478c710d6a0c745ab851d02d6311c2418c830a4e40c207cc1e516ae0c7463893d7188e120c6418529042a03e4647831d01020d9462383c3107e1f5c3f58c71021200849188c7b00ca0802040c08116ae0c74638804d03ca2c1c64481db02b20cd46478c1b2a32054a0acc08116ae0794644831d188e458441f88ab02a6013458381e51912076c6388855191d0206040837d07160e1c6238c912cfa2faa040c17518e20424731814122ae00f404090ed042e03d497a81ca82a700a46484133a7ae324207cc04d160d03de0ac8393186903be7a88f530e463d32068d033206a1c8c81640c981ea078a053c01101ed022603b8073800601cc32d80371d1d01ce002800300e60334057850280e701cc51d80a680e709ec039805f036901ce13d8037000606fca8681c100e6004400480890f4e03e45e88bc70da60cac0758cba811309ec01b8003037e54340e092b7019a0024032808901de1b4c04280b3019202c413a8153033619f44f5936d0f2229fc068825c81df09ec01b800300220cac0758009197502260df81c1256e00dc13d80030022002432b80ef06564e7c07583a901121c52077c57704f600dc00181bf2a1a07040398133028a1b4c04280b103360324077876503b9032613d8009019232ec306824a83bb002454c41c184f606d60da81bf80122582066c1bf03520014001809300be07bc517813f00ce03320dfc077145e1eb409983d500122e042aa8682835300ec88285af2aad033624580010f2e0332072d0bd149e3d9a022c04501ca1ed20cfc0090f5a452a00cc0190c3e1f920b6c0090d0505ae3d881f127ae32441e983d5071e08ec61a4107820e1e4c1ea8c48820f0f5462540db81b620ac053854f009a041a0a7d37d0615041e5ae830a81b730041968c088193017c9ad9226814f01dc28d409380121a02046c51b009a023403b832d276902369ef804d03ca0dfc1968b0919262d640ec9309107e1fac0f28b59000202349b28c84811b013424594af277901de00481be80b74f7c1854057809a05aa004c00900ae10cc6dd405780ee28bc03b802f00b600143218003002218bc4d093a90c7600b41b680570192049c51c8003000a190c03b805b005e4ea41b686ab134200b402b880910b21e4c30a8169064e0f0c41c88cf0e5a19b437e86ff0a122c0c4318433250901de321843b07f6000c31f8009086636ec046807709ae024c4ea809f005e12ca049c08d000a00242198dbb0c7e135c0018615012602149cf91fd27522164404828503ba029a046d2b70006001400484331b7600bc1ea8077013e0232047c1d303b22d12046c4b310c101de31d80050012000c017805f0cf6027c03b842b086a036c90281b3253a218203bc05f0c7600bc43f4057811e2162004c00900be01da004c009013e015c01796d70872009203bc057005e5b5c12540578c7e00240018011005e196c046809f00be053c2eb878b0c86041c9ab84c30b1a)))) (q (q (ReplayFast.packedGroup 6 0x16f411b80ff0209044694e81a70eee278a066c437282a04fc0c6803b28220334113812504ee25cc000823703810336a0a803b28220014088867118e2033403b812a831b0e34730417f9c1628047ea416b8b2e0d04101416589361492036ce191dc601b47a84161829203320afc88d29fa1dbc22e4085806e0212094c0090d99033e003816a804b0024012400f801e033a086c00702c103de00387bc81db00244884079836e01e206fc00911b903660048534818b089c10540ab890e12c200fc18b03ca00b4003802901560cdc123824315fa386c81b8f531dca168c3498171003e25b413040ab80be17da051c5bd076e062404fc24d0245017e02f819b0135017e02f809b81b2024a047c3fd2329023627e827880bf017c00980af0129017e003801303ca00b40ef8165005206741ca809b0156024c11d805f03160a8419d80052cf6023406581d3291a1772046c10d04ae09a43598ee480e72b24267405d82be0b9c0478240809b001401780730d820134051800106fe002411f404d805e2bf40468afd0012006c3ca804d0c2a312c06f840500ba52bc62196bb11f21fac0f2837f26ca2d12026c0c50012001409485bd00021ad404f86c1001200bc026808d811a3f5a062c009000a17f42de40a383ca00b204fd3df005901ce1ea802c80c3595c1418b9a80af028c2318c4e805b03b4004805721e60b04030809f01da002402b90f32b7a032c016802f018a0634129802f030d00b604f80ed0012015c87980612b7a032c0628451005e00b43d981bf0b6201ca04fc06101da015c017809f04965b5c0bf81a10b6203da0d0c0090c9a561c51f417f81da015c017817f027e24fc0c6c0092d2905fe0178253013f03b402b800913c243cc01780c512aa03dc04f84b302b903de004802f00e5031600480612a420612030c433005e03b402b800905f6097432685b100e600140c3823c80af00a4076800900ae087cae582fb08b203140a68009043a015e07b805700120bec01480ed0846053202bc6330c8a00bc0d0824b26ae072c07680290876015c00482fb00c21cfc03981bb01ef00bc12981a080c300bc12585d701ee01849ab80090ef62e5c0bf9127056646fc1d140578c8a03b4004802f0e9e0d1418d869d05f6199c02b8b930319068600485f7034200bc00d800504c617841978fd2834300240ae40ed834200bc1b780ec834303b401781a1127e2a1c027838f271906863248637005e068401781a281db03b40d586490c961b04004802f030e21da0dfc02f049607fca2241ab801217dc0178005024654ec00d89cd04c5068e0ac893e82ef06640274159807a0662076c177001203b42fb800902b206160c4815d824600120acc00917b20bec9dc815c81db192401780ed0496087c15081e303f600b4ae581770c9600243d9802f0466099c1278185063d03b61138177001200bc325802d0f6605640ec93b903461e0cabd80ec834718dc004864b005a1ecc0bb815904f600bc22c8aa907ea099cb1141598c6e5b5c9ab80610bae073c0bf85e502b105fe33395b682ef002401781ef05f618dc324864b034205fc0df81ab117605dca50821904b60acc062836d042e098c0d141ab801219240178637037e068432582fb03de06aca4b836d09662e920d5c02f0c9218dc1b893b91e4e015420d845903561e020ffc02f0496084c9ab41ef80120b0413585f683b3002417d40bb817639c209dc2b90576005c6ca4125844e08a2088d0871cc20ba477f4025800e00f409f94390282009409d85cd00be455c088854b0332088406581ff03de049205dca790009023e0ec808e81530a9c05d80a884e33704567426f841a02fc2d495f714aa446205fc0bf1ff101ae6e28e55113a39c2015c02f074e0cec00191f3079e269c035802a809b0134280405b809a016a040c04d0101029e02680a680df0134037421984e20862134c04d10b1053e026814e84cf09c43ad423d809a08f2131c04d27690976138826e82d301340b4425b84e20d8a086c04d0219033e13880ce825701340954257809a4ea2128c04d06a5090602682c2847f013418940eb809a03aa11dc27112a504d60268134846b01344a0421784e224ca0f9c04d101107c61388a30818309c406041ef809a08d20f1c271163d077602687da832701340c941d384e225f20e7c27114f50736026882e839709c43fa41c5809a266a0e0c04d06f106fe13889b0836b013443041a5809a511a0d0c271147105fe13889b282d709c43f04163809a25ea0afc04d07c90566138895082af0134a864153809a2c0a0a6c04d273d04ce0269360825301349de412184e2228208ec2711129009e1388026821301345744107809a2bc207cc04d15dd03de138859281bf013457b40b1809a2c2a051c04d15f1023e0268ad881172e9c596851d173500ce019810b223a212c91683f3206502160268085016101ce02682aa8093072c530401580ee006a006c6710035000e0398015001a000c1ce815f11d1003600a87a7001a1ce40244003801a14cc03981a1002a00a400687a70006002421884370a5a02b404e911b000a4ce434180a52bbe022c18e880906f201bc2418b028117002446e805f004a21b4434882b138901ce04980090052000c00680050a5a10c4299850900e614d422b8503101201bc581838102b611ec67540738006) (ReplayFast.packedGroup 6 0x10b421b8073001e027403b8007000a00fc02180930b3215ecab990248127000c09e8afb018a027a039c5611772157a021c00308ae047403984d1027a062412687790abe048a007c00300b601dc21b802f0eba4dc4290800f027a105c17d824d0086493456481d4811f000c0068ee08113000c0ee407b85d2004a03bc003086e128c0028c7100ee290a02dc05b06da10dc00180052da6098a02dc18700b601ec040cfd305be40d203dc0030966094c5d1800500ef10e4038c6710021016e001800500b63b82037c4b3038d017e0328239038d004e009805e80c319c4002401380c23fec1308589127e3b940288227002657da036c00306a10186b56805e802700bc13d817112da0d2c009405fa06a24fc017805d8056004202dc43900af0034008402b80060034002400f805e1c6c13d828707420e7404e80ad001e1d4406a818b26620cec090802b03e233840c485b504de43b409e80f502820854192805c80570e8400787450e76297c1ce809d015a048419d830d00b60354143802f0e3609ec008802b00ad016e876915701e204e42a2822080af08342d491190bfe3b0c72e82d11ef500ae00780ad25e9003e007802b00ae163c1304057800601440c493df02b900ae007828707420e5c87680f501e204e40a08d1d0f7600ac0288003030900ae00185750392493402d400f80060a1c1d0839d015a02741cb827b0676048400782b500be01b48b2802b0286051c0f5894500ae10b47b3806080af02b4143839d0676003c15a83970056051c4a281eb02860274090806d22ca0c241d0805f04f6015c2249105000601862fb805d831259041904057800610dc02b402b80060e5c143839d013a02b4090800f00da459419d830907420ad402f802f005628a421b853300af1bbc0028f672afa0182028c0030bed00ae0018397050e0e7404e80ad0242003c036916507420cec15a805f005e00441b2831d0e3609ec2168431041a3d9c94c800518e2301402e8057173619bc1e08189123e20dc015805110221f9c2ff80b3052d01b619d802f14061d2c060405f805e066409c81f1018210840e6400f873a0a1c1d0827b00be548403690ed0272050400787bb0eca06e2036c9d10675017e19d8205249a05bc001813902821eec17d4059860a04ea02ac00305f501462d0912f07e500d6033803d03320504027401f8462124c1658fc08023007c70c8011027e3b8c008801f1c3200d402c9036806b40a401a80511ff100d600f8e19002200d424380c9204100d60368fd500be40dc01a85ad1dc60b147df82d7024e3fa201ac06d1faa017c81b8ee3006a004400f8e19007240cc5e483191ea24ff416b82c500aa09ec7f48fbf01aa245404195270a6d01b600f8e19027a004202fcee30022007c70c8059827a0b7c7ea401f802201640a0801f00ca38ec02c805f085a402c0028ee32066094c036827b119222743fb8f510f6e2b0c3c296d7200501b602c80f70021017e00880bf04f603da02cc01f00ca38ec0088059017e09ec012858a80b340a4008801f00ca38ec02c8253285e06f202cc011003e001421b902f0aa23b8c819802511921ff44488051206e1b9c24d84e480a350bc008401f803e3f5477182df031640da00fc011004a000c00f8ff91dc6521c42787ff0316286c81b85c312ea089c15883511ea10096003803d04f60b3c0f09632803f50e4008c0110421004e199809480233b8c73982e3045a3fa4004c0d50d81000e004800302c228ba001c00301320024001813d029200440028093282201c2001c011000a095c001826900ee004c088801f0d663f5a00fc00900ee001400880130222022402e81f304ae00dc09588330d56037c074890502fa05a2008c00900ee00dc03d8051011d002604996ad0012026c06e400980ee024c06e8009068e009426b80050316176c18e80030022004c00f814700b2017402f83ad050e02b41d385dd0bbe01b40f9826904ae1accb06406d812e074c0cb827d05e9017e03b84f501b9016606f8011000a1eb40008201088e03b4245816d046a3d9a004c0590cba01b402c80d901ba0024049805f0c4e062c001807700de25c4b6b885b085a10c420f819113e6081a037c05901b20024049805f000a0d9c049807701ba07cc00180810b9a062c0a581e7003e01bc397815300e204341d3858f031d01c6a5c81c080b328bc009800900be01dc04992a301ba189c02c8191034a0a1c8e68305032e0014001826903e601bc397891d02a501b63d6816c801300240cf80dd01fa024a004c05f01ba01dc04991cd060a065c31380050316000c0048295026e01b4517826880db01c40c9835680bf004c51780dd018e0d9418e800300ee020402f8ba1061e269202fc0030102031c049818b00122c8402f8437050203bc39180b880bf024c0c58b212caa000c004866b143605541dd83ef093e213c42487cd2256017c1d6827b050e01b43918cd319ae0a042188f848103312c64687a50101031e06e8093003e000c1bf8e0d0012031c7688fe91e86168c349405f80be0372088c257036a0cc40f940dd80061b0406e80ff807a05da06ec00301b90336b1b84171ce100ee7e28e0b02fe0334002803b282228045398014807710dc0d496d3085a00ec03d89130b79033621694151fae033400283f50af225fc09f94150076504421b81110126)) (q (ReplayFast.packedGroup 6 0x7413d804d0022006426b800302ce1f2c01386ab0056079427381c51b32022424a80210f1231cc635803b27ae4f0c61f402b8032009c033827b009a00743e580030022059c006802b092a129c04488b500f210c40cd8007029a05142f4402b8032135c04f80a30f1231bc4438c04804f01340139637000600440b3801d0f960ee42558061013d009e02683b9000601340088167003a1f2c255802700320b54891884510f6214402a84e9087e12bc17480d71d863b3476d87c12bfe107c76b40278bb609ec00c84d7001a0d9400181eb03ca02140288b87258a2f0a00ec03f117248e40074019800609ec0268011003200dc006805300560074013808702ce32ec163803d05c20ee406a8074803b007406781c4805709ec0068019006e055c02980030262050c2f48415004e00a40cd80450142000c006801904f600dc0ab80530262050c2f48027082a00a4022802b05fa07940198003001a09ec1ad8077092e16a2022c1310106243403e81008067003413d8019028604c4015803700a617a401380e3082a07940cd802902ea055c48b80b300ca0134008800307d2168410683f1109e212c3f1889f0216390c3608e6d1cde0c741b28e75013e1c8c169819504e6059472f80d312da0cd462a402b803200dc13d800d00a604c40a185e9004e038c20a819b02ea01340088003130e22d40b3849d00560ee4041859f09d61f2a015c27b009a261c0068019006e04c40a185e9082a066c45a80030022059c24e8053004e038c014817502ae062c01987cb0b6a046200cc04d0022025c00c818b005658da00cc019086e5b4c0394019812e09ec026800300220544956808d034a261cb2c83b90f9652e400c96370b3e08341f88845038a011402383ed06c217341218222808f004404f861907b2167c001822710fa07f41b09183180a07dca1982d504123b3443387f2808b09ec0268011000652e404f8619012e0544956800d011a06944c3965907721f2c00c96370b3e08341f8884507b207148db833722ba1f4c1a38803075a07446a382a306c20ed460281f72866011c1f68069016a194c1048ec31c861fcc12c868b0d1a1a3c02287b51db6039caff821b0f22012a00cc5db0032045407d4097812e000c13d800d04c202344b6915d2885025e006808d04f607140018d73031626ec02ec04d00b900360028097009a00440c5800d025d025e001858881075044007403d809a025a003c0990139000e0038003009a09ec0fc9632800709ec0868417000e1ef401e81630266020c29b858b025232ec09a848f0006079c1dc87cb0dd6127c639409780220086010861f0035022676d827f1f1101d66e98ecc80e710b4007809700a900ee16382d905ba3b4406a8ecc8043029c6258021065a324a010c0a7189601cc64681e516b602c400d8473107e1fac04480a7189602c400d8473107a235c41f883500e632340f28b5b004249843ac807518d2302ca578457190e104463a815b0a2613da010cc93003617840538c4b016211cc41d881d016e1e8c0398c8d03ca2d6c1bf803b004231fa01dc4e725ca1e5c7e7806502061b9c01d83c52bee0bba010c02118e902de00280a7189602c400d831d08e620fc3f58073191a07945ad8089811252bc000822f190d029e00d80b7174e029c1668c930bc21b040fa40b780e64b1464640a780e60f5464640a3a49a0152039cc9300e62c3c05c40739926307c1918c1f192602c400d846303b601cc2f08b0f02bd01ce64986d100361e8405884630a9e2e9c05f8c0b00e6312c02a80a3249a032c10781e90672029c67288a711ca2bf437940a789ae0bcc8bc80a7179501ce05f8c0b19261b4405881db0a9e01cc41d8823018206b405b830309da31a2060c0b10036118c3d0893c817f324c587801b110e02c205cc0b10036118c6498ce5115e2104451881103b602fc8b0815f1896176c2f08ba706664da460580b501720a6205fcc93065e0c74058801b08c6324c67288a911ae228c4088ba7018202d414c80bf02590306605936901b502fe2ed80b9840a092a04ec0b9009a00440568005013a29cc3388ee11fee57dc16e80cd025d02e60568252809b00b49ef804c815b00bc0088005003619c4770814101760b8c7f389bb0012290a055c22700a10106a1780412472016a001c00306e9006e001801a8147000c0a7409f800631c204ec0031745026e0018bea8133000c06240978006038204ac0030225024e0018cd4811f000c362407780060f2a039c0030711010e00187b2804b01dc0178025007a001c0a0818b22ae04f4876819901ea023c97a8d1305ee0c9402181ed07760fbc0398845109e21ec3ff88c914c9023ea17800721da03d44c88077005e0504001801b064a10f4002844d088901de001802f004a001c0a0818b086e10c412f8d1322ae04f4002801105ee006c047800d02f21a4c7fb8f4f15f601ce77090012bee089c0c482ff199a02ac80f4057805e344c0c493fd1c1e1a4c7a240439fee3b4c70788131fd90036001800c801f000c02d800f000a10b421b81490282010c7389035205a12a400080a28087000c002805b005e015a007c00300b600bc2168437000a01dc0128043012601cc00781128127000c17d93df0111010e0018011001a0342007c09d00ee10b401f800f01ea505c11b80270af2100c8ed400f80b6) (q (ReplayFast.packedGroup 6 0xc0008005002e0ce40038009006e003a003c003000200143ea87ab003a005c3598027000d002e359800b004a0032005c71b0d66004c2c18022800b006c00584630009002e00080148013000c19c801f0faa1de401a8905001e214c3768022800f1b04009400380064f7c0f280088007000c003400980720dfc0044007800200b400f40038002000c18e84d7006600c2001c02709ae000c00580068073002c1d6403780160942019c00b012900c600587de805f002c59a402d80161c62015c00b084900860058108803b002c08340198016265200bc00b01f100565f4800b801600460288016801700440c58011003a00849ef802d0032089c0528015027a286c005401581fe0062008c02127be00b40088015004500863608afd0019006600b818b002e089c49f82470486007400c802100262d7c5508b40802f0174011400b8042005c546800a8007000c40c402380063b82010c0031da5007e0018edc8033000c72140178006375a007c0031d9d00360018ee48017000c759400980063b42003c001012a151a001c0090006001c01b800b096606cca63804e8017000400580092bee0062005c00900820024003803a8013002c0018025001e001c01b802304720144004400b801e00340c58007006e002c08b82390301003e00e8017004a003a00bc01d0002001c52d401580c20052001c2270002000c00e80172bee007c1658542803f001c82282d72075005e01b800304a600741248227055a005a00cc0071f6a0b147e240178002001c0d781050032009c9fe95050d0d000e00e8003004a089c007c001000e57dc22040038006002e0038261031626ea004c007007d000e00180070012009400f40098006001c0614003806e00041138007000600240128063004a000400388c90ffa2134a6784408013000c0008227002d000e2ed8003004a003a001c02f0012000c0024009885a0a1c2ed802f00120b4405d801a801300041138007006e00840058dc71c3e0024018816a8043001c0088f7b1f6e08ac0024017806e02a4a3b87fd109a001c2d494cf06d1003600382608017001c01b8dce8013001c01b80211b95001e00e803700120004019802f001a00940c58007044e06243e4918905c60f8a003c00100562db40158033005e00340c58d13004a002c004800700b2005a015c009001600cc017800d031600dc55d9155004a344c01b80a90002080c3fe884d00560b8c7388dc5299e3992015c00106022982006c0090019002e004800b031600360ac8588801700cc01780110b460024006800b02b2005e0008037002e0b8c0354017800200dc70686931e85003600680330012005c0c58713000200dc01582e51ff62c849fe402b800200dc0c14017801a00cc01780110b460004004801701e600940eb80390055005e000800d0066002401b858900ae51f400b949880730b9401b8aaf27fa010a015c0371c1a37c49fe803c801b00cc00480390016056401b802b0499002e3ba8305017a4e8c00680f30332002c138402b83160cdc01540439c661a4c7b64039808600cc01c809329c5010e0198039004a009c0008227001200dc12687751596012201cc001044e00249fe803905c6399201cc00114b900ce004803700662a1c34e831500fd00ce0048001012200dc01c815109ae019c019403d8d263d8201cc037067a3984171811a80130564004893f000200dc48f8b4100f657dc0bd822700da00e403d918280732d0401bc045008650bc0218045019200940138039007a000401b8049102e0b2c7d840398072011602294150085011600080372bee00f473282e31fb1010e021803d027a2a1a021c03d0b1100fe5999034807b0074021803d027a00fc2d44043807a052409e804d000200dc008820d0b46080c3fe884d0012083448f94b907e100f60218027007a000401b804f019246b419293fd178a1c42021c03b007b00f401cc039033100fe00080372bed00f6004893e8077296416282dd1cbd00de11380ab12dd00d60f48b87004e4572019c4dd004e0b6a015c73122aa0032013c13f006a05042598253004e0004015942f15622e6c01993df03ca022a019c00116da2e8428c80af165900ae0008033006a050402d8027096611fc01595f71582383c374805e806700ac01a81411d9e00cc77286e900dd00ce01a81410966094c0138edf1bae00aca178ed3299e2e6c422848d0f6e3b6c07a89bf1b320ffc76a402b827e00d40008ee1028212cc040942f2bee3fda013c13f006a02b42598437013900861688e20803314fc1648556801b1f3c4148224800f09941474003800201c404d4001800201540108001004e021c00c800d06ca000c13d802b01964df4333839f08b2047c2c68191038a03ac01b82a10066001c27f4037823e064407582fd098612844a794a70c360d2c1a191270086093c0e18244806709542bb826d054205cc30d8253011e2e345978bad210a2eaa015c27b001a009c001948d284215dc2c3834b0d860982010c001004e007400c800d000609ec01090bd1ece06c4003800b283a00aa010c001004e007400c800304f6019c0038929004212f4015c29f00a9008613d8d99021e0712003c001004e007400c800d086206c401b80068003007413d804d00220064006800303ca139c0e2800101ca36644948751004100060008004804f) (ReplayFast.packedGroup 1 0x1100024b140014001800a000400d8019002e001c01585e1065e0024005801d005200bc43c80208013000400280070056005c197800e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34395 : (runProg 6 (evenMask 217) (s34395,get4 s34395 0) p34395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R Z7536 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u26 Z875 26),Z4456,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1808,(R (R Z5454 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6784,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3710,Z7683,(R Z218 u6 6)⟩,⟨Z1085,Z4638,Z1085,Z1085⟩,⟨(R Z2134 u106 106),(R (R Z5779 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7106,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1364,(R (R Z4862 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2343,Z6163,Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R Z7237 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z697 u6 6),Z4202,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1514,Z5236,Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R (R Z7555 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z966,Z4494,Z966,Z966⟩,⟨(R u102 Z1900 102),(R (R Z5636 u106 106) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2771,(R Z6811 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u70 Z285 70),Z3756,Z7725,(R u70 Z285 70)⟩,⟨Z1174,(R Z4670 u106 106),Z1174,Z1174⟩,⟨Z2151,Z5827,Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R Z7157 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4000,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1396 26),Z4897,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2372 u38 38),Z6307,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3189,(R (R Z7277 u82 82) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z727 15),Z4256,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,(R (R Z5273 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u49 Z2547 49),Z6615,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z7442,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7575,(R u65 Z70 65)⟩,⟨Z1004,Z4534,Z1004,Z1004⟩,⟨Z1978,(R (R Z5711 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2794,Z6882,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R Z7781 u104 104),(R u79 Z335 79)⟩,⟨Z1287,Z4712,Z1287,Z1287⟩,⟨Z2219,(R Z5869 u124 124),Z2219,Z2219⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z7187 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4042 u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1464,(R (R Z5128 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6382 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R (R Z7308 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z748 79),Z4296,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),Z5341,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z6706,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,(R (R Z7500 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7638,(R u65 Z130 65)⟩,⟨Z1046,(R (R Z4574 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2040,(R (R Z5763 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R (R Z7083 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3854,Z7846,(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),(R Z4777 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2263 u36 36),(R Z6103 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3063 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4160,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R Z5174 u106 106),Z1497,Z1497⟩,⟨(R Z2502 u104 104),Z6434,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3232 63),Z7343,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4352,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5374 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R Z6756 u82 82),Z2665,Z2665⟩,⟨Z3417,(R (R Z7516 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R (R Z7541 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z924,(R Z4464 u124 124),Z924,Z924⟩,⟨(R Z1813 u100 100),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3719,Z7687,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1111,Z4648,Z1111,Z1111⟩,⟨Z2139,(R (R Z5783 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2912,Z7113,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z478 26),Z3886,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1371,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1371,Z1371⟩,⟨Z2348,(R Z6194 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R Z7244 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4210,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u26 Z1518 26),(R Z5245 u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2535 113),Z6563,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7559 u24 24) u88 88),Z35⟩,⟨Z972,Z4502,Z972,Z972⟩,⟨Z1923,Z5658,Z1923,Z1923⟩,⟨(R Z2778 u38 38),Z6826,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3761,Z7737,(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1180 u88 88),Z4682,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,(R Z5838 u106 106),Z2155,Z2155⟩,⟨Z2961,Z7163,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4010 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,Z5060,Z1403,Z1403⟩,⟨Z2377,Z6339,Z2377,Z2377⟩,⟨Z3197,(R Z7283 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),Z4268,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1550,(R Z5285 u106 106),Z1550,Z1550⟩,⟨(R u49 Z2551 49),(R Z6649 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),(R Z7472 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7583,(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4542,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2002,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2002,Z2002⟩,⟨(R u102 Z2798 102),(R Z7043 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R Z7802 u104 104),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),(R Z4722 u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2230,(R (R Z5974 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3018,(R (R Z7195 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z611 76),Z4124,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1471,Z5144,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6387 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z752 79),Z4304,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),Z5352,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z6738,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,(R (R Z7504 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3684,Z7647,(R (R Z163 u12 12) u36 36)⟩,⟨Z1057,(R (R (R Z4582 u36 36) u100 100) u124 124),Z1057,Z1057⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5767 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2855,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1308 26),(R Z4792 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z6115 u24 24) u88 88),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3086,(R Z7216 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4168,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,Z5196,Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z6450,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z7352,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4424,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,(R (R Z5378 u36 36) u100 100),Z1712,Z1712⟩,⟨(R Z2673 u36 36),(R Z6761 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3455,(R (R Z7520 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z950,(R (R Z4474 u36 36) u100 100),Z950,Z950⟩,⟨Z1871,(R Z5606 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3730,Z7703,(R u65 Z238 65)⟩,⟨Z1129,(R Z4654 u106 106),Z1129,Z1129⟩,⟨Z2143,(R (R Z5787 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u49 Z2921 49),Z7123,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3954,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1382,(R Z4884 u106 106),Z1382,Z1382⟩,⟨Z2354,(R Z6215 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3163 127),(R Z7252 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4226 u106 106),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1529,(R Z5261 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2539 113),(R Z6574 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3264,(R (R Z7409 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R (R Z7563 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z979,Z4510,Z979,Z979⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2783,Z6842,Z2783,Z2783⟩⟩,⟨⟨(R u70 Z294 70),Z3765,Z7754,(R u70 Z294 70)⟩,⟨Z1273,Z4692,Z1273,Z1273⟩,⟨Z2191,(R Z5849 u106 106),Z2191,Z2191⟩,⟨Z2977,Z7171,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z599 76),(R Z4022 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1412,(R Z5071 u124 124),Z1412,Z1412⟩,⟨Z2384,(R (R Z6359 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3201,(R Z7292 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4276 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5296 u106 106) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z6667,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3300 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7607,(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),Z4552,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2022,(R Z5735 u106 106),Z2022,Z2022⟩,⟨(R u63 Z2814 63),(R Z7050 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3826,(R Z7822 u104 104),(R (R Z374 u6 6) u24 24)⟩,⟨(R u26 Z1296 26),(R Z4730 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2238,Z5994,Z2238,Z2238⟩,⟨(R u63 Z3025 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4140,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1481,(R (R Z5151 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2465,(R (R Z6395 u24 24) u88 88),Z2465,Z2465⟩,⟨Z3222,(R (R Z7318 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z758,Z4312,Z758,Z758⟩,⟨Z1655,Z5359,Z1655,Z1655⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R (R Z7508 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3690,(R Z7672 u104 104),(R u76 Z172 76)⟩,⟨Z1070,(R Z4622 u106 106),Z1070,Z1070⟩,⟨Z2107,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2107,Z2107⟩,⟨Z2871,(R (R Z7092 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z4798,Z1341,Z1341⟩,⟨Z2304,Z6123,Z2304,Z2304⟩,⟨Z3093,(R Z7224 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4176,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1506 26),(R Z5201 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),Z6494,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),(R Z7380 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4438,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1736 u36 36),Z5394,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2695 u124 124),Z6768,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3464,(R (R Z7525 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z961,(R Z4486 u106 106),Z961,Z961⟩,⟨(R Z1894 u38 38),(R (R Z5613 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2757,(R (R Z6804 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3739,Z7718,(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1154 u24 24),(R Z4662 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2147,(R Z5820 u106 106),Z2147,Z2147⟩,⟨(R u113 Z2943 113),Z7133,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3978,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R Z4888 u106 106),Z1392,Z1392⟩,⟨Z2361,(R (R Z6238 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3175,(R Z7263 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z715 70),Z4238,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1536,(R (R Z5269 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6598,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z7429,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7567,(R u65 Z63 65)⟩,⟨Z986,Z4522,Z986,Z986⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5671 u36 36) u100 100),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2790,(R Z6866 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7762,(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z4700,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,(R Z5855 u124 124),Z2212,Z2212⟩,⟨(R u26 Z2984 26),(R Z7177 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z603 76),Z4030,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1437 76),Z5084,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u102 Z2394 102),(R (R Z6371 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3209,Z7299,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),(R Z4288 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5310 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6683,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7626,(R u65 Z126 65)⟩,⟨Z1026,(R (R (R Z4564 u36 36) u100 100) u106 106),Z1026,Z1026⟩,⟨(R Z2028 u104 104),Z5749,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),Z7062,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3830,Z7836,(R Z378 u24 24)⟩,⟨(R u26 Z1300 26),Z4764,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2243,Z6015,Z2243,Z2243⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4148,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1491,Z1491⟩,⟨Z2478,Z6406,Z2478,Z2478⟩,⟨Z3226,Z7332,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4332 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6752 u82 82),Z2645,Z2645⟩,⟨Z3399,(R (R Z7512 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3696,Z7678,(R u76 Z184 76)⟩,⟨Z1075,Z4630,Z1075,Z1075⟩,⟨Z2125,(R (R Z5775 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2886,Z7097,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R Z4852 u106 106),Z1357,Z1357⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨Z3097,(R (R Z7231 u82 82) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z693 u6 6),(R Z4184 u124 124),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1510,Z5205,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6522,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z7396,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4448,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),Z5407,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6778,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3489,(R (R Z7529 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R Z7537 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z887,Z4458,Z887,Z887⟩,⟨Z1809,(R Z5457 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6785,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3715,Z7684,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1094,Z4640,Z1094,Z1094⟩,⟨Z2135,(R (R Z5780 u36 36) u100 100),Z2135,Z2135⟩,⟨(R (R Z2909 u88 88) u104 104),Z7108,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1366,(R (R Z4863 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2344,Z6166,Z2344,Z2344⟩,⟨(R u63 Z3139 63),(R Z7238 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4204,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1515,(R (R Z5237 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2532 113),Z6551,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7556 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z967,Z4496,Z967,Z967⟩,⟨(R u102 Z1901 102),(R Z5652 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2774 u38 38),Z6813,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3758,Z7726,(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1176 u88 88),(R Z4672 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2152,(R Z5833 u124 124),Z2152,Z2152⟩,⟨(R u113 Z2955 113),Z7158,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4002,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1398 26),(R Z4899 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2373 u38 38),Z6314,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3194,(R Z7278 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),Z4262,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1547 u90 90),(R (R Z5274 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2548 49),Z6619,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z7443,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7577,Z88⟩,⟨Z1005,Z4536,Z1005,Z1005⟩,⟨Z1980,(R (R Z5712 u36 36) u100 100),Z1980,Z1980⟩,⟨(R u102 Z2795 102),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3800,Z7783,(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),(R Z4716 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2223,(R Z5962 u82 82),Z2223,Z2223⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z608 76),Z4046,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6383 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R (R Z7309 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z749 79),Z4298,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R (R Z5342 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6731 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R (R Z7501 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3668,Z7640,Z139⟩,⟨Z1048,(R (R Z4576 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2050,(R (R Z5764 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3858,Z7847,Z406⟩,⟨(R u26 Z1305 26),(R Z4782 u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6107,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3068 u124 124),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4162 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5176 u106 106) u124 124),Z1499,Z1499⟩,⟨Z2503,Z6438,Z2503,Z2503⟩,⟨(R u63 Z3233 63),(R Z7346 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4356,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z6757 u82 82) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3420,(R (R Z7517 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R (R Z7544 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z941,Z4466,Z941,Z941⟩,⟨(R Z1814 u100 100),(R (R Z5472 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z7691,(R u65 Z232 65)⟩,⟨(R u70 Z1112 70),(R Z4649 u106 106),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2140,(R (R (R Z5784 u36 36) u100 100) u124 124),Z2140,Z2140⟩,⟨(R u49 Z2914 49),Z7114,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3895,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1375,(R (R Z4867 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2349,(R Z6195 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3153 127),(R Z7245 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R (R Z4214 u36 36) u100 100),Z707,Z707⟩,⟨(R u26 Z1519 26),(R (R Z5248 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2536 113),Z6566,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R Z7560 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z973,Z4504,Z973,Z973⟩,⟨(R u102 Z1956 102),Z5659,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2779 u38 38),Z6834,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3762,Z7740,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1181,Z4684,Z1181,Z1181⟩,⟨Z2156,(R Z5839 u106 106),Z2156,Z2156⟩,⟨Z2965,Z7165,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4012 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1405 26),Z5062,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2378,(R (R Z6350 u24 24) u88 88),Z2378,Z2378⟩,⟨Z3198,(R Z7286 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z734 15),Z4270,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1551 u90 90),(R Z5293 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2568 113),(R Z6650 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),Z7479,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7584,(R u1 Z102 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4544,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,(R (R Z5716 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u102 Z2799 102),(R (R Z7046 u82 82) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,Z7807,(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),(R Z4724 u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2231,Z5978,Z2231,Z2231⟩,⟨(R u63 Z3019 63),(R Z7200 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4126,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1478,Z5147,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6390 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R (R Z7315 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z754 79),(R Z4306 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,(R (R Z5353 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u113 Z2623 113),(R Z6741 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3686,Z7651,(R Z164 u36 36)⟩,⟨Z1063,(R (R (R Z4584 u36 36) u100 100) u124 124),Z1063,Z1063⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5768 u36 36) u100 100) u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2859,(R (R Z7089 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3864,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1310 26),Z4795,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3087,(R Z7217 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4170,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z5197,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6454,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z7356,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4426,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5379 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2680,(R Z6763 u82 82),Z2680,Z2680⟩,⟨Z3456,(R (R Z7521 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z951,(R (R Z4476 u36 36) u100 100),Z951,Z951⟩,⟨Z1886,Z5607,Z1886,Z1886⟩,⟨Z2750,(R (R Z6801 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7707,(R u65 Z239 65)⟩,⟨Z1141,(R Z4656 u106 106),Z1141,Z1141⟩,⟨Z2144,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2144,Z2144⟩,⟨(R u49 Z2926 49),Z7127,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,⟨Z1388,(R Z4885 u106 106),Z1388,Z1388⟩,⟨Z2355,(R Z6219 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R Z7254 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4228 u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1530,Z5264,Z1530,Z1530⟩,⟨(R u113 Z2540 113),Z6587,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7564 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R Z5668 u36 36) u100 100),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2787 102),Z6847,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3769,Z7755,Z300⟩,⟨Z1274,Z4694,Z1274,Z1274⟩,⟨Z2197,(R (R Z5850 u106 106) u124 124),Z2197,Z2197⟩,⟨(R u26 Z2978 26),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4024 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1425,Z5072,Z1425,Z1425⟩,⟨(R u102 Z2388 102),(R (R Z6362 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3202,(R (R Z7293 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z741 15),Z4282,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5297 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6669,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3316 u124 124),(R (R Z7490 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7617 u104 104),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4558 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),(R (R Z5736 u106 106) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),(R Z7052 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z375 u6 6),Z3827,(R Z7826 u104 104),(R Z375 u6 6)⟩,⟨(R u26 Z1297 26),(R Z4732 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨(R u63 Z3030 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4142,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1482,(R (R Z5152 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2475,(R (R Z6398 u24 24) u88 88),Z2475,Z2475⟩,⟨Z3223,(R (R Z7319 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z760 15),Z4320,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),Z5362,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6748 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R (R Z7509 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3691,Z7673,(R u76 Z175 76)⟩,⟨Z1071,(R Z4624 u106 106),Z1071,Z1071⟩,⟨Z2108,(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),Z2108,Z2108⟩,⟨(R Z2881 u24 24),(R (R Z7093 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z4828 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2312,Z6126,Z2312,Z2312⟩,⟨Z3094,(R Z7226 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z669,Z4178,Z669,Z669⟩,⟨(R u26 Z1507 26),Z5202,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),(R Z7381 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z811,Z4440,Z811,Z811⟩,⟨(R Z1737 u38 38),(R Z5399 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6772 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3465,(R (R Z7526 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z7552 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z963,(R Z4488 u106 106),Z963,Z963⟩,⟨(R Z1896 u38 38),(R (R Z5614 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2762,(R (R Z6805 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3741,Z7722,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1167,(R Z4664 u106 106),Z1167,Z1167⟩,⟨Z2148,(R (R Z5821 u106 106) u124 124),Z2148,Z2148⟩,⟨(R u113 Z2946 113),Z7136,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3982,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,Z4890,Z1393,Z1393⟩,⟨Z2364,(R (R Z6294 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3177,(R Z7270 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z717 70),Z4244,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1540,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1540,Z1540⟩,⟨(R u49 Z2544 49),(R Z6602 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7430,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7568,(R u65 Z65 65)⟩,⟨Z990,Z4524,Z990,Z990⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5700 u124 124),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u102 Z2791 102),(R Z6867 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3787,Z7765,(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),Z4706,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2214,Z5856,Z2214,Z2214⟩,⟨Z2986,(R (R Z7181 u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z604 76),Z4032,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5087,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2397 u106 106),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3210,(R Z7300 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z745 79),Z4290,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5312 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6691,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,(R (R Z7496 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7629,(R u65 Z127 65)⟩,⟨Z1027,(R (R Z4566 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2029,(R Z5752 u124 124),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z7067,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3831,Z7839,(R (R Z379 u6 6) u24 24)⟩,⟨(R u26 Z1301 26),Z4767,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2245,Z6022,Z2245,Z2245⟩,⟨(R u127 Z3057 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4150 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R Z5156 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2479,Z6410,Z2479,Z2479⟩,⟨Z3227,(R Z7336 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z767 15),Z4340,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6753 u82 82),Z2647,Z2647⟩,⟨Z3405,(R (R Z7513 u24 24) u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3697,Z7679,(R Z190 u100 100)⟩,⟨Z1076,Z4632,Z1076,Z1076⟩,⟨(R Z2130 u106 106),(R (R Z5776 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2896,(R Z7100 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,Z4855,Z1361,Z1361⟩,⟨Z2328,Z6155,Z2328,Z2328⟩,⟨Z3124,(R Z7233 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z694,Z4186,Z694,Z694⟩,⟨(R u26 Z1511 26),(R Z5206 u124 124),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2528 113),Z6526,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4450,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),Z5411,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R (R Z6779 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3491,(R (R Z7530 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R (R Z7538 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z917,Z4460,Z917,Z917⟩,⟨Z1810,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R Z6786 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3716,Z7685,(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4644 u124 124),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2137,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2137,Z2137⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7111 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z465 26),Z3884,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1369,(R (R Z4864 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2345,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4206,Z703,Z703⟩,⟨Z1516,(R Z5240 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z7557 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z969,Z4498,Z969,Z969⟩,⟨(R u102 Z1905 102),(R (R Z5653 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2776 u38 38),Z6816,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u70 Z287 70),Z3759,Z7729,(R u70 Z287 70)⟩,⟨(R Z1177 u88 88),Z4676,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,Z5834,Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z7159,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4004,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,Z4900,Z1399,Z1399⟩,⟨(R Z2374 u38 38),Z6319,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3195,(R Z7279 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),Z4264,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1548 u90 90),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2549 49),Z6623,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),Z7459,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7578,(R u1 Z90 1)⟩,⟨Z1006,Z4538,Z1006,Z1006⟩,⟨Z1989,(R (R Z5713 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u102 Z2796 102),(R Z7040 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,Z7786,(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),Z4718,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2224,(R Z5963 u82 82),Z2224,Z2224⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7191 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z609 76),Z4048,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1469,(R (R Z5138 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6384 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R (R Z7310 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z750 79),Z4300,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R Z5345 u106 106),Z1629,Z1629⟩,⟨Z2619,(R (R Z6734 u24 24) u88 88),Z2619,Z2619⟩,⟨Z3327,(R (R Z7502 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7642,Z141⟩,⟨Z1051,(R (R Z4578 u36 36) u100 100),Z1051,Z1051⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5765 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,Z7848,(R u1 Z408 1)⟩,⟨(R u26 Z1306 26),Z4786,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6111,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3080,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z647 79),(R Z4164 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z5189,Z1500,Z1500⟩,⟨(R Z2504 u104 104),Z6442,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),Z7349,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4360,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5376 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),(R Z6759 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3451,(R (R Z7518 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R (R Z7545 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z948,Z4468,Z948,Z948⟩,⟨(R Z1815 u100 100),(R (R Z5598 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,Z7692,(R u65 Z233 65)⟩,⟨(R u70 Z1122 70),(R Z4650 u106 106),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2141,(R (R Z5785 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u49 Z2917 49),Z7115,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3931,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1376,(R Z4876 u106 106),Z1376,Z1376⟩,⟨Z2351,(R Z6203 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R Z7247 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4216 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1520,(R Z5251 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6570,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R (R Z7561 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z974,(R Z4506 u124 124),Z974,Z974⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5662,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2781,Z6836,Z2781,Z2781⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3763,Z7747,(R u102 (R u70 Z292 70) 102)⟩,⟨(R u26 Z1236 26),(R Z4688 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2159,(R Z5840 u106 106),Z2159,Z2159⟩,⟨Z2971,Z7166,Z2971,Z2971⟩⟩,⟨⟨(R u76 Z594 76),Z4018,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1407 26),(R (R Z5063 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2382 102),(R (R Z6354 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3199,(R Z7290 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),Z4272,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1552 u90 90),(R Z5294 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2569 113),Z6655,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z7482,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7587,(R u1 Z103 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4546 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,(R Z5733 u106 106),Z2016,Z2016⟩,⟨Z2801,(R Z7047 u82 82),Z2801,Z2801⟩⟩,⟨⟨Z349,Z3817,Z7808,Z349⟩,⟨(R u26 Z1294 26),Z4726,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R u63 Z3023 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4128,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1479,(R (R Z5149 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6391 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R (R Z7316 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z755 79),(R Z4308 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),(R Z5356 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2624 113),Z6742,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R (R Z7506 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3688,Z7662,(R (R Z165 u12 12) u36 36)⟩,⟨Z1064,(R (R Z4586 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2084,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2084,Z2084⟩,⟨Z2860,(R (R Z7090 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,⟨(R u26 Z1311 26),Z4796,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2300,Z6119,Z2300,Z2300⟩,⟨Z3091,(R (R Z7220 u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),Z4172,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R (R Z5198 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6471,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3240 63),Z7361,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4430 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5380 u36 36) u100 100) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2686,(R (R Z6765 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3458,(R (R Z7522 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z952,Z4482,Z952,Z952⟩,⟨(R Z1892 u38 38),(R (R Z5609 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,(R (R Z6802 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u70 Z275 70),Z3735,Z7710,(R u70 Z275 70)⟩,⟨Z1142,(R Z4660 u106 106),Z1142,Z1142⟩,⟨Z2145,(R Z5817 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z7131,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3959,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,(R Z4886 u106 106),Z1389,Z1389⟩,⟨Z2358,(R Z6223 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3165 127),(R Z7255 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4234,Z713,Z713⟩,⟨Z1534,(R Z5266 u124 124),Z1534,Z1534⟩,⟨Z2541,Z6594,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z7412,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7565 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z984,(R (R Z4514 u36 36) u100 100),Z984,Z984⟩,⟨(R u102 Z1967 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2788,Z6854,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z7758,(R u15 Z308 15)⟩,⟨Z1277,Z4696,Z1277,Z1277⟩,⟨Z2198,(R Z5851 u106 106),Z2198,Z2198⟩,⟨(R u26 Z2981 26),(R Z7175 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z601 76),Z4026,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1426 76),(R (R Z5078 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2389 102),(R (R Z6363 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3203,Z7296,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),Z4284,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5307,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6675,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R (R Z7491 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7618,(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4560 u36 36) u100 100),Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z5737 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7054 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3828,(R Z7828 u104 104),(R (R Z376 u6 6) u24 24)⟩,⟨(R u26 Z1298 26),Z4757,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2241,Z5999,Z2241,Z2241⟩,⟨(R u63 Z3031 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4144,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1483,(R (R Z5153 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2476,(R (R Z6399 u24 24) u88 88),Z2476,Z2476⟩,⟨Z3224,Z7321,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z761 15),Z4324,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R (R Z5363 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6749 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R (R Z7510 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3692,Z7674,(R u76 Z178 76)⟩,⟨Z1072,Z4626,Z1072,Z1072⟩,⟨Z2121,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2121,Z2121⟩,⟨(R Z2883 u24 24),(R (R Z7094 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4839 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2318,Z6131,Z2318,Z2318⟩,⟨Z3095,(R Z7227 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨Z1508,Z5203,Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z6514,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z7387,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4442 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5400 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6776,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3467,(R (R Z7527 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R (R Z7553 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z964,Z4490,Z964,Z964⟩,⟨Z1897,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1897,Z1897⟩,⟨Z2764,Z6808,Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3745,Z7723,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1168,(R (R Z4666 u106 106) u124 124),Z1168,Z1168⟩,⟨Z2149,Z5824,Z2149,Z2149⟩,⟨(R u113 Z2947 113),Z7144,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3986,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z4892 u124 124),Z1394,Z1394⟩,⟨Z2367,(R (R Z6295 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3183,(R (R Z7275 u82 82) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z720,Z4250,Z720,Z720⟩,⟨Z1541,(R (R Z5271 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),(R Z7437 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3617,(R Z7571 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z992 u24 24),(R Z4526 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5709 u36 36) u100 100),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2792,Z6873,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z331 79),Z3791,Z7766,(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),Z4708,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7185 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4034,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1447,(R (R Z5117 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2401,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2401,Z2401⟩,⟨Z3212,Z7305,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z746 79),Z4292,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5317 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6695,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3322,(R (R Z7498 u24 24) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z7631,(R u65 Z128 65)⟩,⟨Z1037,(R (R Z4568 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2038,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2038,Z2038⟩,⟨(R u127 Z2841 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3832,Z7844,(R u70 Z380 70)⟩,⟨(R u26 Z1302 26),Z4768,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2248,Z6023,Z2248,Z2248⟩,⟨(R u127 Z3061 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4152 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1495,Z5171,Z1495,Z1495⟩,⟨Z2493,Z6411,Z2493,Z2493⟩,⟨Z3228,Z7340,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z768 15),(R Z4344 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,(R Z6754 u82 82),Z2652,Z2652⟩,⟨Z3408,(R (R Z7514 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z194,Z3701,Z7680,Z194⟩,⟨Z1081,Z4634,Z1081,Z1081⟩,⟨(R Z2131 u106 106),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2906 u104 104),Z7102,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1362,(R (R Z4860 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2339,Z6159,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z7234 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4188,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u26 Z1512 26),Z5207,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2529 113),Z6535,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4452,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5412,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6781,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u1 Z12 1)⟩,⟨Z922,(R Z4462 u124 124),Z922,Z922⟩,⟨(R Z1812 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),Z6789,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3718,Z7686,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1110 70),Z4646,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2138,(R (R Z5782 u36 36) u100 100),Z2138,Z2138⟩,⟨(R (R Z2911 u88 88) u104 104),Z7112,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z476 26),Z3885,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1370,(R (R Z4865 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2347,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z7243 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4208,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u26 Z1517 26),Z5243,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2534 113),Z6559,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R (R Z7558 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z970,Z4500,Z970,Z970⟩,⟨Z1911,(R Z5656 u106 106),Z1911,Z1911⟩,⟨(R Z2777 u38 38),Z6818,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3760,Z7731,(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1179 u88 88),Z4680,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,(R Z5837 u124 124),Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z7162,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4006,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,Z5057,Z1401,Z1401⟩,⟨(R u102 Z2376 102),Z6335,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3196,(R Z7282 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),Z4266,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),(R (R Z5276 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6638 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z7466,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7581 u104 104),(R u1 Z91 1)⟩,⟨Z1016,Z4540,Z1016,Z1016⟩,⟨Z2001,(R (R Z5714 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2797,(R Z7042 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z343 79),Z3811,Z7793,(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),Z4720,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2229,Z5970,Z2229,Z2229⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7194 u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z610 76),Z4122,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1470,(R Z5141 u106 106),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6386 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,(R (R Z7311 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z751 79),Z4302,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z5350 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R (R Z7503 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z147,Z3682,Z7646,Z147⟩,⟨Z1052,(R (R Z4580 u36 36) u100 100),Z1052,Z1052⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5766 u36 36) u100 100) u124 124),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,Z7852,(R u1 Z411 1)⟩,⟨(R u26 Z1307 26),(R (R Z4789 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u76 Z2275 76),(R (R Z6114 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3085,(R Z7215 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4166,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1501 26),Z5195,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2505 u104 104),Z6446,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3237 63),Z7350,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4422,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5377 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6760 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3452,(R (R Z7519 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z949,Z4470,Z949,Z949⟩,⟨Z1817,(R Z5601 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3729,Z7696,(R u65 Z237 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4652 u106 106),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2142,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2142,Z2142⟩,⟨(R u49 Z2920 49),Z7117,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3951,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1381,(R Z4883 u106 106),Z1381,Z1381⟩,⟨Z2352,(R Z6211 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3162 127),(R Z7251 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4224,Z709,Z709⟩,⟨Z1528,(R (R Z5258 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u113 Z2538 113),Z6571,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R Z7562 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z978,(R Z4508 u124 124),Z978,Z978⟩,⟨(R u102 Z1958 102),(R (R Z5664 u36 36) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2782 102),Z6838,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3764,(R Z7753 u104 104),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u26 Z1241 26),Z4690,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2189,(R Z5847 u106 106),Z2189,Z2189⟩,⟨(R u26 Z2972 26),Z7169,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u76 Z595 76),Z4020,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u26 Z1409 26),(R Z5066 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u102 Z2383 102),(R (R Z6358 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3200,(R Z7291 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4274 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5295 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6659,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3299 127),Z7485,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7596,(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),Z4550,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2019,(R Z5734 u106 106),Z2019,Z2019⟩,⟨Z2806,(R Z7048 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3823,Z7811,Z353⟩,⟨(R u26 Z1295 26),Z4728,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u63 Z3024 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4138,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1480,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1480,Z1480⟩,⟨Z2454,(R (R Z6394 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3221,(R (R Z7317 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z757 79),Z4310,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),Z5358,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),Z6746,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3365,(R (R Z7507 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3689,(R Z7670 u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨Z1065,(R (R Z4588 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2104,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2104,Z2104⟩,⟨Z2862,(R (R Z7091 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R Z4797 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2303,Z6122,Z2303,Z2303⟩,⟨Z3092,(R Z7222 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),Z4174,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1505 26),Z5200,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2515 49),Z6490,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z7368,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4432 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5381 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6767,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3460,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z960,Z4484,Z960,Z960⟩,⟨(R Z1893 u38 38),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,(R (R Z6803 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u70 Z276 70),Z3737,(R Z7716 u104 104),(R u70 Z276 70)⟩,⟨(R Z1153 u24 24),(R Z4661 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,(R Z5819 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z7132,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3971,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R (R Z4887 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2360,(R Z6227 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3166 127),(R Z7256 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4236,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1535,Z5267,Z1535,Z1535⟩,⟨(R u49 Z2542 49),Z6595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z7423,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3614,(R (R Z7566 u24 24) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,(R (R Z4516 u36 36) u100 100),Z985,Z985⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u102 Z2789 102),Z6861,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,Z7759,(R u15 Z309 15)⟩,⟨Z1280,Z4698,Z1280,Z1280⟩,⟨Z2210,Z5853,Z2210,Z2210⟩,⟨(R u26 Z2983 26),(R Z7176 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u76 Z602 76),Z4028,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1428 76),Z5083,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2390,(R (R Z6367 u24 24) u88 88),Z2390,Z2390⟩,⟨Z3208,Z7298,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z743 79),(R Z4286 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5308 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6679,Z2594,Z2594⟩,⟨Z3318,(R (R Z7493 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7623,(R u65 Z118 65)⟩,⟨Z1025,(R (R (R Z4562 u36 36) u100 100) u106 106),Z1025,Z1025⟩,⟨(R Z2027 u104 104),Z5747,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),Z7058,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3829,Z7833,(R (R Z377 u6 6) u24 24)⟩,⟨(R u26 Z1299 26),(R (R Z4758 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2242,(R Z6002 u104 104),Z2242,Z2242⟩,⟨(R u63 Z3037 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,⟨Z1490,(R (R Z5154 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2477,Z6402,Z2477,Z2477⟩,⟨Z3225,Z7331,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4330 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,(R Z5366 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2636 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R Z7511 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3694,Z7677,(R u76 Z181 76)⟩,⟨Z1074,Z4628,Z1074,Z1074⟩,⟨Z2122,(R (R Z5774 u36 36) u100 100),Z2122,Z2122⟩,⟨(R Z2884 u24 24),Z7096,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z4849 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2319,Z6135,Z2319,Z2319⟩,⟨Z3096,(R Z7228 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z692 u6 6),(R Z4182 u124 124),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1509,Z5204,Z1509,Z1509⟩,⟨(R u113 Z2526 113),Z6518,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z7391,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4444 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5402 u106 106),Z1765,Z1765⟩,⟨(R (R Z2698 u100 100) u124 124),Z6777,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3488,(R (R Z7528 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R (R Z7554 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z965,Z4492,Z965,Z965⟩,⟨(R u102 Z1899 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2768,Z6810,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z284 70),Z3746,Z7724,(R u70 Z284 70)⟩,⟨Z1171,(R (R Z4668 u106 106) u124 124),Z1171,Z1171⟩,⟨Z2150,(R Z5826 u124 124),Z2150,Z2150⟩,⟨(R u113 Z2952 113),Z7147,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3998,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1395 26),Z4894,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2369 u38 38),Z6298,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3185,(R (R Z7276 u82 82) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z726 15),Z4252,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1542,(R (R Z5272 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z6611,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z7440,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3618,Z7573,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z995 u24 24),(R Z4528 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6877,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7768,(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z4710,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2218,(R Z5864 u124 124),Z2218,Z2218⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7186 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u76 Z606 76),Z4038,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1452,Z5127,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6379 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3213,(R (R Z7307 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z747 79),Z4294,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,(R Z5320 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R (R Z7499 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z7633,(R u65 Z129 65)⟩,⟨Z1045,(R (R Z4572 u36 36) u100 100),Z1045,Z1045⟩,⟨Z2039,(R (R Z5762 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3847,Z7845,(R u70 Z390 70)⟩,⟨(R u26 Z1303 26),(R (R Z4774 u36 36) u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2254,Z6026,Z2254,Z2254⟩,⟨(R u127 Z3062 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4158,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R Z5172 u106 106),Z1496,Z1496⟩,⟨(R Z2501 u104 104),Z6426,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3229,Z7342,Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4348,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5372,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,(R Z6755 u82 82),Z2658,Z2658⟩,⟨Z3415,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3703,Z7681,(R u1 Z213 1)⟩,⟨Z1083,Z4636,Z1083,Z1083⟩,⟨(R Z2133 u106 106),(R (R Z5778 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2907 u88 88),Z7104,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1363,Z1363⟩,⟨Z2342,Z6162,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z7235 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z696 u6 6),Z4190,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u26 Z1513 26),(R (R Z5212 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2530 113),Z6539,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4454,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),Z5414,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z6783,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R (R Z7534 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34395 ok34395)
