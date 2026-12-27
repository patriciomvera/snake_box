import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s16083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745384502) (lf 57349) (lf 57349)) (node (lf 1974473) (lf 8707809066472044118084) (lf 1974473) (lf 1974473)) (lf 16712130791) (lf 13086933044)) (node (node (lf 1368227) (lf 990883183660941320) (lf 1368227) (lf 1368227)) (lf 53332555767885) (lf 1056889) (lf 1117024662070427760)) (node (node (lf 15906218149) (lf 1099008059235991572) (lf 15906218149) (lf 15906218149)) (lf 16443613413) (lf 3490139) (lf 1080956277062271016)) (node (node (lf 33539064504349) (lf 8707628905994274553894) (lf 33539064504349) (lf 33539064504349)) (lf 1135039063399416036) (lf 783718705078321192) (lf 1116987273641558060))) (node (node (node (lf 4630814725) (lf 136352864600150) (lf 4630814725) (lf 4630814725)) (node (lf 51132995625029) (lf 1098989367538155594) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675) (lf 1080966176089964602)) (node (node (lf 88859811084653856798556166) (lf 111056580591624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709890928797) (lf 3391773) (lf 8855220867485170778140)) (node (node (lf 385065) (lf 8560054952304818077732) (lf 385065) (lf 385065)) (lf 16577781927) (lf 3244397) (lf 9298239969427482083368)) (node (node (lf 565315) (lf 7305757423382114566186) (lf 565315) (lf 565315)) (lf 16040714415) (lf 1134999476013858856) (lf 9150593961442522431532))) (node (node (node (lf 13624500363) (lf 1117012562409111628) (lf 13624500363) (lf 13624500363)) (lf 134705007206597) (lf 68727329366077) (lf 116561319460940)) (node (node (lf 7046766601) (lf 1044925280483049492) (lf 7046766601) (lf 7046766601)) (lf 843877) (lf 3178801) (lf 8043735265026314502172)) (node (node (lf 64324987412517) (lf 8117414159328276348964) (lf 64324987412517) (lf 64324987412517)) (lf 136905372803241) (lf 3244411) (lf 954857684640104492)) (node (node (lf 1026937276495052932) (lf 8560136024794692288562) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443662515) (lf 1008900880973791267) (lf 9150539919346505515054))) (node (node (node (lf 1286173) (lf 90162369560584) (lf 1286173) (lf 1286173)) (lf 121510733439179) (lf 1139548161054703804) (lf 1135023667417153620)) (node (node (lf 8633859947400709554314) (lf 1098981670956531732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8929278100447367282850) (lf 3227973) (lf 774711499985092648)) (node (node (lf 32439015923739) (lf 8117477209723059650596) (lf 32439015923739) (lf 32439015923739)) (lf 16040943787) (lf 89620667072540) (lf 7822257251347178405932)) (node (node (lf 59929625469003) (lf 909830484728037436) (lf 59929625469003) (lf 59929625469003)) (lf 139104664576213) (lf 95668450983982) (lf 123151745384500)))) (node (node (node (node (lf 548875) (lf 1080973874214862906) (lf 548875) (lf 548875)) (node (lf 50033618231379) (lf 1098986069003272260) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445950943320) (lf 131952334995508)) (node (node (lf 29140078370853) (lf 882798990016725000) (lf 29140078370853) (lf 29140078370853)) (lf 53332555702301) (lf 3162371) (lf 756690502795198492)) (node (node (lf 3154468903) (lf 7453232293481722200100) (lf 3154468903) (lf 3154468903)) (lf 16443547813) (lf 3440993) (lf 954873083440300072)) (node (node (lf 8389107765) (lf 846767995316830246) (lf 8389107765) (lf 8389107765)) (lf 1135037413930598572) (lf 878304193193394216) (lf 8265096202707324796972))) (node (node (node (lf 2617319431) (lf 1117024662405972080) (lf 2617319431) (lf 2617319431)) (node (lf 64327135158293) (lf 1098993765584666706) (lf 64327135158293) (lf 64327135158293)) (lf 16980599019) (lf 113263121031246)) (node (node (lf 126455112851618) (lf 127550328864776) (lf 126455112851618) (lf 126455112851618)) (lf 1135030266232520860) (lf 3178789) (lf 981870486713958428)) (node (node (lf 925741) (lf 7231925407792333471780) (lf 925741) (lf 925741)) (lf 108807751488355205487820840) (lf 3441009) (lf 783720898263105580)) (node (node (lf 1630403) (lf 8560136020396645777450) (lf 1630403) (lf 1630403)) (lf 8657969261) (lf 94568939175980) (lf 9298276000423524368428))) (node (node (node (lf 1417349) (lf 1135030259721961548) (lf 1417349) (lf 1417349)) (lf 134154714497220) (lf 114852675792886373586534460) (lf 131954482479180)) (node (node (lf 15637749925) (lf 1062942977795899412) (lf 15637749925) (lf 15637749925)) (lf 1990885) (lf 3506487) (lf 1080949679992782876)) (node (node (lf 64325524299797) (lf 7453367401470543560740) (lf 64325524299797) (lf 64325524299797)) (lf 9150666052579048063144) (lf 3539325) (lf 1080958476085526572)) (node (node (lf 1035941177416278210) (lf 8117459203021131530290) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16846315699) (lf 1080958476085461027) (lf 9298276001523035996206))) (node (node (node (lf 10478164998020239958036) (lf 129749619998728) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 137453719216330) (lf 1007735) (lf 131954482479190)) (node (node (lf 4094009387) (lf 1098986069003108372) (lf 4094009387) (lf 4094009387)) (lf 7047258181) (lf 3162439) (lf 8264916056523206393896)) (node (node (lf 103916399648939) (lf 8707809048879858073636) (lf 103916399648939) (lf 103916399648939)) (lf 62129722712141) (lf 954870333855924252) (lf 109962706124844)) (node (node (lf 1695823) (lf 1044938474623008828) (lf 1695823) (lf 1695823)) (lf 139104664461525) (lf 1008901984982138926) (lf 116554004594740)))) (node (node (node (node (lf 1335435) (lf 116561655021652) (lf 1335435) (lf 1335435)) (node (lf 119860996235458) (lf 909835982286176326) (lf 119860996235458) (lf 119860996235458)) (lf 13872528070710125199448) (lf 13423370294)) (node (node (lf 88255274414891845003001860) (lf 1098976173398310920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 68725718491165) (lf 3178761) (lf 6862963500321660567580)) (node (node (lf 61026049810471) (lf 8707610890496253411364) (lf 61026049810471) (lf 61026049810471)) (lf 7047274535) (lf 3539297) (lf 1080956277062467624)) (node (node (lf 139100906021037) (lf 8707755006783841157158) (lf 139100906021037) (lf 139100906021037)) (lf 7584210991) (lf 107213658619944) (lf 1008900880974135340))) (node (node (node (lf 1188972292462395396) (lf 981901273039798348) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64327403610181) (lf 1099008059235991640) (lf 64327403610181) (lf 64327403610181)) (lf 16846315707) (lf 13423370326)) (node (node (lf 22542605918217) (lf 1099008059235991560) (lf 22542605918217) (lf 22542605918217)) (lf 778327) (lf 3326245) (lf 1080973872201596956)) (node (node (lf 32439284441139) (lf 8560090981101837107236) (lf 32439284441139) (lf 32439284441139)) (lf 132506789404841) (lf 3375481) (lf 8855220876281263800364)) (node (node (lf 46734412128261) (lf 8707746001783609655338) (lf 46734412128261) (lf 46734412128261)) (lf 16175194349) (lf 109962706051116) (lf 954873083842953262))) (node (node (node (lf 3422724115) (lf 8855446078252865290324) (lf 3422724115) (lf 3422724115)) (lf 12618104422856315822150) (lf 139105067180253) (lf 1080977173353726030)) (node (node (lf 90068884532267570048622626) (lf 97862440861716) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1990887) (lf 3350935) (lf 8855446047466539712540)) (node (node (lf 1396180759362289702) (lf 8707745998485074772004) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 9150666052578913616040) (lf 3441023) (lf 109962705944620)) (node (node (lf 15638012103) (lf 1098976173398622258) (lf 15638012103) (lf 15638012103)) (lf 66528306159669) (lf 1116987276527599660) (lf 116561655005236))) (node (node (node (lf 1288081172622163982) (lf 801730896981164040) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 53332555817037) (lf 2056431) (lf 1080983768276009050)) (node (node (lf 59927477723179) (lf 1062960569982205972) (lf 59927477723179) (lf 59927477723179)) (lf 7315693605) (lf 3408207) (lf 783718697629237288)) (node (node (lf 137451571470514) (lf 1062939679261392932) (lf 137451571470514) (lf 137451571470514)) (lf 68727060930605) (lf 1080953531236483100) (lf 981894681473007660)) (node (node (lf 16040714439) (lf 9003056046445689634876) (lf 16040714439) (lf 16040714439)) (lf 1135041812513980628) (lf 1116999921649516590) (lf 1080983764853276724)))) (node (node (node (node (lf 2483101701) (lf 1117009269243183188) (lf 2483101701) (lf 2483101701)) (node (lf 51133264076883) (lf 1062958370959065158) (lf 51133264076883) (lf 51133264076883)) (lf 16712114409) (lf 131952334995510)) (node (node (lf 8412490009117514285188) (lf 1062952873400696840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139103053766869) (lf 3195157) (lf 8264916049926136627228)) (node (node (lf 15973343402) (lf 7453250307880231714852) (lf 15973343402) (lf 15973343402)) (lf 15638257863) (lf 3211625) (lf 8855419032465845207080)) (node (node (lf 138551150198956) (lf 9003074048749571244070) (lf 138551150198956) (lf 138551150198956)) (lf 16175194319) (lf 1008898686447255592) (lf 8265123224305089069100))) (node (node (node (lf 2885804043) (lf 119852807929932) (lf 2885804043) (lf 2885804043)) (lf 64327135043605) (lf 9298289549712696230074) (lf 131954818703472)) (node (node (lf 57727112241161) (lf 882795691481792532) (lf 57727112241161) (lf 57727112241161)) (lf 106390194929471084095537184) (lf 3309863) (lf 981870486714155036)) (node (node (lf 33538661834789) (lf 7305757420083579682852) (lf 33538661834789) (lf 33538661834789)) (lf 136904835899593) (lf 3506553) (lf 837764092583641132)) (node (node (lf 117111478853765) (lf 8707908131370195288106) (lf 117111478853765) (lf 117111478853765)) (lf 1990771) (lf 954870334929666092) (lf 1135017068938100782))) (node (node (node (lf 10182981059645083369476) (lf 9150593986731289870426) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 66526963769429) (lf 139104664527037) (lf 1008922877850550356)) (node (node (lf 102816082649227) (lf 103359999082516) (lf 102816082649227) (lf 102816082649227)) (lf 1925315) (lf 3506497) (lf 6420241649148895789096)) (node (node (lf 2031784) (lf 8560181053094384680996) (lf 2031784) (lf 2031784)) (lf 16846266603) (lf 756694358065217564) (lf 1116987273641377836)) (node (node (lf 1053955576127045770) (lf 8707746011679214305340) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 66528305913909) (lf 95668450787374) (lf 131954818023476))) (node (node (node (lf 303139) (lf 1044925280483049480) (lf 303139) (lf 303139)) (lf 51133398294557) (lf 8658067553) (lf 1080987068958376032)) (node (node (lf 59927477723173) (lf 120952453791764) (lf 59927477723173) (lf 59927477723173)) (lf 15906709733) (lf 3424599) (lf 9150368779262130241576)) (node (node (lf 4094124085) (lf 8707908128071660404772) (lf 4094124085) (lf 4094124085)) (lf 110016824868412175078228012) (lf 1134996726765027356) (lf 1135017068803883052)) (node (node (lf 16175079631) (lf 7748542345840383574084) (lf 16175079631) (lf 16175079631)) (lf 8121147479) (lf 10939367476) (lf 1117024657037197364))))) (node (node (node (node (node (lf 90117) (lf 131948912230454) (lf 90117) (lf 90117)) (node (lf 1974497) (lf 9002956971651933814852) (lf 1974497) (lf 1974497)) (lf 136356019716326) (lf 119857706909748)) (node (node (lf 1400995) (lf 1044926379994693640) (lf 1400995) (lf 1400995)) (lf 68725987057749) (lf 8657969249) (lf 1135039060579942512)) (node (node (lf 15906349229) (lf 6272640672762163413028) (lf 15906349229) (lf 15906349229)) (lf 15906676933) (lf 3318163) (lf 1116985074618105896)) (node (node (lf 68723570860061) (lf 6936777503711955402790) (lf 68723570860061) (lf 68723570860061)) (lf 9298240007368016167084) (lf 878297596123529256) (lf 8265069181109560524844))) (node (node (node (lf 1351813) (lf 1080983770759037018) (lf 1351813) (lf 1351813)) (node (lf 64327672045651) (lf 9003074068540780544074) (lf 64327672045651) (lf 64327672045651)) (lf 8255135803) (lf 1080971125435793466)) (node (node (lf 127005338443943) (lf 1044946171204288520) (lf 127005338443943) (lf 127005338443943)) (lf 139103322218653) (lf 3490077) (lf 837755296490618908)) (node (node (lf 7583686697) (lf 8707628904894762926116) (lf 7583686697) (lf 7583686697)) (lf 15503777959) (lf 3342701) (lf 783720896652492844)) (node (node (lf 581699) (lf 7453331375972059414570) (lf 581699) (lf 581699)) (lf 8855513644349823500462) (lf 783720904101576748) (lf 9298167914032467279916))) (node (node (node (lf 1286283) (lf 1135026961187029068) (lf 1286283) (lf 1286283)) (lf 1098999269653364932) (lf 114852675792889672658419772) (lf 123156241842252)) (node (node (lf 11342766245) (lf 1062939679260966932) (lf 11342766245) (lf 11342766245)) (lf 106994141370981130044981282) (lf 3244337) (lf 8265096193911231774748)) (node (node (lf 64324987412501) (lf 8560136017098110894116) (lf 64324987412501) (lf 64324987412501)) (lf 132506789159081) (lf 3391869) (lf 94563771777068)) (node (node (lf 56630687948871) (lf 8707709977384637136946) (lf 56630687948871) (lf 56630687948871)) (lf 16577880275) (lf 1008900885470511148) (lf 1080959575597432878))) (node (node (node (lf 10478020867438799962132) (lf 97859890479112) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1126020867820241098) (lf 1139548161054572732) (lf 119859854393430)) (node (node (lf 8633913990596238000266) (lf 945863679390810132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1876069) (lf 3260741) (lf 7600833269868454576168)) (node (node (lf 67623924949035) (lf 8560199067492894195748) (lf 67623924949035) (lf 67623924949035)) (lf 16846250155) (lf 107212853116956) (lf 8855274919476792344620)) (node (node (lf 59929625468997) (lf 9002920938456868274236) (lf 59929625468997) (lf 59929625468997)) (lf 139104933028069) (lf 95668451065902) (lf 131948912148532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008908577555447866) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 47834460741651) (lf 9003002007648207601732) (lf 47834460741651) (lf 47834460741651)) (lf 13872528070710259515496) (lf 131954482479156)) (node (node (lf 88253503491431971867082756) (lf 1044928579017981960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68725987057693) (lf 3187075) (lf 9297915703657241051164)) (node (node (lf 7449468971) (lf 747687704002871332) (lf 7449468971) (lf 7449468971)) (lf 15369543845) (lf 3473761) (lf 1080973873006903336)) (node (node (lf 4094009373) (lf 8707709970787567370278) (lf 4094009373) (lf 4094009373)) (lf 1135039063399366828) (lf 109962438402088) (lf 8855392013067104190508))) (node (node (node (lf 4764803079) (lf 1135039060915486832) (lf 4764803079) (lf 4764803079)) (node (lf 51133264076869) (lf 9003002015344788996178) (lf 51133264076869) (lf 51133264076869)) (lf 16980599003) (lf 116561655652436)) (node (node (lf 126455515504802) (lf 129749620555784) (lf 126455515504802) (lf 126455515504802)) (lf 1135030266232471708) (lf 3195173) (lf 1116978477548339228)) (node (node (lf 925737) (lf 7305712384087305895972) (lf 925737) (lf 925737)) (lf 13282160193960349040680) (lf 3457393) (lf 7822203208151649861676)) (node (node (lf 1663171) (lf 8707709972986590625834) (lf 1663171) (lf 1663171)) (lf 8657969257) (lf 107213926875180) (lf 109962840145966))) (node (node (node (lf 1417373) (lf 1117024657037197388) (lf 1417373) (lf 1417373)) (lf 134155184283844) (lf 139105067245805) (lf 136352529055820)) (node (node (lf 127554691580068) (lf 846774590507466772) (lf 127554691580068) (lf 127554691580068)) (lf 1876163) (lf 3522871) (lf 8265123215508996046876)) (node (node (lf 64324987297813) (lf 882795692824231972) (lf 64324987297813) (lf 64324987297813)) (lf 8855486620552901755048) (lf 3359103) (lf 1116987273641361452)) (node (node (lf 126457260597442) (lf 9002902918560800620594) (lf 126457260597442) (lf 126457260597442)) (lf 16309182643) (lf 1080958479508570156) (lf 131948911968308))) (node (node (node (lf 14832607389) (lf 134148203380744) (lf 14832607389) (lf 14832607389)) (lf 137453652033738) (lf 1007727) (lf 136352529055830)) (node (node (lf 7315234859) (lf 990900775847247892) (lf 7315234859) (lf 7315234859)) (lf 7047258149) (lf 3342663) (lf 8855211866882985787432)) (node (node (lf 138001394393259) (lf 9002956954059747770404) (lf 138001394393259) (lf 138001394393259)) (lf 68726792478797) (lf 107212853395484) (lf 927851485944463404)) (node (node (lf 12322920488879339946054) (lf 1062952873400926268) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1135043461982863588) (lf 1008913530592428078) (lf 1008922871206674484)))) (node (node (node (node (lf 1597579) (lf 981901280421822548) (lf 1597579) (lf 1597579)) (node (lf 133055135768770) (lf 8560199086184591867974) (lf 133055135768770) (lf 133055135768770)) (lf 136905775554793) (lf 13086851126)) (node (node (lf 125905424130181) (lf 909830483788398600) (lf 125905424130181) (lf 125905424130181)) (lf 123709890978005) (lf 3211529) (lf 900814493943431196)) (node (node (lf 131403384971431) (lf 6936741473815424745508) (lf 131403384971431) (lf 131403384971431)) (lf 6912794663) (lf 3162467) (lf 1134999473396219944)) (node (node (lf 139100906021021) (lf 990883183661350950) (lf 139100906021021) (lf 139100906021021)) (lf 7449731119) (lf 927848736896958504) (lf 1080958476085805100))) (node (node (node (lf 1188972292462395396) (lf 1008922871206674508) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 48933972254741) (lf 9003074078436385194076) (lf 48933972254741) (lf 48933972254741)) (lf 16846250203) (lf 119860190797914)) (node (node (lf 57727112241189) (lf 765702099425329172) (lf 57727112241189) (lf 57727112241189)) (lf 778319) (lf 3162407) (lf 1135017067730141212)) (node (node (lf 12483715234) (lf 8707664933691781955620) (lf 12483715234) (lf 12483715234)) (lf 128108608430249) (lf 3424633) (lf 9150368781461153497132)) (node (node (lf 11953940561512599404548) (lf 8560181056392919564330) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16175194345) (lf 109964250415148) (lf 109962840424494))) (node (node (node (lf 5570207763) (lf 1080987063388209238) (lf 5570207763) (lf 5570207763)) (lf 53332287348821) (lf 139105067180221) (lf 1117005970372755534)) (node (node (lf 90068884478223274941366282) (lf 1044932977064558612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1892547) (lf 3375425) (lf 9150593952646429409308)) (node (node (lf 170432221601842) (lf 9002893903664964468772) (lf 170432221601842) (lf 170432221601842)) (lf 7315742763) (lf 3473791) (lf 94563771793452)) (node (node (lf 15638012101) (lf 8707854092572713254962) (lf 15638012101) (lf 15638012101)) (lf 68727329415221) (lf 1116999921515298860) (lf 13422477364))) (node (node (node (lf 270365) (lf 846766893925957640) (lf 270365) (lf 270365)) (lf 68725987057755) (lf 2023663) (lf 1080983770423492698)) (node (node (lf 4094009381) (lf 115454627168276) (lf 4094009381) (lf 4094009381)) (lf 7852564549) (lf 3457359) (lf 900815594260381736)) (node (node (lf 137451571470506) (lf 1098968476817227812) (lf 137451571470506) (lf 137451571470506)) (lf 62129722466349) (lf 1080971123422527516) (lf 1008916279237279788)) (node (node (lf 130855776895174) (lf 9003074060844199149628) (lf 130855776895174) (lf 130855776895174)) (lf 1135043461982748884) (lf 1135002774548742190) (lf 1117012562409111604)))) (node (node (node (node (lf 4630585349) (lf 1135023667752697940) (lf 4630585349) (lf 4630585349)) (node (lf 48933972369477) (lf 945866978328461386) (lf 48933972369477) (lf 48933972369477)) (lf 136905708437736) (lf 109964250529850)) (node (node (lf 1026913085091496068) (lf 107758045659144) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 121510733455517) (lf 3277077) (lf 8855211860285916020764)) (node (node (lf 15973343398) (lf 7748398213060121411620) (lf 15973343398) (lf 15973343398)) (lf 15638257831) (lf 3309929) (lf 8855446054063609479208)) (node (node (lf 138551150198940) (lf 6936777505910978658346) (lf 138551150198940) (lf 138551150198940)) (lf 16175194287) (lf 1008913530189774888) (lf 8855419034664868462636))) (node (node (node (lf 5033517067) (lf 123151745466444) (lf 5033517067) (lf 5033517067)) (lf 121510330785989) (lf 2072701) (lf 136352864952440)) (node (node (lf 2751766537) (lf 891802890870751252) (lf 2751766537) (lf 2751766537)) (lf 12987084341976450695200) (lf 3162411) (lf 1008892084881031196)) (node (node (lf 33538661834773) (lf 7453331372673524531236) (lf 33538661834773) (lf 33538661834773)) (lf 136904835899561) (lf 3539321) (lf 109962705928236)) (node (node (lf 1026937276696404162) (lf 9003074050948594499626) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16577896691) (lf 94568939438124) (lf 1008901980485681198))) (node (node (node (lf 3959660571) (lf 9298167939321234718810) (lf 3959660571) (lf 3959660571)) (lf 104575551798932480008470554) (lf 139104664395965) (lf 1080980469741125716)) (node (node (lf 129205167055019) (lf 990895278289027092) (lf 129205167055019) (lf 129205167055019)) (lf 1925283) (lf 3522881) (lf 774711498374479912)) (node (node (lf 1531963) (lf 8707755005684329529380) (lf 1531963) (lf 1531963)) (lf 15906726091) (lf 878294296783290396) (lf 1135001672419295276)) (node (node (lf 1053962173196812426) (lf 9002893916859104002108) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 68727329169461) (lf 95668450803758) (lf 136352864600116))) (node (node (node (lf 319523) (lf 1062939679260966920) (lf 319523) (lf 319523)) (lf 68725718605901) (lf 1056893) (lf 1117015865977405536)) (node (node (lf 12684992683) (lf 134148203937812) (lf 12684992683) (lf 12684992683)) (lf 16443580645) (lf 3490135) (lf 9297942731852075089960)) (node (node (lf 4094124077) (lf 9003056033251550101540) (lf 4094124077) (lf 4094124077)) (lf 139104396091627) (lf 1135014318951071772) (lf 94563771973676)) (node (node (lf 1843407) (lf 909834882774548548) (lf 1843407) (lf 1843407)) (lf 8121147447) (lf 116559171977268) (lf 1135039055815114804))))) (node (node (node (node (node (lf 286725) (lf 1080987063388209206) (lf 286725) (lf 286725)) (node (lf 131956429406408) (lf 990899676335767620) (lf 131956429406408) (lf 131956429406408)) (lf 2039929) (lf 123156241842228)) (node (node (lf 1466531) (lf 1062940778772611080) (lf 1466531) (lf 1466531)) (lf 53332555767837) (lf 1056881) (lf 1135043458626453624)) (node (node (lf 1062952877763674276) (lf 6936723459416915230756) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 15906676901) (lf 3375457) (lf 1134999473396023336)) (node (node (lf 4094074925) (lf 7231970444888118886438) (lf 4094074925) (lf 4094074925)) (lf 1080994218402152620) (lf 92369915904040) (lf 8855364991469339918380))) (node (node (node (lf 1613957) (lf 1080987069293920352) (lf 1613957) (lf 1613957)) (node (lf 64327135158341) (lf 990907372917162066) (lf 64327135158341) (lf 64327135158341)) (lf 114248065300118170422165562) (lf 1116999922454822970)) (node (node (lf 95668787273890) (lf 1062960569982205960) (lf 95668787273890) (lf 95668787273890)) (lf 139103053717661) (lf 3522845) (lf 109961632186396)) (node (node (lf 925743) (lf 9002776810074652622884) (lf 925743) (lf 925743)) (lf 1908841) (lf 3285391) (lf 783720896786710572)) (node (node (lf 614467) (lf 846770194340085802) (lf 614467) (lf 614467)) (lf 1974385) (lf 94568939159596) (lf 9150666019036560490540))) (node (node (node (lf 1417355) (lf 1080987063388209228) (lf 1417355) (lf 1417355)) (lf 120960574963908) (lf 114852675792889672658288700) (lf 123158389325900)) (node (node (lf 128104447402149) (lf 1098968476816801812) (lf 128104447402149) (lf 128104447402149)) (lf 1892581) (lf 3359031) (lf 9298113862040845713436)) (node (node (lf 33538661720085) (lf 8707709969688055742500) (lf 33538661720085) (lf 33538661720085)) (lf 136904835670185) (lf 3416479) (lf 981879282806980652)) (node (node (lf 12027736546106338197510) (lf 9002857882564526833714) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577880243) (lf 1008900880973979692) (lf 8855446057362144362542))) (node (node (node (lf 85837127663781805736280084) (lf 111055640625160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120960977617098) (lf 1139548160517701820) (lf 123158389325910)) (node (node (lf 1417261) (lf 107758045659156) (lf 1417261) (lf 1417261)) (lf 7315726437) (lf 3293509) (lf 7822194198753371848744)) (node (node (lf 11585104750433446281242) (lf 8707773020082839044132) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15772246187) (lf 837759151358033948) (lf 9150422824656682041388)) (node (node (lf 1495254455082893380) (lf 945859281747066940) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 139104933028053) (lf 107214061355054) (lf 136347495530548)))) (node (node (node (node (lf 1335429) (lf 131954818023500) (lf 1335429) (lf 1335429)) (node (lf 133605361361107) (lf 8707908145663846449220) (lf 133605361361107) (lf 133605361361107)) (lf 13872528070710259515480) (lf 138549404860468)) (node (node (lf 88255274414894044227608610) (lf 1062942977795899400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 51132995575837) (lf 3219847) (lf 6420241642551826022428)) (node (node (lf 3154436111) (lf 8117315080136474017828) (lf 3154436111) (lf 3154436111)) (lf 9003074085041038983332) (lf 3490145) (lf 981877083783921704)) (node (node (lf 8389107757) (lf 9002857875967457067046) (lf 8389107757) (lf 8389107757)) (lf 1957999) (lf 109964250382376) (lf 9150539918246993887276))) (node (node (node (lf 4765048839) (lf 1135043458961997944) (lf 4765048839) (lf 4765048839)) (node (lf 64327672078421) (lf 9003074072938827055186) (lf 64327672078421) (lf 64327672078421)) (lf 16980598971) (lf 116561655914580)) (node (node (lf 1384489) (lf 1044956066809085960) (lf 1384489) (lf 1384489)) (lf 794719) (lf 3260709) (lf 1134992876326256668)) (node (node (lf 1369155862459154472) (lf 7748434241857140441124) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 13282196222757368004648) (lf 3482023) (lf 783720898934194220)) (node (node (lf 1728707) (lf 9002857878166480322602) (lf 1728707) (lf 1728707)) (lf 13577380161132323242088) (lf 837764099630121004) (lf 1080959575597154350))) (node (node (node (lf 94568470102148) (lf 8855446074954330406990) (lf 94568470102148) (lf 94568470102148)) (lf 48934106587207) (lf 139105067245789) (lf 954876383787122766)) (node (node (lf 1400875) (lf 882803388063301652) (lf 1400875) (lf 1400875)) (lf 1876131) (lf 3359035) (lf 9150566931048665137180)) (node (node (lf 65424633258023) (lf 8117450188125295378468) (lf 65424633258023) (lf 65424633258023)) (lf 9150634525732254580904) (lf 3383707) (lf 1135001672419278892)) (node (node (lf 126457663250626) (lf 945853784188928050) (lf 126457663250626) (lf 126457663250626)) (lf 9224480056519836713138) (lf 1080958476085649452) (lf 954865381221548084))) (node (node (node (lf 14765490333) (lf 747687700647411720) (lf 14765490333) (lf 14765490333)) (lf 1810525) (lf 14093889000144529899614) (lf 138551552344150)) (node (node (lf 33538124898341) (lf 1098987168514752532) (lf 33538124898341) (lf 33538124898341)) (lf 7852630117) (lf 3490125) (lf 9150359772062875484200)) (node (node (lf 103366643826858) (lf 990882084149723172) (lf 103366643826858) (lf 103366643826858)) (lf 62129722662989) (lf 1008895937198424092) (lf 954873083708735532)) (node (node (lf 12322920488879339945998) (lf 8560280145480326545468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1135043461982863572) (lf 1080959579020197934) (lf 123151745466420)))) (node (node (node (node (lf 106663500660868) (lf 1008922878186094676) (lf 106663500660868) (lf 106663500660868)) (node (lf 133055538421954) (lf 8707773038774536716358) (lf 133055538421954) (lf 133055538421954)) (lf 16712130805) (lf 116561319460918)) (node (node (lf 774711505958748292) (lf 103359999082504) (lf 774711505958748292) (lf 774711505958748292)) (lf 139103322218715) (lf 3293449) (lf 7822194192156302082076)) (node (node (lf 11745444006) (lf 7231889378995314442276) (lf 11745444006) (lf 11745444006)) (lf 16040927463) (lf 3195235) (lf 8855392010868080934952)) (node (node (lf 139100905906333) (lf 1062940778773020710) (lf 139100905906333) (lf 139100905906333)) (lf 16175194347) (lf 954870334661230632) (lf 1116987273641639980))) (node (node (node (lf 145138219294726) (lf 1080980466318344268) (lf 145138219294726) (lf 145138219294726)) (lf 64327403610133) (lf 16846250171) (lf 123158725419104)) (node (node (lf 2751782921) (lf 801730896981164052) (lf 2751782921) (lf 2751782921)) (lf 1843297) (lf 3211559) (lf 954848888547278876)) (node (node (lf 16241811618) (lf 9002812838871671652388) (lf 16241811618) (lf 16241811618)) (lf 136905372803301) (lf 3449251) (lf 9297942734051098345516)) (node (node (lf 11953940565910645915652) (lf 8707755008982864412714) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175177961) (lf 94568939356204) (lf 1008916279371497518))) (node (node (node (lf 46732801187861) (lf 1117024657037197398) (lf 46732801187861) (lf 46732801187861)) (lf 66526426882133) (lf 139105067049149) (lf 116561319477332)) (node (node (lf 102816082665643) (lf 1062947375842476052) (lf 102816082665643) (lf 102816082665643)) (lf 1892515) (lf 3408193) (lf 9298167905236374257692)) (node (node (lf 170432221601830) (lf 891802892078989348) (lf 170432221601830) (lf 170432221601830)) (lf 7181262891) (lf 3506559) (lf 1008900880973873196)) (node (node (lf 127556839325892) (lf 9003056040948131495986) (lf 127556839325892) (lf 127556839325892)) (lf 68727597867093) (lf 1135001675037114412) (lf 119860189937716))) (node (node (node (lf 6509830173) (lf 90165859352584) (lf 6509830173) (lf 6509830173)) (lf 53332555816989) (lf 16779231470) (lf 1117012567442522202)) (node (node (lf 7315234853) (lf 990907372917112852) (lf 7315234853) (lf 7315234853)) (lf 7852564517) (lf 3490127) (lf 783718699239850024)) (node (node (lf 137451504287914) (lf 8560280132286187012132) (lf 137451504287914) (lf 137451504287914)) (lf 68726792233005) (lf 1116982328255512604) (lf 1080973873275338796)) (node (node (lf 15101190345) (lf 7453376426261984362564) (lf 15101190345) (lf 15101190345)) (lf 8121147507) (lf 102265520603188) (lf 1080987063388209204)))) (node (node (node (node (lf 2483200005) (lf 123158724870230) (lf 2483200005) (lf 2483200005)) (node (lf 64327403610195) (lf 8707809069770579001418) (lf 64327403610195) (lf 64327403610195)) (lf 2056315) (lf 102265520750650)) (node (node (lf 1026915284114751620) (lf 1062957271447273480) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 139103053766813) (lf 3326229) (lf 9150359765465805717532)) (node (node (lf 385069) (lf 765702102512386084) (lf 385069) (lf 385069)) (lf 16040911047) (lf 3342697) (lf 9298167911833444024360)) (node (node (lf 138551150084252) (lf 8707664936990316838954) (lf 138551150084252) (lf 138551150084252)) (lf 16040943791) (lf 1080956280485314600) (lf 9150566939844758159404))) (node (node (node (lf 1400971) (lf 131948912230476) (lf 1400971) (lf 1400971)) (lf 134705007206611) (lf 68727732084797) (lf 136352865214584)) (node (node (lf 7046766629) (lf 909817289648668692) (lf 7046766629) (lf 7046766629)) (lf 12987084341976450662432) (lf 3195179) (lf 1116978477548535836)) (node (node (lf 64325524299827) (lf 7748479277853414228004) (lf 64325524299827) (lf 64325524299827)) (lf 128108474212521) (lf 3187075) (lf 94563100688428)) (node (node (lf 954873085387358340) (lf 846774592386596914) (lf 954873085387358340) (lf 954873085387358340)) (lf 16846332147) (lf 107213927137324) (lf 1080959575597350958))) (node (node (node (lf 6107144219) (lf 9150666047623862812768) (lf 6107144219) (lf 6107144219)) (lf 104576584825608357357961242) (lf 139104127525053) (lf 1080980471888609364)) (node (node (lf 6862972516324592599178) (lf 1044938474622779412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1990851) (lf 3547567) (lf 6862963506918730334248)) (node (node (lf 33539064487979) (lf 9002902910864219226148) (lf 33539064487979) (lf 33539064487979)) (lf 15906726059) (lf 774708756574732316) (lf 900822191598682156)) (node (node (lf 51132458688581) (lf 891816086218522684) (lf 51132458688581) (lf 51132458688581)) (lf 139104933028083) (lf 837765199141748782) (lf 138551887888436))) (node (node (node (lf 352291) (lf 1098968476816801800) (lf 352291) (lf 352291)) (lf 51133398229021) (lf 8658034801) (lf 1135030262339436640)) (node (node (lf 15906218155) (lf 1062970465587003412) (lf 15906218155) (lf 15906218155)) (lf 15638241477) (lf 3359067) (lf 92364077432872)) (node (node (lf 4094124061) (lf 9003074047650059616292) (lf 4094124061) (lf 4094124061)) (lf 139104396091621) (lf 774711505823563816) (lf 1008900880974053420)) (node (node (lf 1974479) (lf 945863679793578052) (lf 1974479) (lf 1974479)) (lf 7986667575) (lf 116561319460916) (lf 1135043453861691444))))) (node (node (node (node (node (lf 155655) (lf 1117024657037197366) (lf 155655) (lf 155655)) (node (lf 1728595) (lf 1062957271447437380) (lf 1728595) (lf 1728595)) (lf 66528306077785) (lf 123158389325876)) (node (node (lf 1351717) (lf 846770192460890120) (lf 1351717) (lf 1351717)) (lf 68725987057741) (lf 1056865) (lf 6346436651858344083484)) (node (node (lf 1433647) (lf 7231871364596804927524) (lf 1433647) (lf 1433647)) (lf 16443547845) (lf 3408225) (lf 1080956277062287400)) (node (node (lf 4094074909) (lf 7453331373773036159014) (lf 4094074909) (lf 4094074909)) (lf 1135039063399415980) (lf 837761900606865448) (lf 954857684774584364))) (node (node (node (lf 13221798021) (lf 1117015866312949856) (lf 13221798021) (lf 13221798021)) (node (lf 46734814781461) (lf 1062964968028831826) (lf 46734814781461) (lf 46734814781461)) (lf 16980599027) (lf 13423370316)) (node (node (lf 1035923583082487970) (lf 120952453791752) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1008927827197329564) (lf 3490079) (lf 85767007666204)) (node (node (lf 368681) (lf 6936777502612443775012) (lf 368681) (lf 368681)) (lf 66528037642341) (lf 3375473) (lf 900815594528817196)) (node (node (lf 1614019) (lf 8117414162626811232298) (lf 1614019) (lf 1614019)) (lf 7584194665) (lf 107213926858796) (lf 9298239971626505338924))) (node (node (node (lf 1286277) (lf 1117015860944044108) (lf 1286277) (lf 1286277)) (lf 134155184283858) (lf 114852675792889672121417788) (lf 131952334995532)) (node (node (lf 15637749927) (lf 1062940778772611092) (lf 15637749927) (lf 15637749927)) (lf 1925349) (lf 3424567) (lf 981870486714236956)) (node (node (lf 64325524299813) (lf 9002857874867945439268) (lf 64325524299813) (lf 64325524299813)) (lf 9150666052579048063176) (lf 3506557) (lf 1008900880973856812)) (node (node (lf 12027736550504384708614) (lf 9002893911361545863218) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315731) (lf 1008913530458210348) (lf 9150666020136072118318))) (node (node (node (lf 10478164998020239958042) (lf 127550328307720) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 137453719216338) (lf 1139544861982818492) (lf 131952334995542)) (node (node (lf 3020251173) (lf 990899676335603732) (lf 3020251173) (lf 3020251173)) (lf 7852597349) (lf 3342661) (lf 8043555127638289121320)) (node (node (lf 11585104750433446215706) (lf 8117513238520078680100) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1941613) (lf 109964250284060) (lf 9297996777246626889772)) (node (node (lf 1495254456089550916) (lf 9002956967253887303740) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 136905641205973) (lf 981880387217866798) (lf 1117005965339246644)))) (node (node (node (node (lf 1597573) (lf 138551887888460) (lf 1597573) (lf 1597573)) (node (lf 1089990970819895490) (lf 9003074065242245660740) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 13872528070710259417176) (lf 138551552344116)) (node (node (lf 88255274378863047984037892) (lf 97862440861704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68725718556701) (lf 3285391) (lf 774704901304713244)) (node (node (lf 25841409253391) (lf 8560036937906308562980) (lf 25841409253391) (lf 25841409253391)) (lf 7047274567) (lf 3514795) (lf 1008898681950797864)) (node (node (lf 8389107741) (lf 8707745999584586399782) (lf 8389107741) (lf 8389107741)) (lf 7584211023) (lf 92369916100648) (lf 981879282807259180))) (node (node (node (lf 145136138895364) (lf 1008919572671742028) (lf 145136138895364) (lf 145136138895364)) (node (lf 51133264076821) (lf 1098999263142838360) (lf 51133264076821) (lf 51133264076821)) (lf 16846315739) (lf 13423108182)) (node (node (lf 2751782949) (lf 1062977062656868360) (lf 2751782949) (lf 2751782949)) (lf 778331) (lf 3309861) (lf 954873082634993692)) (node (node (lf 1466419) (lf 801730899531415588) (lf 1466419) (lf 1466419)) (lf 136905372803303) (lf 3252619) (lf 8264925065921484406828)) (node (node (lf 1613893) (lf 882798991359115306) (lf 1613893) (lf 1613893)) (lf 132507192107241) (lf 109962706837548) (lf 1116988373152989230))) (node (node (node (lf 5301985295) (lf 8265123246295321624660) (lf 5301985295) (lf 5301985295)) (lf 12618104422856315822162) (lf 139105067245757) (lf 1008919579315667022)) (node (node (lf 32438747504683) (lf 891810587452260372) (lf 32438747504683) (lf 32438747504683)) (lf 1925351) (lf 3506491) (lf 9298140883638609985564)) (node (node (lf 170427993702438) (lf 8560172045895129923620) (lf 170427993702438) (lf 170427993702438)) (lf 9150666052579047833768) (lf 3408255) (lf 837764092583657516)) (node (node (lf 13490512069) (lf 8117513246216660074546) (lf 13490512069) (lf 13490512069)) (lf 2007157) (lf 1080971124496269356) (lf 1116994970222805044))) (node (node (node (lf 221199) (lf 765702099425329160) (lf 221199) (lf 221199)) (lf 53332555817045) (lf 2056439) (lf 1008926176385433690)) (node (node (lf 59926403964965) (lf 945866977925742612) (lf 59926403964965) (lf 59926403964965)) (lf 7315693637) (lf 3359055) (lf 9297933724652820332584)) (node (node (lf 1126003273486450858) (lf 1044925280483475492) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 68727060930637) (lf 1008913529384468508) (lf 109962706206764)) (node (node (lf 16040714443) (lf 8707908141265799938108) (lf 16040714443) (lf 16040714443)) (lf 1117027414004498644) (lf 1080971124630487086) (lf 131948912230452)))) (node (node (node (node (lf 1409359877) (lf 1080980472224153684) (lf 1409359877) (lf 1409359877)) (node (lf 1744981) (lf 990900775847395398) (lf 1744981) (lf 1744981)) (lf 16712130793) (lf 13086933046)) (node (node (lf 1026915284316102818) (lf 1044938474622779400) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 123709890977949) (lf 3326217) (lf 774704903586414620)) (node (node (lf 130853629149350) (lf 7305676355290286866468) (lf 130853629149350) (lf 130853629149350)) (lf 16577798375) (lf 3228003) (lf 1080956277062549544)) (node (node (lf 103916332482716) (lf 8560280133385698639910) (lf 103916332482716) (lf 103916332482716)) (lf 16175194343) (lf 107213658701864) (lf 1135001672419557420))) (node (node (node (lf 145138219294724) (lf 1135023662652096588) (lf 145138219294724) (lf 145138219294724)) (lf 64327672045637) (lf 16846119099) (lf 123158725681248)) (node (node (lf 7046766631) (lf 846766893925957652) (lf 7046766631) (lf 7046766631)) (lf 12987084341976450695256) (lf 3227943) (lf 85767678951452)) (node (node (lf 133053390676130) (lf 7231970443788607258660) (lf 133053390676130) (lf 133053390676130)) (lf 132506789388457) (lf 3473785) (lf 94561624293420)) (node (node (lf 125908377215173) (lf 1062942977796276266) (lf 125908377215173) (lf 125908377215173)) (lf 132507124990184) (lf 927836092177694764) (lf 1080973873409556526))) (node (node (node (lf 10182981046450943836164) (lf 8855446081551400173658) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 66526963769431) (lf 139104664527069) (lf 981901280086278228)) (node (node (lf 96218878664843) (lf 1098976173398310932) (lf 96218878664843) (lf 96218878664843)) (lf 1990891) (lf 3440961) (lf 9150666010240467468316)) (node (node (lf 2039977) (lf 8117459195324550135844) (lf 2039977) (lf 2039977)) (lf 16040960235) (lf 3539327) (lf 1080958476085542956)) (node (node (lf 50033081294923) (lf 9003074055346641010738) (lf 50033081294923) (lf 50033081294923)) (lf 68727597867061) (lf 1135014320024813612) (lf 123158724870196))) (node (node (node (lf 794657) (lf 990882084149297160) (lf 794657) (lf 794657)) (lf 51133398294605) (lf 8658067569) (lf 1080987066810892384)) (node (node (lf 7315365933) (lf 1098993765584617492) (lf 7315365933) (lf 7315365933)) (lf 6778560549) (lf 3408215) (lf 8855220874082240544808)) (node (node (lf 1548349) (lf 8707854084876131860516) (lf 1548349) (lf 1548349)) (lf 110016824881924623630630956) (lf 1116999920441557020) (lf 1117002670294368300)) (node (node (lf 1695945) (lf 891820484265033796) (lf 1695945) (lf 1695945)) (lf 8121147495) (lf 13423370292) (lf 1117015860944044084)))) (node (node (node (node (lf 4630683653) (lf 131954818023510) (lf 4630683653) (lf 4630683653)) (node (lf 48933972369429) (lf 990902974870650954) (lf 48933972369429) (lf 48933972369429)) (lf 8389615707) (lf 954870335869190202)) (node (node (lf 1368103) (lf 1062958370958917640) (lf 1368103) (lf 1368103)) (lf 139103322218709) (lf 3375389) (lf 9297933718055750565916)) (node (node (lf 7583686701) (lf 8117333094534983532580) (lf 7583686701) (lf 7583686701)) (lf 16040911015) (lf 3178861) (lf 9150666016837537234984)) (node (node (lf 175930450870304) (lf 7231970447087142141994) (lf 175930450870304) (lf 175930450870304)) (lf 16040911023) (lf 1080971124227833896) (lf 8855446056262632734764))) (node (node (node (lf 1663115) (lf 1008926169741606988) (lf 1663115) (lf 1663115)) (lf 134704470319301) (lf 68727731888189) (lf 138551888470140)) (node (node (lf 57727112224777) (lf 90165859352596) (lf 57727112224777) (lf 57727112224777)) (lf 1843420) (lf 3244331) (lf 1134992876326453276)) (node (node (lf 29140480991253) (lf 846766895805202468) (lf 29140480991253) (lf 29140480991253)) (lf 136905372803273) (lf 3219847) (lf 927836086473228332)) (node (node (lf 1026930679425286276) (lf 8117414167024857743410) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16443662547) (lf 981879287706239020) (lf 1116988373153185838))) (node (node (node (lf 6107389979) (lf 9298240000213807661152) (lf 6107389979) (lf 6107389979)) (lf 104576584825608357357895706) (lf 1139548161054703836) (lf 1117009268907638868)) (node (node (lf 8633913991695816810658) (lf 1062952873400696852) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1990819) (lf 3195205) (lf 900814494748737576)) (node (node (lf 67624059232307) (lf 909817290588504100) (lf 67624059232307) (lf 67624059232307)) (lf 16040943819) (lf 783715955829489692) (lf 837764093791649836)) (node (node (lf 59928551710789) (lf 8707755018878469062716) (lf 59928551710789) (lf 59928551710789)) (lf 136905641320661) (lf 109964250431534) (lf 119852807847988))) (node (node (node (lf 1351843) (lf 91265370996744) (lf 1351843) (lf 1351843)) (lf 68725718605853) (lf 8658034785) (lf 1135030264486920288)) (node (node (lf 12684992677) (lf 1099005860212703252) (lf 12684992677) (lf 12684992677)) (lf 15638241445) (lf 3391835) (lf 1008898681950601256)) (node (node (lf 8389107771) (lf 6936741474914936373286) (lf 8389107771) (lf 8389107771)) (lf 139104396091565) (lf 878296496611885096) (lf 1080958476085723180)) (node (node (lf 1843401) (lf 8117513256112264724548) (lf 1843401) (lf 1843401)) (lf 16712130803) (lf 10939449396) (lf 131954818023478))))))
set_option maxRecDepth 524288 in
private def p16083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x134435587f9024a1ebc094874b090a05f423384a5156e1ff2252c17d08420a4422384a50f9d119e3fc87db06ce0e9c1b787fd156a1fcc232846713da11c417d811b01460d1a3f9c7db04da09f43f947f78ff204a43a58a610ff204943d781290e961fdc03b87e509060a240e3850709421f3e3ed8ab909a31f3c26880d508e205ca530c04b0d550336066805b03062982278c4ff09e10e4e0eb839303d92afe2188171078b0f1423a4abd89b22aee28682bc9573016c0be806695670a2c23c81c68fe7119421587f294c310840b347db951a1f6a28ac52f09a913d627a85148fb71fe43ed812914c11f6e55987da837b00940de4ab7857e2ad602d826d052a019c3f9849f09fa2a9a559c6ab00ea05dc24387e515630a24557c1c70a22136c51a4aad822a046c1ce80e2955712c427347db8fee07fc3ed4aa9852a0afa553c42303ae097a552c43704d52a76024804500292a3610087da89a3035408c447786de11dc148805d083e075c22384d104bd152622384a5894a1522535c04700292986025874a8a8b15140e341bb860606ea037c06f071e07b22a3c32303951346268854694bf01d40e34a5d85460afa52cc3e908bd294652c80669493292c0e34557807e01322aac42b04d1154e06a8551873604622a7c3a10231153609582030ff1152e07f80948a8b111c29785068a8701c428a41c5883e071229ec52f08910de62a384a300cd06860d0837881530204054453581022a72296c1a114bd138e00c84e28a4b08a4546450f88fe29aa12ec2af04b910a62148a488a03068452e44dd86aa29820e2c2af14a1068e0d181c4857701e4292408b80f2022a068c07d01a1034e03e80d2838f0ab415d40a18346071a03dc07b0141024603c8090811b01e404641b3834206ca12dc2af04b5097e157825e83db0acc0f644db89ba136a265c4dd099501c628780708947143c25144ed8a1e13b227ac50f09e91346287850089631344258449789a2125a295c52d0a5513ce29684f289f314d427c452f8a8a150a27fc54509fd129e2a684a689fb153427e44ef8a9a13ba266c54d099913162a684c4884b14bc21244c38a5e130a158c53d0561002e29e800a88db154c23645418aae11b228bc54f08d914562aa846c8a27154423644a78a9611b2212c54108490b0e28b82c28913145416142b18a260b0a038c4a700e1002e244800a849f0ac41274251856209420f5c2b303d50ae615682b8856f0ab415b4a37846628da54cc1a715312a8e03b88e4950f069c5434a6785fa299a04ec07f0139025603f8094812f01fc04b4a578356295a290c1a30a4106fe0d381be95430a741f940dd81060372070c08301c1037e04180de837b069c0de41c1834e07020ddc1a70375083e0d6820e8157020405540e38106038a099c085026504d60428134842b06b410a4211835a0842052c0810149072e0d481ca826f021409b41cd835207320e4c1a9039107660d581d883b706ac0ed4a9783522a5a53cc08314f114fe042853e9477009451d4a3f810228fa54fc2fb07d502a605280a9063e046254eca6f01520c6c0ea44fb8a1e13ea263c535098d2a6e1cd83b695330c0c0e0437b86f60df41704a97864607320dac1a1036923ce16980a691cb0ab424382b8846b0a7c15f42298452087411a823111c508a64798229044a2392479c8f3047227f2109c1ad0425129626e84a484bb017c211820904b92a56216816e857b0ab415e4a9386360d32548c397072a0b82547c5090a6714d4299434986360d2204cc30b01312a364748a09043e280a24ec1a1003e016424e81b484270f2c1094a8b835a069c1244a8986fe11824f3c8e113ce089c4ed4a87804e0702542c321063e11d2541c0d502dd2a06216817094ff06b41094a7d861e00ac196851b8066140e28d84958a06125253dc42d02e529e61b2804101c529de1cf839d05c129d60ea81f1039929ce03f80ff0139139628184e4812b008c04a409d80460272538c30108b20faa24ec4e709a2127204cc027013110e616782d1087129be1918a5494db01540324a6b84b20ae2534c47b033d299e17f82f912a12996213847494c7105c23a4a618076034a17ac2f506e20dcc42442f58efa0dbc3d142ed85da0bd41788a0e85db2544176895294bf006c0d9802f09bf124c26f4a5d803606ca52dc0230131296628384a18a8a1282213c429084e0b8204cc07f0131029e04080a694af00fc0ec4a55810202a2529c42b053a1192528c05d04bd293e217820d04cd293617c835b0709292e26c850d8a1e143221ac43514930e5423a4a4785420afa522c43708e914fe1e581348a4b0bac0484521862600b40e344e3816213860478031093712ac249c53f0925123e216847480af138c247849b00ad0de60d9837909c214bc29044ad895a149424d4a43895a123c24d80588827104c23a41bf804a06fa520c39b0235025e17f80968a3306ac28c4a3f8636031c054451986ca01040ec44e98186262a25dc3a103e5122e24584e8813701fc04d40058a7a12ea001c00500060d4c06941c5861e0712246c48d0a3128ee17e8a3a947b0c2c1c54a3b834e074c0df44b5896a14fc25e44b38a7a12ca25fc52f097d0e2e03f809c870f0e2c163838687e710ac13343ed87e60b241f6408f80f2023a51cc08105a202aa51bc21b045623d251ac077033d) (q (ReplayFast.packedGroup 6 0x244a0d8c117015a037c0ae830b018623c407580f7058e06c40f7836b03be2c0c4d1436b858e06c45818887162625fa0d8cb03133d05761d3815d11e21dfc16381b1060e231c194c93703be2c9c49d41b1864a11c42398461162a1b720aec3a70b9217343bf80ad058e0b8c238830b0612030c58b84610e921e9c1b581b102ba130c17183a70efe17342e4847108c21e9c1b581b103de05720d8c9db130a0f4c1eb8311065105761b581df130e224c4f1831107a6122443140df822e0c9416380df02ba0c240d84441807a038408980ca82bb037c08b8325058e11c4230815d036325140748923160612d4065415d91e2030c18580ad058e05740748b1d023e2c0c4c089b1097222320aec30b015a0b1c4ec84e911322c0c0d889aa81bf045c4788441064a032c4a282c9058e037c49181371266057439c813b1185231e3a481790ec51a36092868c896b11c458c817288830c240618441118e12d4478c2c910d311c448444b588e2118448384b51162052443441ef858e0b140f78a79022a0e8a25ac2c716062c9c47884b51376052446444b582122bdc25a8af091e3288c0a488f0918f11c423082c91332231c484c13502e1231e4838149118d241e3a6817f0e71110618580ad13b213a444c82c7036226ac01e80e1020e12e20d8c1090971045e04a8117074e06c405b80c11656110407b80eb120a2bfc489444190e6110418382c70e9205e43b18b1f120e077c2618908888311c423087a7088221f236ec947083624fc20387a483630b1c2388b290dd61c4423080f701d60c1c49b891303be2c0c261893a822f02545908095128a0b1c238811701d2248c57f803d1222038408381b108c20c1c4a8887b0973006c01484b8836302545928944822f02544a282c708e21b84591846107d20c1c37286db12a206c408b891102f21b740b98a7d10f5130e23881ef0986076253ec029007a038408384b995e229f425c4b23812a2c8c4a24b2b824e1dfa594c6eb0e220dd43904b2783de295a592c12916392c8e37781890db52c86060887a963f11c457f8172963b06340c287fa962f11c41848461162d2c6e083811309ba248a58bcb170f4d2bfe1628afe9633044c3fb4b1783121d2258ac7a702fe1d8a589c01b161e2b4e0148ad295ff044c05340df8226037a08bc2c514a9035e08b80d690c70b94431454584e6151215dc01d05752a9e1188b0a93970c544e5439384ea2bfa048c2eb0121013e027839280bf017c553450f855a143a26ec07d09b928d62438a348ff303f43fc4b11823a04842be4b0f85d214022abc0250aad2c3611981b496170bcc0da41db84c2076a584c2fd037d2c1e1fd815293ab00f408c49cb86ae0be417048ff863a0722476c8ed11a204e445f48ed828a04ec49748cf919e050409f88ec919f233c0a589ca91a723fc4ea814b11a523fe0a0813f11fd2c165428a5495fb095c57e488f90ea223c09c8894960700f40714b0188e2117a57fc05d00ea019a55cc07315712bf623f8a38907309d441c449d80a204fc24e4afb877e085257cc3c10269298623f8a60812302fc04844998926126202cc01d00b1126e00c849a80f701ec2598490894b00842524af780fa03a408484dc89d7125c2754af5826a05d2579c22515b10ca62448328896f042425b44e38052138a543c30b150d2bc61888029017201ea56ec6bd04ea211a3efc2c515b91a9e3f086a704ea1f7a577c2d704292bb6184809c95d70c0c0df4ad580ee121c20f827303122b1c28a844490e32a3c206486381822b52016c02d00f52186431814102862182431c863029621c218cc31903912ba6215826295cf0d741c24ae586ca076a564cac9011d130e0208172896f01ec09684c3096d290e0288a4295c71ce40be868e8a0712cc03d432b8062140c1954ae1861e0caa56fc4df03692b6600d8ad895bb0b3c1c4435b86b6295a56dc2d707d52b6656981b4894b12940484ad7805600ca0d9cad303652b561d3832a95a7139c24b803294fb125401942e785ce101c53e4ad18566013c03842bb80a204fc15d4acf864602aa566c305020202720d0c2ef034112b617d83ee8577016425682ba81430c3c01580a095970c640e54ac9895e125401b4ac7831229a2562c421094d2b0e0bf83fd0262054c53484c509a52aae555808e822f020c040811695830d041db43c587920f1255bc3fb0262054206bc0d70029022e00e808a956b0c1c0df4ab387c20fa453b4411951e104224dc0330936024254cc43704cd2a361fe815490bf251405d88988a93060c2a447db83061f6a17ac85f05ea1e7a530c07500ba09d4528ca510571059e03a816690bf0bd442f83751089151620f854494730fe420646cf850e0a2413886ce8d8b0a1c14482810d8927b61b8836f0f011ff651c81348ff300f41ae80e08fef00f407044cf95020f041f7435180ba09e4536416780b6108c13a8167099e019a1a7c34f058a0d423f9c3a102351f9e1b180e28fcb01d45594447883e111a3edc36f0a911f3e279850a8a8b11e42a247af835a06ac132474b87fa054a381c05500d1133e25184ce8a93016c210854900cd035e06b81188913123424446ab808629aa2a6c0251531134603384a309b1129655581b488cf2a343fc81290e96012c35580730ff204943d781290e961fdc2a687030fca07ec3f381ff0fb6) (ReplayFast.packedGroup 6 0x1e7c0908077090e1cc420881770b92067c34d84d90a1a071c238826d050a117c1f4878a882311c42308465079e0fa41f1826d0f161e9412c84110a1d11260498069015e04ac3cf848700ee1e9c5958757050e071c28484c7151a1e4a034c6eb0db2121438a806902ee17240ce868700e6067c26c850d09461b74374844908b60afa224cb011266112236ec1c70dba0a141f486e48b930b2c162804714aa218a034c7150dd6121404982cb08e21aac3438073030e067c26c84d5094614bc26180690b92118423283e9089309b438186e480d30dbc1488449029601a238ac5010dd51b760e387e504da2c0437743a98dba052c09f89bb0752275a36ec90111920504581816911a90dd62628a8c8363049c0d841a1823a1ef206fc95d1176050c49540938342037c36e8715067a024c1a8c12912c9024e06f81a101261b7438a833b067a02b41a8437186e20dcc407435185f605dc09488290902288c41282bf06722034035886d06ea1ac4415807312660a540cf881710460d443ec4a239052252412b881e93db212c12b883c8e2b20d4094871490db0bec1718a6710f625f44b8895b0462276a37bc1290ded20d60948a4a8dbb024c0d080df10da032c16382c514b204a40fb83a3022621f40fb82c714ae032c16283a303fe0b24511830d13da1b740f083e907c62114425825910692966094896501960e841648205057e241c4f6c45b0db9259608e87b690db27b40d080df10da1c560ff8177024e1c46238871b0e2228d4243807709b214340e3826d05020a1c38a8a590e4121e64158375101921b60d0812713da1c2a0f0c1e112ca25440ee89768def049c08e86f6816f21b405b88789497049c38549ed82520682485c875016a242a43ec97101d6247238fc96f074e25c20f8c86110f9024e06f82c7058a0c2c17f871f03aa07c4049493388e224ca38fc71f01be0b1c16281fb01270e8c049854a8e3f037c18482c9058e11c419481350fee1c7c0ba845f00d6065a3e2c11d0f891d7e08e87ac888307dc1d14339874223fa049c09301861d7a194c3a1040906860d0833908820ca24f1c26d08bd0ca606f832903420ce416280cb02ae1e9405588938eae032c04f84710226224c03980770d361e7c52e86dc91270fec240874902ee067c26b84c702a22adc09781750ec50ce60d0815911260ce43ba489383421bac090873101be11cc449895987c6106a449c2cb05920674449804710c5140609586da875305a4581407b95ae0c4c03d41e383be14020d0c1a103c60cf419c815883c7068417d80df0652258406381e307520eae0bb84710e76049439383a10ebe011c0ce8693040a117c0398295053e067c3b8876d06a31364251835083c7031c19d80ad05f60b8c533887b12fa2444014873b0eee0f6456c41a181be0ca416482c7058a25641d580cb13c625e443c81f70746044c49086dd06a6288c21d8979061a253c22d801b12ea078c0d049e38756032c16482c7058a0e9c43d81f70746288c05682c712a2006c4f680368dbb0b2444943ab82ee0b1c23983ab12f21b744a78307083605621d5c471074e0eac43d80c103fe1ba42618077146a136428681c704da0a1c14086ef14b21b924acc0df0652278c1d3887912c22564065494980ee25224acc2c9024a1c9c4ac8a23860e241a4acc3a705c60c344ac894e93e307c40e44959815a0e9c0928727074223fc4ac802b03660dbc0f1877908b625d24f1c97913c6032c4f8895114460e844844a23860e032c16482c7058a241c1d149f190f60304163801b024a1c9c1d088ff12b600ac01889ed8922001458d8a5712c9278e4bc887b01821b7a4edc02b15b12616092872892c70494399496182561b7a431c0150ecf00f408a46d9824a04ac36c453788be0a9434d436b86d614da194c86306120ca43d2848101be05dc16584710ece117c136806b0d3601cc0cf84d90a1a128c0e380670f3e017414a879a929b2a8c5258a349293121c55e8a3492670a7c22f4909824a1c9a483c4710226224c22f806b15ea065a449c11308e22bd40cc4425884a0b0a431c0950126030c16382c50ebe0e8c09281f70e4d1d9e355819c8ebf0b2c08a803d0d56013238fc2c9058e11c40cc819d0086038457a432986120bfc0f7c4730835037e06f81ef06520bec184894301ee0c1c4a782c7164e258c0ef873d11e205e43af46dd964e130c0ef896288830cf43ba432988820ca2244c3fb081d0786244894d03c22522244c1df03c62582220c47108c203dc2204329891211c423082c705c6250c17e8937065203ac489803d01c2044c48286dd015a0cf44398029025220ac1ba81b3803606ca36ec129024e2ca2194c329067a17363ba877906de1da2194c3290f4e172609586ee86530bf42e482c706521dfa2e4c36f098704ac370448985fe130c07b80eb091226a2261c47108c2130a274ca8f0579130e22082ff13e211cc26187a70e920f5c20d87a489870bfc04a80c3024a130c39a84890229130e4f8847306de1cf41eb841b13d91226163848883df037c0f782fb061225e20f7c0df03de11c42308b2501be07bc478847108c2057225ac3ad081e14cc294448991e22c0a220c8f102b90f4e285836b8a560eb20f7c9ef05fe25120d8c1290e3d05764838117831205e43b340df864a0b1c08b80df02ba03dc07581b10882))) (q (q (ReplayFast.packedGroup 6 0x1d241cc84e50a6e1e9a25ec28104a62a8c4a6850902ee131c1038a8d078202d44478748882301dc2438471071a095c1fc8949057a05dc28485050a66129c51c83cf087a1042258c12b0961081e1fe847108e613e426382068963130c1fb86e90afe121428084e50d561a1a23cc143125d11de1c2846088bf1de423b877086ef0ddc1fa43f78106020408a4207849e1d2c103812f07990c2622d83ec822f0e14001c11700060e6c184811d0402080c3da4309822e000c10082030ee5045e18481270612045c001839b090e01dc08e83f70762055c23387bf030a117c3e48aaf04da0a0458083e90f81117e1cc846687ef000c1cd8309023a045c23986f908be0cd4378839912b212c2184c11700060e6c2398309015a04841fb83350e521c8c1cc89590e690e6603b8487050e29245634309822e000c100830902ae1dda184c00304021b7a0a8c479097d045e0a8811700060e6c08e84c082a3045c00182010e75045e001839b022e02b4100844900060e6c08b82010751045e278811d00060804278811709e601dc1be847f073211c44a482bd02ee061c282846109de0bec18484bd02a2032a25ec68714a612f208bc00304020e6c1638471022e2524279c2570edd045e0bb81170fee05ca1d5c47f07b20a041d544f180060e6c278820109e60df423f847100ee061451a807909b2096428687b1038e0fa44f144f3873608043dc846d04ae1eca278c0030736080439344e580ee061c55844c184021eaa25fc287056d12f637186e1009e1b9a25ac40d07f61d421c9c07511ca141c2508392896312c408e81270df512c639a81210ddd12a6416881b07b21f72246c05f09e2013a223c44710f90f6e1ed846688db06344a4445f824e1bd2224c127023a1bca223c0e701ea26da220c18912990fde37681210e650fd643a80bd11510f4e1d486de87a302f40578882875721c415b43a982421c9a1bbc0bb12dd0cee06080b50176243a14ec29d04d10cb63b38aac83e3234c19d832d12f5028601580a109d600c2034c06903e10cb60a1814b12610bf623e84b48007000c19682fd03fe20d43ba432985f20c3e54b81d483db1f2c4028079830a2522001c07903da000a107c487155d01e6001807905f20c040f7407980f2000c18282f901960cb4187811306060c04164847106520e1c11a82bf052a11740b9820f101220a43ec881702f60f644f3435589060af21a9c483056d0cee46988c081bf233c06f432d82520c3e03c800305f20e84180847305fa07fc3b583870ed20c3c20d8776861f0b1c593873b061e0afc14f876d04aa1dba187ca5d057e1a4c14a845d030e1dc40eb89e085fb01e400181ed0651054604f838d055a01dc4a482bd02ee142428288f1098e14cc0a8873702f21d3a0a8c3fb094e0544206813d02be1ce20f6c30305f20b2c1628a74829f061c4a4407980f2024e0a786f70db204843984079858a000c18282f900ab02ac0654003859a024c00180e701ea0154056808700f20cf4065809f03da111c00c8037092612ac07a80870196027c0738447022626e400c8091059204d44ce813f119107b603c82c7058a110203cc2cd0126015400180f501ce01e40798087058e07b406582fb067604a441487d9075211c44f9846107ae20aa0f6c0f501ce0e8405682e3013e031c089844711fe26e400c89b502bb00dc24b851d02522b82096c02b011b146c570407986a2000a004c48307a60af2001c2cd00aa02b4049808700f20b1c17182c5071a023419e81ff019605743cf80d302ae07dc3d281ed07461e1423f8893020e044c44c812d110e1304001800882bb0b3402a8093010e023419e80cb05c602b406982cb05920b1c162847103ee0e8c0898a75060e241c0b9846102ba22641d38896858722a41d388aa856314f426a41ed82ee23c4463408d8eea0b3404640d380322b22068c1250e5d02360498055011a031c19d82fd05f61ddc23e8055015a024c171847101a21da41b7877907561182068c0d111622274010808f095e13940da82311155034600c84e3011e26644c784af09ca2a9c4ca408d824a021c06580ad0e4e0b1c59382c513e2027c1718113011a0e9c068888b1146137400284a9011e007443340d18032023c25484af000a1254018802b13661374509408d858e2c9c03c82e30b620344223889f115e22941aa830f09ba12f400284bf091a12a4161808f00422274183832d011a0f4445840d18032023c25484af000a1254018802b136a137450a400986a600241bb40398a661022004c0050566137406980d1001200e421081ed09e611b41fa83f70561111e446811311090c4e00c80211111000e28f8523000a12c4001808e805b0c4c016441188c21e9a151c073031e29a20a7c6f70db21baa02ac055024e053c15181ff0e150de602e8379088d0a8e0948054829f0154093809300aa04a4079871080d3021c430886b027e224202ac09300d202ec163841108be048439883a10f0a01542e4869b033a1dfc52b8749057e0a5414f879b08921e2a02ac45f0822024c03480bd08e2053c23084650e920bec1f482a30f161a6c02a818711b9053e22f8069012602bc23887a70a1e1a6c039818f14d2135c26c84c709462cac1488ab90ec605c4097814f0ead143e16586aa88bf04ac034444983ae01544324411812601a405e84490256) (ReplayFast.packedGroup 6 0x214c1fd8481108a11c4239809d0fea07b42638533035e2a343a58255013e04bc42881c3064a102c1e7814302820f34106885703ae22f20f6c67909ae098c35586d080f3121c21f800301a210f4094839d070a0fdc03c82af08ce212c27286ab0dad01e624383f7025201e412b883d0fde19a427286ab0d9101e603b8487025211c415e85090a6607b403c894908da0fec0bb87fb081a0f3c230443f81a204a421e87c501a204a408e843d0f8e1eb403c82570f850eae12c83aa887b000c1cd8397013a0ecc02a43f581ea26aa15cc7cf05710f66122824b077e0faa1dcc1ad034e090a1d1c3cb04910dde1b98a0686eb000c103431581d6244a157c1290d01034e09481270b3d034606881570746034406983b882bf0c541a540d182be03441ba87a482bf057c06880d3071a0ddc11a82bf0526080c39887a70f361dfc24082af083e07ec3ab878507f613d4027437780060ddc1ec87730ede16cc2d7875103ca2a421ecc20106ed0f4e04080ca8747034c10083d286ef034406980030f3e024c3ba837704ae1e4a1bbc7930eae07dc03b847f08e21d241bb8325062a12241d185390a760d5c28684db154628d4563826d02ee11943d343778386027c5468abb0991079e1bb80c107e9057e0af820303cd098e0398187033d079e0af80d103cd057e131815f06eb08043bb415f84c60dd40af825907b1057e131815f07b308043b9415f84c60f6439b8003072a0e5c0af81e50e850f66131837507b211fc03b82bd0a1214cc10084b48847095c3c3437584021db2193c0bb10fd098e06880030f3e1e943c5825908e21d2419387a70efe081c13143278506110217ec2d105ae0e8a17ac2b300be108c19342638f160a044a68177118e133c230414f95c6061c0bc869081a3034c06881ff1211034606983a50126055c069825101a603444b18263029e0bf41ba82f5054a01b40bb894886eb0f5c2418375084b14e4286841180ee0af20a7c0d304a2034c4b1814f01a6034417ec25705f9053e069868d029e0342131c26301a60e941dcc1570125098e06980d104a2034c131896304b2120c1ec83b90a720dd21dcc50d07720d4a1bac40d07f60dd21b5c47d07ae0dbc1b5840a87730a044c2418180b606045364375824a1c921b4c35707050d561b087f6864f13fc28b42fd824a1cb217ac1250e690b0e18a834684c704943954251824a1c8a103c3570709034e20881570736034c00185cb0b9e29dc3d287930eae07943cf81e783fe1dd20f2c077090e095c15e81af0a11034e06981570821055600780130099034e069800307ee07fc0aa82bf03ce291c14f83a10b66079453b41e78ede1ddc12a876c82ab000c06981ff07ee05541d085b3046a29dc52381e58ef21a4c0c781e50526293a0aac0d303fe1ddc06981ff07ee16cc35580030822034c23e839b073e07fc1a3876d0d261da414681c30ea21dbc04f83fb02aa132426284fb09da14c41278489081a08941d381e683cb1dac349845f0ed106be2998207079e28e20afc5a70b4a0b82069c41102ae057c3b98411090a0e843c182b300060e7c1ce84bd073611c41c684730f422c9c3aa879107f60e1406982550f1206bc19281e50f460bd41d685290a4e131c29984a702a6102c20f812f079e1e6410683cc83cb11c41f08461160205dc035826d05321a643cc807300ba13440cf41af87360e741c28755073e12f40d781c3813a032a0d7c77d0f220e843c185c707360e7c238809f151a29d426484c5035e13b426981c305ea0f842308b0102ee01ac0cf80730d31070e0f281e703ae09b43cc820d04c5034e1c6815f0f4210443aa83fb0efa0944001839f073a12f43c8839b070a0ee424283a10f060acc0568471013a070c3c480d3064a0bf417a83e106aa1184580807300d61a62069c2c301a61c7a128c32706da0bf20e1c74707f60acc2e085c506ea0f6419280c714720bf43b38aad0a7214c41b7836906da056c27d84a7049e094410481c308490dd63a3809d07b2032c51c809f06ea14c21aac471071a081c26b8513033e05dc23087a305ea10f40c7841f087e1a643cc829b1465057e208815709060e741cf800308e20fdc1aa847700ee12fc3ca8759164e1e04260815f038d1306144828704e21a743d4829d0f39057e1fe82ad08e20e3428485050a22131c25384db0e9628d4097815f02ee13c225fc07707ee120c1cd839d08e2095c12c8787164e0e143bd84bf038e0a2414382710d2e1e5c14e878e897f01dc16e851109b628d425f8ab30e862b1c3cb44bf82ee11c4230879703121d0a23bc4bf05c2095c2de4355871a11c4001839f073a0e6c26084c300ee0d54284850509060ab41cd839d00060e3423b879507fa129c26384711292081c3a581770782057c278c1710ec911de29982ad08e20e341fd84a7129210340bb83cf087a081c23b8796898701dc1aa85090a66141424182ad07360e74001838d0eb21d4c1fc84a7070a11c44a4840d02ee0f3c21e84610eb513061fb8483055a12fc17085bd0b5601dc1fe835512920e14284850502ee14cc253840d079e10f423085d6879702140d683cb05c112fe2e885d305c112f62e185c705c110461cd841103fe12c64b0877488230e6c1fb839d0742000c23884b10b9e1e14375879f14ee0acc2438a5b070a1dfc3c984110f4a1d5c25e878b07be)) (q (ReplayFast.packedGroup 6 0xc94241804f0c96017c28485330912184a02fc4830821013e01c84830352069c0ea8009068a0c9415b82bd06a6142c29583d5075a013c1b78684809f06a40d381d500120d1415b8039064a0af41a9850b0a56120c28384a1035606b4204804f0cea2a9414c8aa10c4a197c2bb80750302119a027c2bd06a61414277805f0be2013c0fb865280bf0af41a9850b0a56120c1ea83ad06e6174c28284fd07420514329805f0c490f561c8838f07a910260d381ab143e28142f781df0cea0eb40eb839107ab194c1d085f0857b09b414382710d0a17bc33a42b78072120c21282b707f60fe430b42b78352069c0ea83250072120c207415185e62b6201cc1a9034e07540048343068a0c940d581ad0c921a042c981f703fe19443438679007219cc13881d7056e22844fd8a1b1422142401585330d82102201cc1a9034e07540048343064a0d140ff86790d0e1a042c98649035606b45528623057a15cc14e87af0d060a6c0a8865d0a120f5401c42bd8352069c0ea800906860d140ff86790d0e192403a82bd0a0e12842cf46c185e62bca2cfc2891571164e1fc8668801300242bf820101a50026165800f013606a40d381d504020c942cf81f703fe164c2cd838f129201dc0bb800906ce041426880d5009616240be855a8d57069c0d6822914121a6e47d822714511a46138848c852b0a542f7414585ba03540c88135152904e60a281388d1b06ac0d6861b154a18ca343c6870cf6120c340468788fa11fc33c45ef835606b4574428f8bde0a3c14586588bdf15a4141856e852f0a5c3d745e5868a12f21dcc3e507710e861d081a9035607ca27fca25140a08945174451834e06b45128a05044e23e20a4c06d0ad1051e16282d1065e13fa09ec8df128a052c4f9413b8276051c09c413b8276231409e88b4827704ec0a489348647114423a428184e20a2414086c0810f0c8c04343598b3a04942c0435786ae0d6423a45d7812601e408d45c991f622fc0a088d089db29dc27682e08b8f0d5c276c35d02310f8e09381290e350bc61638ada85cb0bc4276895105ca253a1eec3dd07c60b822e2c021155606d22e0c7f30a3116f61bf8104894b0bdc252454986ba03f4581446981a20eda043c08712a5060e16882c9068d05160a081470296232a09cc139027e05144e2413991c204e446b40cd852215240c18367093e0334082418380b6060c033437984fe0de20c0c28d0301076e12581db0491059623481648b63045408c839f14a916be16a82cd068d021e0438323138e04fc47444f385d213ca1c0c2d905960e0228ac2cf058e0d1a27fca91076d13de35a8837051620ca1f3c4ff09ed0f7e1f383df05c110f603a8a508117111428a843c803b022c00e8a428b5710dc0b8442f885e10cc17045a7859e0e12270c019009a03942704583804e28f204bc0c9012d151624181c6841f01dc107454180822b92254c1fd03922902191c4a90296050446641c9864607220b5c16b0fcd12a645c814312510f1e25483c70fa20f5c40c43db947e29021e3c3d507b50ef61e383c308e90eee1de83bb08e914f60638a928a6f10b40ba453185f20d1a294c40107fe0b8201bc37f158100d61ee841a800300dc00080348673151c19c811a8a4f092c57d82448a47148c3a081790ec1148e0c2817b0f99147e39d81890ef114760c2818d0fb9146e2d785b30029145e16282cf0705144e078894288ef021423b450f86b20e0a280c471076d11be237841a89f711bc226841a89f30cd41978426811b00ac1d382e50182023227ac017161913b617b84ec89870d9c26144cb80362a9a048c01901210a76215829c86bf0d7c593431d897a0c7218fc31f0996209c1298820899f2b7442044cb863e0964267431f902a206412b8810817f14941148233043623da05cc4cb025604843db40b384fa0a2442740b1816602e405f80b1132d029e18f80a687a307444ad40b3910221dc05988ac817325d405c890c8677042425c40b786760f4405b44f385e625ea278c01705cd13b617782e912f10bc617582f105ee283225cc0b90971134626884e9825604842f744d18b3e04942c144cf84aa2072265c6f3024a1c2a097c113025d13262648a07141e087450044c98992086c1188a2c899328c41128a26898b00ac014899089870bbc17644c184ea20c215cc2b9009d12fe00680110099018e2518062897b06a40d381d4856306241588262896b136c13144a788fe095c2748afc88ef04d416e801488db0fec098854109962c1a158c2910561033626680cc88cb01740f2445f8bca0052220c48709c910fe1808380887b12040cf440b86de15121e6c01909c10f061fc83fb10050e8e3ee87d704e61f521b0c3c107450c7653a831d03a90b0e1368b00855f061c359420d852209fc41f41ed83be0bbc0d941e580e6061c2688262838711c405541b18ace061c2fb407981a204a409380790006070c1cd83f70362034c53b81ed03fe1c6c38b81e50e0d07b61cd883501a1070e03c80d1012606be1008448825f0d84070409f82621d2a03cc0d10252000c21e807903fe0b0c097839d03860e1404e809f02261ffc3ec88290902111c40f8a8d04aa131415f881709a60a8413186b0825f01e421e81ff06a20342055ca85015501e621e80d1000604a421f83a1073a0fdc59380790cf22174426880514ee) (ReplayFast.packedGroup 6 0x6b4071824d11ea04fc4b340e391d604fc4ab40d5801206a40d689cf049a2722069c0090771031603a80c5011e094c15a8009034e06ac0d682430cae2a942f7861f024e17f45618614818b023c1298009018a17bc1f28656818b002416e82cb034e06b412283f0811f00240d381ad011e091432a408f8012054406240678012069c0d68061946e239c10f89fe8027023c06a8009057e004c31885e505a619943d786630caa09bc52a85970596003c04d80b1067e04ac334401380120afc3d781a7035a004c1298a370cde0824471822f13fd004e00480d500c20b74165800f0292185431685e50b2a019c0c981950c3e04dc2fe809b0b7204c4044801280cf0354316806f01aa190400487af0cae0afc32c812704e6019a047c0d501a6023c0fc80e303fe1962071c1f90012095415f867a81ab00240d381ad0489034e00481eb018b0afc332408b8432238a004c009018a18dc062808b04a618b4136848700ee071c28884db0bee083c56381b1054a18fa062c009011609b410080c50cf2060406986870cf609541fc86590c8a12f419280e30c0e15bc1b5867f0532119433740d38bca04ac2cd40c584020024045826d04a6031432e860b0c92083c220839901fa0a9434140c58116095c062864b0bca04ac2c840c5818a080406a85e501a604ac2ad804b0afd0356045825703f2038c2bb40c58906022c12b820104da018403a81550a8a141c25080c509ca119a062c2d30bca29542688115157204ac06a85888013080c004408f8c7a09543164009818a022c004829f052607fc0fd86290c660e0431c81d702b60402004c1ff0c5a07fc0048567018a01cc0fd826d0c5218e4242808f0c661a3414a87db0c7d023e047808a8013022c0ff80c500c20a5c3198145011e00220a2c1ff0c59023e0d581ad0412075c047823311dd03160ff8626811709b430080c50cca121c0a281eb0cd6038c2b5808b03ca071433640e385ba0b2c15280e2811706241eb8481035606b403981e50116017420e826b0cc507e612982570cbd07ae32a82590cd5078e0f98204838b017414c866283030e3c1c8864f074217aa0adc36f0c7d023e0d381a9035606b4047400982b6159c3148a5d03f2002431f415b8c5a0a842b3415184b219ac0a2c631097a0cfc1a286690256165a093c67f04a61982037c1a703520cfc0ea406780ee18b432e85450a0a13bc27e812703ee19340378066824f075c0fb864c81fb069c0d6856f04a6095c2b4857701fa15ec1f2824880130e040d381ad0c720dbc00484c8820306a40d581ad143a093450a40fd8312158a071c3eb151503160ff8630811f27e412689f480cf097c12d846b049a07aa02fc41f08f61112009c1a9035a24b4126892a80130b741658a4707e10016002862700120014165801305b2069c00780670a36017c31c838506ed017e009800f000a019c28d81a7035600244fd82d900be18a40eb868d02b6038c4d78551019e177a033c0050096159c033868d00b6023c1018637090e0a240be843c811f00240d3800500be019c3198639040a0a5431f838106de281a033c005034e00240d589fb03ae18a402fc3a103fa177c092863880130014313806700be001400982d9001e06ac004851b0252047431c85df03fa154431480e302b61a340eb895f01e62782004c0050096159c004817d0d1a031430d400980ce0024056805f0026003c0d4808e818b0014025856704fa01cc0628067085a001416e80fd0bbe04d454140fd800a049431c820303fa18dc314848705710316002863f01ca019c00480ad00be03140c485f6818b06b449f89e505ee171411388d8811f24fc4ee889505ee00ac2704067800a05dc062868d0c36023c07e856702aa01cc02e827d0322019c31f849f08f60de427e81df038903160028627000a03142b380fd834e06b403582450c5a0adc22840c5800a189c02d8177000a03142ef81250c72080c31b8487051210f2062c06102b6065c00283a10c520acc07d8551023218e41c684850c2218c410283fd057e09b455c82f5093e18cc56282950c7d002602f80050b1a0024095812711e618e42d985510aa6012c30d856702fa03ec49f80bb1129017e02f82cb001e0e2c002804b0361023e002862680bf023c00281ab13c22b3402f89ea811f0b2c539405f83be189a027c24908b6091201cc2ef03c5002648580af064d001600282010256049c2e784e9009615cc0ff8679090e104428884db12920a8c0be8683028a188a002c1a9034e075400483430072013c02f80050702023c1b781ff0cfd001601c81a9034e0754004804f00be04a41a28005011e0db406289f7113600ac1e680c91295031616e82cb035206ac0d681df1142286c508802b15b2085c11283ef1441023e01c81a9034e07540048129024a22ac50c8a070056006c0188491092612cc255802d132a03144b882f7011d001601c81a9034e075400483430252049416582d903560e1408089f713f6226c01580c9129600640188491000a137407e89ae82030b2c0d481a703aa00241a182d9070a0af408081a9009e017c0d5895f10ea25540ee802b12da115c0c0815112e50af601c81a9009e017c094802105ee023c2e284af092a060415b88a715ae285a15bc1ab035a07741108a1a8303115c355405f83fe1912027c0390352069c0ea8009068a)))) (q (q (q (ReplayFast.packedGroup 6 0x8760608ad2843317341b88878841305cc0b8851907962a920fcc043002907ae1de821483631b3c0d841e585a20b241a541d984b209543f641d78fd6095c3f441c78fa61f5c0e2c25708cd00ce24b803280b3126402c41b5849a14820d8c1ad0d7e09cc35c41ad84ea0a2c42141ab83560a1426041ab8d7209bc35a41a985ae0b241c241a786060e120c8c287041d060603f80810832032a070c48314bd0106020836501c105fe0c9806c8287251c0a1892682fb010c0a04175877e08fc53f41458636020417d841307760d8c0924033802e00ca007c145001d001600284ec82d700141ee4147800a051a0b3c00507bd0596002842e82c7001427c4161800a14a20a9c0051395035e00280d682a3001453b414d800a2a720a0c00514d504ee002837a826300145324127800a109a00ac0050029049600282e08203135c26984c7099a0402008c07f0102004405b41118c7618d412b862e821f0bbc296408585920212062c22d018904360ba8358821705dc09d4105840212a2067c2f709e500d61ff8034802700f400940b38bc6117a042c2d106c101c614680b280cb0b7c53f80bf0c55004616f82cd08320faa006c05f023a02140fe808500ca01fc04185bd00ca003416d801103b20a74038805f0102020c2da85b70b7e075c4d18109130d0216042800d009604142e5408580e2020c02f8085019e01fc489800d00960b3416d838507e90216042808300ca2a54006805f009604742d64105824a017a038c105010a020c0328a9500e205942d6407182d60334082800d010a020c0328a9500be004416d85ad0b96080c0fe85c30b6e07642da829d0d2201c2082c04b001901c608585be801b12fc006810b020a01c416682d503fe055c1a34105820a12fc085805f020e0d6403f83d2820b12fc056800d021601fc04080b700e30b3416a8180801b0034042808300ca2a54038856502f21582038c0850106019454a800d02fa061c2fa400d820a020c032807f001a16f402f81250c3100360828153010a020400689830262041402f812502161822006c00d020a01c403b819100be043c08882ad00ca01fc0418161026205342de84830c1101c6082805f00e2042e0938064820b003408280e901ce069a082c05f001a042c042808300ca2a542d685c3055a2c440a884870322058c0ab85a90b4a11b42e8400d8282019402f807f010600342e1810506fe01c60928676801b05fc032807f010601c4082837f00be00340be81250ae10036243806500be0b34041800d024a15c4323805b02ce0a2433889a7087a115c14c89ad0cb60704118899e80e305040bf82ad010a020c0328a9500be02042ae815100ee121c02d897f021a01c426c819e82ff0504042808300ca2a542d68153810a020c0328a9500be01fc082837f024a18820a0c0e5097d019603280cd823a017a032c085010601942ea80cd02da054a066c17f00ca055c16f82cd0b4a0fac066814080cb01940bf41a780be01fc04080830359019616f82cd00ca18340258579030e03340a0816f82ae0faa0a0c05f0102020c0d3406580960192066c19100be01fc04080830281019623d807f035606a4039806502de180c03a85f5019a17e20b7c19100fe020c082805f010205bc0a0c141035b244c084890482df0a8c26a852f08f60d9c158816f088506a60d581570ac2017c16f82cd0102020c1f581a90ae906ae0c4818f0ac105be0428083083a10840b7861c83530f5c0d3c98d021226b20c8c05f010a0204041899b0212260a0bfc05f024205fc2d0857d0b0e11ec03f804b0b1e156403980cc830307fc1a5417f810a020c0b641758242017a0b5c11f00bf0fdc02f414d82c605342a1416582f216920adc537032d055610a824682a705fc2d6415182a215740be85ac82a305ec0c58564828b0f9c12e405f80be168c0a281290bd905160a282030bd2083c02f84bf040617a42f0801105b60a1c13885f30bce07f40ec829c82930c544a2414580be168c0c285d880bf01fc025855f00e6017c0a285f308f6063c03285e70bc201d406685dc828b051402f812680cb01fc041810506ce0de202fc5e1028a05240a8804b0abe121c02f85f300ca17742ec805b03c9017e025843b0be6157c2ec819b00be01d42f341518096157c0a282890293080c2f44065810a020c0c88a9480bf01cc56384d50a5e136425184d7098e063c02e827f00be01940a185db0e96178a02fc27f00bd05162f68145025616020a2c04b0abe178403f82cd01020b540658157068e17640ff84410bd1049e03f80830b7904060b2815281fb170408a40e382e205b41b187f681ab03ac25b40d387620eea02bc01f00ae06d205fc2290a4a02fc34d40c5846208744ff408f845a08ac10c8a0280eb0214041806f886e05d2033c26b04ca10ac155401381f605aa007c3fd0412093a004c18b072500160028009034e06b41228013001e002415f865900ce01bc33f4067801e002415f8659002615bc2f7866f04f2019a037c28f00cd003e0478009034e06b41298257001e091432f400f811e094c0098009034e06b400782450ad1003e0478253001e063c0c3860f01a617f2007c009034e06b412280c504ea003c03a808f04a60ad4316812700de19742058640801f034c04782530c5a179416e82cb001e17f404d80e3026a0352071c0090352) (ReplayFast.packedGroup 6 0x7c43989451286045c00b808d0a8e24e200fc005005a001c072801f008e039a00fc03d001a00260be804c800b002c0728005148203ca002c00700160034072800505f20ed40108207023100160038aeb0032002c00f800510e624dc4a1801b05d203041d2810500750016005801f000e0e6c4ea800d01ca154410185c703fa1524069814107360034019837d091e10b4190816108c60014104826d078a042c0e387d50d4a00243eb401f800e2bac00c800b01ca171c01c8385116e21cc49b89430602007c0608947047203d45854039801603941ba89d5001a050400380e6806706340c586b2800f0804003402d803201f40a44007801600340728007005a009408a832d0236036c239800300f20e7c51d841b02ce0702018c01b005202f2016c0330016001c00c810701fa00b407b8873126e241449d8029016a07b2016c95110f6244401480b5003612e40188979092212cc01683d08067001c00580e501e5001e00c800b01ca001c019803910e6251451d81cf022e250c49c8017011900e600c80f710f628ec0e7811712f2256c4b880170182028412682e712d205d44be40338b8e069a003c0190066001c4398945126e03ac48981f70a3224ec01c84e7092e015c51f894280af030400040078066002c00c80e901ee248c43d89510226006c08b800703a225c44ad802b005e125c27384cb09ea25f41718145018e0d22003c0f70316254417289790182001a019c1f7001603942e383290709001e4b8823309ea015c27380070065045e00c88c301ee22da07ac4df0001039e09480e681e70dd408d40e783161ac205ec03103661244160850280430be41ae81168033002c07980f5003202f4073898b015e04e44c587f3020e008444c802900621244259802d13be074418c40e7801602f407a80f301ce00644d58131027328ec4ec41318226226442f81a1026204e20d0c2f703a227ac4ef802b15b208cc46f4131828a0bec29e40bd81ea03cc0738019135600f400680bd13b2009400a40bd93de02f446f81390262089209cc21f11bd04c609f8af913850066098800b00322902069c30101a60e2200cc0e5003204c42a4800b07360d7400681390712123c1908abf024904e6098820104060c041be82c90032152409a80f302e204e421b83a3041e1f5a069c37d01a6112c1284117822e0e0a0aec129102d045e089831b022d04c600c80e50a920e1c0d481351501045e1a3807b82c204c200cc00b0aa2002c07285c7022e0462005c15d0016006407281a100f603a407b892306aa1fdc01e80dd06c6298c16782d7080610d203dc019034201ec00580e5128a03ac489804106aa1fdc49d82cf058e0d8c531834d0a7a02b44828873005207b45848936834305741da800a82bb0d4403dc2010016006407286f7015a031c03d815d01d203dc43d8923122201043fb802905ae074c0e8895112e2256c084801b03c200c424884970916139c0da84cb12d225f411e8a7e82bb01ec005801901ca25140758913008224ec0e9893703be042203dc0190dee002c06380ad01ca1fe403d80e910de240c01481d3070e057448e8a4d0212006c48c81dd0062247c24b845709ce132c49241098252068203dc01900161fe406380ad10e6241448980290212074c0e8815d1272006c03d400b8032039400581a5039203a407b892306aa0edc1a841c98032002c072894501d6244c3fb82c7008224ec4a18873034a06fc49b81df00362c3c046821d06a224e448281fd0391069600c800b01ca069407480f712461fdc167805504b5069600c800b128a250c439825b01962b3c49c825d011901f607480f71245002e00c87f900162bac0ae807d01d2248443782e90182006c1a88449074a032c0fe81c9025a245a03ec0190ff2002c575815d128621cc48982e90182006c19d8351120a0e940fe81c9007704b449c400b8ff2006412d80ad0196002c074892110de2b3c48b803b0a9a247403e891b049a028400b88b280fb08fc45984f1124900ee12d80cb159e0752005c0e504b6032c05681f706b608040d487f90032250c4398913127601f40d2803b159e24e400589370a9a24fc105893d049a028412ec017116d082e11f88b709e2251a005c02b05d2006c0508ad90062085c248800b041629fc49e415d926e03a448a413d80520c44060801b05d20caa00cc0e501e6039c07a815d003209744d583550fee0b3c16382d706c6298c29e834d131602b444c80291476276417b849b15b2085c256813c84bb00640ae83b506a1006607980f504ba27bc44c815d00320bac42f835108920e940fe80cb039204b44ef425d81ce03cc3fc89a902ba2bac44382eb017a0c4c1a88449074a07f406581c9025a2682118c48f0fbd057607a80e701e6039412d80ad02ba031c19e8343068a074c0e8825d0ff21fdc44c89d913d60b5c26282f715b2085c11883ef13e509764d5888712fe267c4d281a900520bdc56c821704620fbc4d6415d84b602b407a80f3019609743fc889913de00641758acf02ba277a12ec25b015a039c07989a9110e0bac00c8acf02ba268212dc2010ded054e17e815284a32a14092424f835e1bda122c2510e9108b61e2813484570594134414b8b92052c09f89d084531ddc3b782570ee5050e09c8143116d089e17b849c844b129411989ea843f27cc09e82390949)) (q (ReplayFast.packedGroup 6 0x8600885988027019405780a10092011401080af002605dc053401386fe00dc1a08013030207ba009c341002503960068108814302bc0248045004205dc05080a7929208040578049008a0ad40888014814302bc032810301fe012c0bb83411582032c1ca839703de02040b380f3041d0196057811300ca03940ac800d02c610645444065815e044c07d854b02b21544053833f16120ecc08a8419082e298c050842b03d6090c0324115882e058c23a40a7815e012c1bf83b7014e02dc08a858f0ab211042c24115815e0dfc00940e5815e0dfc1db850102b20e541cb80e48027051c1db8395002503ce15a86c501e5044e0ac810902260cfc02f81210b15044e006817700fe020405b85a10322163a087c6a5031e1f72084c14d015d03ce27b8283050a1afa078c10901e502be07880af00060804101810f0eee1cec3b987510ed20fec22083ab0d261db4152817f0eba05e41148948821f055c36f40f18006080410187730ef2147c0784105820a1d32057c0af015a0562068c00301a102be05680af021e0cbc52a410f815e02b4087839b014d043e1db810f015a02bc2a885c7160629542008230821f080400183a8815f02bc0018a41067e0ea2057c003016e02b452d830508d100160028881015e21da084c693030e1cea082c18f0d1d03f60c481870d3d03d607e80f50f4209543c840f581ea094c3ca40fd8f1a108c3c440f982b6067207bc747038a1d0a07ac259084503ce4a4877281e306443b440ef830a063435640ed842602fa075c17b03161a8a074c0e7107e20cc13c86ba81cf0a040d540e5801a05ac23040cd819a03e406680ef135102ee43d80bb1119033e067886f01e221ca067c0ef01f2221a066c513124102ee076889880f30c5c201401382d607ba004ca3f0235001e0b4813705ae2c0a002c0bb016a2432001c0e5000e002400280cd0dee033c20c801300060e7403c81ff0b6200f405e819d07c6039c1c282c281cf00140bb820e819f28fc2eb40cd800e0f6c00481ae802704640098a6280f3000c0af4039810e037400fc2f305ee130c4be40098072001c06380e502ae01e408d8009019a0d440ff8109019e11040be801e81bb037c04389db00d100e601c83b5000d00e60038039018e290201cc0e5000a001c1a0807914760cdc539820306620d0c06e831f01ce044401c40e787760ef41244039824a100c2148039033103760728079000a111c00987f708ea0b5c20140d386ae0e1201cc475086a00e2067c1290f890306067808680ab0ef453f400781a6010c02380c1000e01540698043008e06bc06dc0cb01020052069c0d3000e093a069c0e5000a015406983b7000629cc02a80070196070c1db40d381ca001c0028acd0196067422980aa80fb0eec1f782c50805007e094801e80ab01f40028a730592034c011807f00aa03940fc8197026a14da069c0e5000a01f40ce80430046030603f801480fb001c37b80cb010205f400386f7019601f400280e5032e10b4055407d800e1bdc0658081000a039403e40a188aa11d202ac0e5000e1bdc00287f7059e0b1c5398054801304a43af4007800e16c4050800915350286072803d017a013401280a1000e046c18e8834817b041c02f81408143001c53780e5007a013401281d51069023653781d48013001c002800908a603940468b051481023657382c50006295408d400981ca001c1c387df14aa2902003c0070012154201cc431024900ce2e4814b08f225ca004c009000e2b3454d40098142032c05180070736041c02f8005011a2a6c1ae80330276117422c83bd00120fcc0dd80bf02fa05dc10186af063e206440a8a61102500261cd810700be2a6c01c813b08ba0022050c201000d00ce1cd810700be0df403d4009877a091a003c0e5001200cc00381188067002400280e5011a00cc0cb802300ad00ce0c9803314e50236072810700be001403ec17d0339015e083805f01b20052019c2c71605002600480e502ae01e2004c10700be03944ea8033004a0022019c0050232004c06580a30066041c02f80e500ae07fc03e817d033a08d423a815d08060f0c1dd80be80fb004c083805f08ea0afc20a806b061a065c06d816080af001408c80130196028c056810700be03940ab817d032e05a402b80310a8e08140f4807d08ea0eec201407d80d2037c0f88001005613ac0d1405783aa07dc54b403382ae039403c80cb0146001408c8013006500ee201847480730eec538403388ea06a4201403182521f6200cc45308e9001600c800501ca0252016c207023500660728005013a0b1c01687f705fe2b342c180c3003100b60728005013a000c4ea80230043003400a401f823a1a8200cc031003200b4010801f135203ac4f7403181d203dc4c089b9111a007c4d8402d913203ac4434021933e03ac4ec401f8972047c09e401992fe03ac4c54017807a038c06e400b86422952003c0030139001600380e50016005c08d8003037e0d7c03c84711482001400c8107106a02b4065841908c214744398945120a24ec49b81df0061005e002800b005a007c08b81fd0a32041400c802110e6251449c893b002e00ac0468943147624dc0ef810e80430014005801f022e04141d28007003203dc43d895b002e28fc4bc80c1025a0b8c0df82e4803f001c00f80c71069007e00280070032) (ReplayFast.packedGroup 6 0x8d41c3403581de0412018c07b026900a62aa8526803b06a406940018002010c023801d0029009e23385ff04ae181200ec05f00fe02040258a3b019602dc07e811f0af900464c988a709c625b2000c001004e0282000ca3b004e00340128015007a155c0088217000a00d405681570b060084085816d08ce035401881b7003a00041c381a9040e03b420180290271007608580d50e921cdc3478739003a11f402d8073033e03a426c81010576018a000c0bb0002124c2558051019a27ba028c09101d100c600280310e7500d60138011013200340128015007a0084085800301521b6a010c1330269006600c8020804f00d4185802702cd00d602881b90022074c01a813b0196013401e80f90ffa034408c403582b207bc2378057033a065c0268035007a2bd202bc00501ae04340a64051837e009416482cd026a053400a803d01f100ee0018228803b250c4e0801d11b900861b485170075004655a8307002201440ff805702fa0b7c0b7802080af090411f805704ce099421981f714ad015e028824103fe029c0088af903720c1c002805902b2026c20c84150256029437f816300ad01660ff80a715f20c1c0028157022e059c059813b00b21f82028c0110372090411f83e507c20fcc11a805100da06540be805f023a170a028caf9060e00140ac81670276034c02880590fc2211c35d805d107d016602c80030e8d016602c805706e61e843cc869900bb1204232405792ee23f409f89d280a30144240814f108d014602887e110021aec41d883f00e6098c02e84d709b2131c04f880b0a6e015c0fb87bb15a220ba028c00500a20166001879e80a30144001869880a309f4094879880230c1c02c8051009605f416f801107d6055c001857c80a301640dc8241047e014454c82650336003401f801480a3016402882b50372090418383cf000a029c05a81570832026c05280b100ee1bf43868ad50e2502c638c870115aa1c8203bc0770a8a144426d80b10d122b1c34540b188820a8c38240a595f20044058801514aa2c140528439008a03640ce816c816b0ad40538af9060e119c059c15902ce04ec06d819d01690166028824107ca0164036819502fa017c08e85d080b30f940ac805107ca119c120823f07e606e4183800502ce04ec02c80b300061e92059c4830166210423286bc81671104001869c80b30ad42678441029501460288405060e0fac0dc81590776059c09d80d080a3101415a8af90372090411f8307079e0fcc0ac80ad02ce03140288257027602cc02c80f6816702f4021817d016604742dd405984ae0164070413b829a02040a340e184ae11fc09d80e1096a144209dc0030d2d016602c88390d6d016614482710d8d014615a8217027601440a2817d00ee129c2ff405191f2229c4b6805100b2000209dc8ed1291031620282b5000a031409d814104ae1fbc0ad801500861104364413b827614e429d850d09b605943f887e304e22a8a0b3c07f029a0e2a0b2c8ed146903de00180f682c71c6c387836f0e3903be0c580ee81a703b420180d282c3031c187401981da06a410384030031057e39f873d0e461d14246873882bb03dc4a48746828725243c4406f80de066a053c0a703621aec36a827b0d9502a605480b6816b236c4a0813f137d004e05a8012814f029c0a1415b800a199a07ec0050b3900a60b2802880270e9c009403b81fa143c01d4155853208520a9c1cd03a9014e0018740801f014c001800e82a304d4085400f8e721d0c39e87410e8a003c39b414f8da609f442c414b84e21b320a4c1d503ea07320a3c1d30195050e1068142828b1a9c13882890d51050e424827d10b504ce09983c902e505064f68844811b023405b413b88fe1032073c54f0a8212ea038c0e7028201c2081c1030141044656780ca815702ac06540c181820372074c93f080e251a062c3c1100e0ff442a400f84ee003a047c0c5011e03a411b813a81d3023c0888a0880e3039c03880e8818b13fc0628a0b043628aa0a0c0e904ee0a34365413d849214fc085413b844627f2067c12708c102ee06780ba821f04ec087412587c20fa4092406f80de0aa2029c46703b2014a045c03d0029014e0eb8466805f006c017405180a2014c4e64061946e0184117808a81fb0b5c07e413b83120aba038c0710d8504e619181548217042c0a141238006048a08dc0050126034408d412380be15f409185ca82570d5c09541378492092c0ed826115dd04c627d83f0825b0aa4293412b87ca10fa090c2fd0775045e178843e822b153c53c84ba8227205c095870882230884514410987ee043207ec2c9070503ce0a8811a81a70c0406940ed858a169a075c24b04920a4c10a40e5842e03b206ac0d5029d036e0c280fc81ab0614075400781f6001a05ec043017902be1d78152814f0a240d64085801a05f203dc2d7010900de124824b05360852014c26b047608aa009c02906220352002c005006e004c1a182030c6a042201bc0af006e0282032c8ed11b224fc09f89bc806f00140578045009203fc06d4005806e0014101801302b20cbc20b8335076610a4032807a800b02bc00280a1801a0532002c203002602bc084808100fe19f42cc8643009615b41488005055201d40cd403781ca02bc02480450406004c07f80370029019602f81210b3100de04080b70b31))) (q (q (ReplayFast.packedGroup 5 0x1e0008157015a001402d8013000e015c00480ed03520074298813514fe02fc06080528013000402d8013000e055c002800f007607ec00b800d018e060c004886906590036065803501460afc006844d01a200da006c00d061a033a00bc157002e000c010803500622aa415f826d02be042c22680550155003e000805b0026001c02b8157015a06740078aa904220afc184801f017e014c06e80d10459003e000805b000e055c18f802e800f000402d801302ae02b400281ff03ee058425f80cb067a07440038387005a06a400e87f9003202bc53d8a7f00f2054419183f3001d001e0008005000e008c00b800300420162003c007004703440044007832e06742168001000a008c1aa87f70082001c01b82d70056007c53f808f009d008e07c8af901ca000c07a80508027055c03f809715da02740618acd00460b141648015026a29fc01e80bf01f205b4291800300261db40a480f480b7055c0568001000a040c0228049029a11dc04082cd00fe0b7c06583ef14fe16bc00f80bf03a203742fd403587da00d202cc24501ea0192015c2a70056019a02ac121095901460a18695030e1d02027c0dd00a500fe01f810b02b9005e3fb801705ae04d201ac035078e08644f9401f803e0bb200dc08700d2006c06f403f806a2a5406a403780fa11d2018c0f902d900ae53f82fd00a900a619c80e6800300c400280470086012c00a81230062011c021801500020214035852700ea0b7c01b82d50096055c0cc84030052113c1af8474803700ac00d4031809e00340a68030802726944f588951312004c4f4403581b600d2018c001006200fc29a811a807f00c40028003096100c602780010062008c04b838b058a00fc0fb8152807f008c1c582c9058a2bb40068001000a00540e5803f01d603440f1403180a200040fb816101960ccc19e81ff02ae013c00680050062016406a80e302e210c4079405980b2016c0968a9f0b560cb4090405b801a0f84093807901a211d202cc13d00060572028c157009e000410b8005006200ec11a8051021e086446f89451386089c4ec403b807600be00180f0803700bc00d8ade804f18140138948809f01640248045009e00540028108809f000402c80ff01f60124022800502ae0054018808105b60b3416f80cb0b5e07fc0fb8a57009e01bc1ec405980b2000401e803101f1016602c805a809f013c0aa802880b706740cb842d160a046a02cc197033a00040028031009e14dc0418015004601640fb851900520a6406881ea80b3020c11a8157040a015c02c812f03e6010409b83650146049202cc0cb0fe614543fb405795960ce40884051800a) (ReplayFast.packedGroup 3 0xc1a781e5026a002420c8001012e2b2c53f80bf0fa21db4408800d0e1200cc04380df01120934179896a8007003c0048007012a0044000800500060afc000811b14aa002c58282c505a204c420d40038006044c36f87770ede09540f34011800e0024007800501a2046c0498547001608140148a450229003e004800f000e28fc08d400f800e00240fb800f03fe00040028153059e0b440768a7f05ca075454b8001011a295c03382a700e2000c00880610dc9003e52d82c502a5003600d87d08013001400380450092042400a40078002055c00381bd004a07fc54381c102760b24183804d026a00f407c8003007d)) (q (ReplayFast.packedGroup 2 0xccc056804b008600140bb806b002a07fc23b81cd05be006453f83ef004e023c01c4009810a000a003c0090006010c0238005002a01fc1fb8007017100260fb80030002011c0be82d5059a07040a940078006032c040817c8007000c00480070016041c02f85b1004a022a005c0050125000e002800f000e) (ReplayFast.packedGroup 1 0x80030086011c0038005002a00240ab85ae80030004004c0030096010c023800502460052000c009000e07dc0018001008e0cf40e080c9068a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16083 : (runProg 6 (evenMask 217) (s16083,get4 s16083 0) p16083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h72 h74 h76 h88 h90 h96 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u75 := (R (R (R u76 (R (R Z613 u68 68) u74 74) 76) u80 80) u108 108)
  have u92 := (R (R (R u76 (R (R Z617 u68 68) u74 74) 76) u80 80) u108 108)
  have u77 := (R u79 (R u75 Z747 75) 79)
  have u71 := (R u79 (R u75 Z751 75) 79)
  have u95 := (R u79 (R u75 Z752 75) 79)
  have u111 := (R u79 (R u75 Z753 75) 79)
  have u28 := (R u92 Z1394 92)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u104 := (R (R (R u72 (R (R Z404 u68 68) u71 71) 72) u80 80) u88 88)
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u40 := (R u104 Z2030 104)
  have good : Claims4 f s16083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5621 u91 91) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u104 (R u72 Z2075 72) 104),Z7757,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,(R u127 Z3049 127),(R (R Z4400 u90 90) u107 107)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6775 u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2359,(R u63 (R u32 Z3271 32) 63),Z4724⟩,⟨⟨(R u70 Z1121 70),(R Z7172 u74 74),(R u70 Z1121 70),(R u70 Z1121 70)⟩,(R u113 Z2572 113),Z3739,(R Z5232 u90 90)⟩,⟨⟨Z1506,Z7305,Z1506,Z1506⟩,(R Z2800 u102 102),Z4194,(R Z5388 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5777 u36 36) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z2141,(R Z7811 u108 108),Z2141,Z2141⟩,(R u63 Z3128 63),Z4502⟩,⟨⟨Z940,(R (R Z6858 u68 68) u108 108),Z940,Z940⟩,Z2387,Z3452,Z5099⟩,⟨⟨(R u32 (R u24 Z1187 24) 32),Z7199,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,(R u113 Z2635 113),Z3813,Z5311⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),Z7435,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2852 127),Z4250,Z5413⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5809 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2179,Z3195,(R Z4596 u102 102)⟩,⟨⟨(R u24 Z989 24),(R Z7050 u74 74),(R u24 Z989 24),(R u24 Z989 24)⟩,(R u49 Z2509 49),Z3545,Z5173⟩,⟨⟨Z1297,Z7244,Z1297,Z1297⟩,Z2691,Z3869,(R Z5333 u90 90)⟩,⟨⟨(R Z1763 u102 102),Z7585,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2947 113),Z4297,Z5492⟩⟩,⟨⟨⟨Z671,(R (R Z6731 u68 68) u74 74),Z671,Z671⟩,Z2326,(R Z3225 u128 128),Z4672⟩,⟨⟨Z1072,(R Z7127 u74 74),Z1072,Z1072⟩,(R u113 Z2540 113),Z3635,(R Z5199 u102 102)⟩,⟨⟨Z1464,Z7268,Z1464,Z1464⟩,(R u113 Z2739 113),(R Z4134 u90 90),Z5356⟩,⟨⟨Z1932,(R Z7707 u108 108),Z1932,Z1932⟩,Z2997,(R Z4334 u102 102),(R (R Z5555 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5669 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z2084,(R Z7762 u108 108),Z2084,Z2084⟩,Z3092,(R Z4410 u90 90)⟩,⟨⟨Z875,(R Z6783 u68 68),Z875,Z875⟩,Z2363,Z3317,(R Z5059 u90 90)⟩,⟨⟨(R u24 Z1130 24),Z7180,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u113 Z2576 113),Z3760,(R Z5270 u36 36)⟩,⟨⟨(R u32 Z1513 32),(R Z7348 u108 108),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R Z2804 u102 102),Z4208,Z5399⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5786 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z2146,(R Z7836 u108 108),Z2146,Z2146⟩,(R u127 Z3152 127),(R Z4560 u36 36)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z6875 u68 68) u108 108),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,(R Z2398 u102 102),Z3488,(R Z5110 u90 90)⟩,⟨⟨(R u32 (R u24 Z1197 24) 32),Z7217,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,Z2669,Z3828,(R Z5318 u102 102)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),Z7441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u24 Z2874 24),(R Z4262 u91 91),Z5417⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R Z5813 u102 102),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,(R (R Z2186 u74 74) u108 108),Z3203,(R Z4612 u102 102)⟩,⟨⟨(R u92 Z1011 92),(R Z7080 u74 74),(R u92 Z1011 92),(R u92 Z1011 92)⟩,(R u113 Z2527 113),Z3578,(R Z5180 u107 107)⟩,⟨⟨Z1307,Z7249,Z1307,Z1307⟩,Z2695,Z3879,(R Z5337 u90 90)⟩,⟨⟨(R Z1812 u107 107),Z7601,(R Z1812 u107 107),(R Z1812 u107 107)⟩,(R u113 Z2956 113),Z4301,Z5508⟩⟩,⟨⟨⟨(R Z697 u6 6),(R (R Z6746 u68 68) u74 74),(R Z697 u6 6),(R Z697 u6 6)⟩,(R (R Z2345 u77 77) u111 111),(R u63 Z3237 63),(R Z4684 u107 107)⟩,⟨⟨(R u24 Z1078 24),(R Z7136 u74 74),(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R u49 Z2544 49),Z3642,Z5204⟩,⟨⟨Z1478,Z7281,Z1478,Z1478⟩,Z2756,Z4164,(R (R Z5373 u36 36) u102 102)⟩,⟨⟨Z1977,(R Z7724 u108 108),Z1977,Z1977⟩,Z3008,Z4354,(R (R Z5566 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5768 u36 36) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z2131 u73 73) u107 107),(R Z7771 u108 108),(R (R Z2131 u73 73) u107 107),(R (R Z2131 u73 73) u107 107)⟩,(R Z3097 u28 28),(R (R Z4432 u36 36) u91 91)⟩,⟨⟨Z888,(R Z6817 u68 68),Z888,Z888⟩,Z2368,Z3351,Z5076⟩,⟨⟨Z1142,Z7186,Z1142,Z1142⟩,(R u49 Z2598 49),Z3764,(R Z5282 u102 102)⟩,⟨⟨Z1535,Z7368,Z1535,Z1535⟩,(R u63 Z2815 63),(R Z4220 u102 102),(R Z5404 u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5797 u102 102),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z2150,(R Z7848 u108 108),Z2150,Z2150⟩,(R u127 Z3163 127),(R (R Z4568 u36 36) u107 107)⟩,⟨⟨Z973,(R Z6883 u68 68),Z973,Z973⟩,(R u63 (R u15 Z2420 15) 63),Z3496,(R Z5154 u36 36)⟩,⟨⟨Z1236,Z7224,Z1236,Z1236⟩,Z2680,Z3858,Z5324⟩,⟨⟨Z1730,Z7451,Z1730,Z1730⟩,(R u104 Z2888 104),(R Z4275 u36 36),(R Z5466 u36 36)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5847,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z2214 u11 11),Z3211,Z4640⟩,⟨⟨Z1045,(R (R Z7102 u74 74) u108 108),Z1045,Z1045⟩,(R u113 Z2531 113),Z3613,Z5187⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z7255,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2699,Z3883,(R (R Z5342 u36 36) u91 91)⟩,⟨⟨(R u104 Z1850 104),(R Z7626 u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2969,Z4306,(R (R Z5544 u36 36) u90 90)⟩⟩,⟨⟨⟨(R (R u15 (R Z741 u11 11) 15) u31 31),(R Z6751 u68 68),(R (R u15 (R Z741 u11 11) 15) u31 31),(R (R u15 (R Z741 u11 11) 15) u31 31)⟩,Z2350,(R u127 Z3254 127),Z4698⟩,⟨⟨Z1085,(R Z7150 u74 74),Z1085,Z1085⟩,(R u49 Z2548 49),Z3682,(R Z5208 u90 90)⟩,⟨⟨(R (R Z1496 u77 77) u95 95),(R Z7285 u108 108),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,Z2768,Z4178,(R Z5377 u36 36)⟩,⟨⟨(R u104 Z2009 104),Z7731,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3016 u90 90),Z4364,(R Z5578 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5772 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z2137,(R Z7789 u108 108),Z2137,Z2137⟩,(R u92 Z3112 92),(R Z4458 u91 91)⟩,⟨⟨Z913,(R Z6837 u68 68),Z913,Z913⟩,Z2380,Z3413,Z5084⟩,⟨⟨(R (R (R Z1179 u71 71) u88 88) u95 95),Z7194,(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,(R u113 Z2623 113),Z3794,Z5304⟩,⟨⟨(R (R Z1548 u90 90) u96 96),Z7397,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u127 Z2840 127),Z4238,Z5408⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5802 u102 102) u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,Z2156,Z3175,(R Z4580 u36 36)⟩,⟨⟨Z980,(R Z7043 u74 74),Z980,Z980⟩,Z2477,Z3505,(R Z5160 u102 102)⟩,⟨⟨Z1293,Z7239,Z1293,Z1293⟩,Z2687,Z3863,(R Z5328 u90 90)⟩,⟨⟨Z1753,Z7486,Z1753,Z1753⟩,Z2912,Z4288,(R Z5472 u36 36)⟩⟩,⟨⟨⟨(R Z483 u12 12),Z5864,(R Z483 u12 12),(R Z483 u12 12)⟩,Z2254,Z3221,Z4660⟩,⟨⟨Z1063,(R (R Z7123 u74 74) u108 108),Z1063,Z1063⟩,(R u113 Z2535 113),Z3618,Z5193⟩,⟨⟨(R (R u92 (R (R Z1442 u90 90) u91 91) 92) u96 96),Z7262,(R (R u92 (R (R Z1442 u90 90) u91 91) 92) u96 96),(R (R u92 (R (R Z1442 u90 90) u91 91) 92) u96 96)⟩,(R u113 Z2731 113),Z4122,(R Z5350 u91 91)⟩,⟨⟨(R Z1920 u102 102),Z7695,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2981,(R Z4314 u90 90),(R (R Z5548 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6761 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2355,(R u63 Z3267 63),Z4712⟩,⟨⟨Z1094,(R (R Z7163 u74 74) u108 108),Z1094,Z1094⟩,(R u113 Z2568 113),Z3719,Z5220⟩,⟨⟨(R u32 Z1501 32),Z7290,(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2778,Z4186,(R Z5381 u36 36)⟩,⟨⟨(R u104 Z2064 104),Z7742,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u63 Z3024 63),(R (R Z4386 u90 90) u102 102),(R Z5584 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5640 u91 91) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u104 (R u72 Z2076 72) 104),Z7758,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,(R (R Z3068 u91 91) u107 107),(R Z4402 u90 90)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6776 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2360,(R u63 Z3272 63),Z4728⟩,⟨⟨(R u70 Z1122 70),Z7173,(R u70 Z1122 70),(R u70 Z1122 70)⟩,(R u113 Z2573 113),Z3756,(R Z5233 u90 90)⟩,⟨⟨Z1510,Z7321,Z1510,Z1510⟩,Z2801,Z4196,Z5393⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5780 u36 36),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z2142,Z7817,Z2142,Z2142⟩,(R u63 Z3140 63),Z4504⟩,⟨⟨Z950,(R Z6860 u68 68),Z950,Z950⟩,Z2390,Z3456,(R Z5103 u90 90)⟩,⟨⟨(R u24 Z1189 24),Z7200,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u113 Z2636 113),Z3817,(R Z5313 u90 90)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z7436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2855,Z4254,Z5414⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),(R Z5810 u102 102),(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,(R Z2183 u108 108),Z3199,(R Z4606 u102 102)⟩,⟨⟨(R u92 Z998 92),(R Z7051 u74 74),(R u92 Z998 92),(R u92 Z998 92)⟩,(R u49 Z2524 49),Z3547,Z5174⟩,⟨⟨Z1298,Z7245,Z1298,Z1298⟩,Z2692,Z3874,(R (R Z5334 u90 90) u107 107)⟩,⟨⟨Z1782,Z7586,Z1782,Z1782⟩,(R u113 Z2952 113),Z4298,(R Z5496 u107 107)⟩⟩,⟨⟨⟨(R Z692 u6 6),(R (R Z6735 u68 68) u74 74),(R Z692 u6 6),(R Z692 u6 6)⟩,(R Z2342 u111 111),(R Z3226 u128 128),(R Z4676 u107 107)⟩,⟨⟨Z1074,(R Z7131 u74 74),Z1074,Z1074⟩,Z2541,Z3637,Z5200⟩,⟨⟨Z1465,Z7269,Z1465,Z1465⟩,(R u113 Z2744 113),(R Z4136 u90 90),Z5360⟩,⟨⟨Z1941,Z7711,Z1941,Z1941⟩,Z3002,(R Z4346 u107 107),(R (R Z5556 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5676 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z2087,Z7765,Z2087,Z2087⟩,(R Z3093 u28 28),(R Z4412 u90 90)⟩,⟨⟨Z885,(R Z6790 u68 68),Z885,Z885⟩,Z2364,Z3318,Z5072⟩,⟨⟨(R u24 Z1133 24),(R Z7183 u108 108),(R u24 Z1133 24),(R u24 Z1133 24)⟩,(R u113 Z2577 113),Z3761,(R Z5274 u36 36)⟩,⟨⟨(R u32 Z1514 32),Z7351,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R Z2805 u102 102),(R Z4214 u36 36),Z5400⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5787 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z2147,Z7839,Z2147,Z2147⟩,(R u127 Z3153 127),(R Z4562 u36 36)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z6876 u68 68) u108 108),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R Z2400 u102 102),Z3489,(R Z5113 u90 90)⟩,⟨⟨(R u32 (R u24 Z1200 24) 32),Z7218,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,(R Z2670 u36 36),Z3829,Z5320⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),Z7442,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u24 Z2877 24),(R Z4264 u91 91),(R (R Z5421 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R Z5814 u102 102),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,(R (R Z2188 u74 74) u108 108),Z3208,(R Z4616 u102 102)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z7096 u74 74),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,(R u113 Z2528 113),Z3579,Z5183⟩,⟨⟨Z1308,(R Z7252 u108 108),Z1308,Z1308⟩,Z2696,Z3880,(R Z5338 u90 90)⟩,⟨⟨(R (R Z1815 u67 67) u107 107),Z7604,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u113 Z2958 113),Z4302,(R (R Z5518 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u70 Z717 70),(R (R Z6747 u68 68) u74 74),(R u70 Z717 70),(R u70 Z717 70)⟩,(R (R Z2347 u77 77) u111 111),(R u63 Z3238 63),(R Z4688 u107 107)⟩,⟨⟨(R u24 Z1080 24),(R Z7141 u74 74),(R u24 Z1080 24),(R u24 Z1080 24)⟩,(R u49 Z2545 49),Z3651,Z5205⟩,⟨⟨Z1482,Z7282,Z1482,Z1482⟩,Z2761,(R Z4168 u107 107),(R Z5374 u36 36)⟩,⟨⟨(R Z1998 u40 40),(R Z7725 u108 108),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R Z3013 u90 90),Z4356,(R Z5568 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5769 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z2133 u73 73) u107 107),Z7773,(R (R Z2133 u73 73) u107 107),(R (R Z2133 u73 73) u107 107)⟩,Z3099,(R (R Z4436 u91 91) u102 102)⟩,⟨⟨Z906,(R Z6831 u68 68),Z906,Z906⟩,Z2375,Z3352,(R Z5078 u36 36)⟩,⟨⟨Z1168,Z7191,Z1168,Z1168⟩,(R u49 Z2610 49),Z3765,(R Z5284 u102 102)⟩,⟨⟨Z1536,(R Z7388 u108 108),Z1536,Z1536⟩,(R u63 Z2826 63),Z4224,(R Z5405 u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5798 u102 102),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z2151,Z7851,Z2151,Z2151⟩,(R u127 Z3164 127),(R Z4572 u36 36)⟩,⟨⟨Z974,(R Z7038 u74 74),Z974,Z974⟩,(R u63 (R u15 Z2421 15) 63),Z3498,(R Z5156 u36 36)⟩,⟨⟨(R (R (R Z1282 u73 73) u90 90) u91 91),Z7225,(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,Z2683,Z3860,Z5325⟩,⟨⟨(R Z1735 u36 36),Z7458,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u104 Z2891 104),(R Z4276 u36 36),(R (R Z5467 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5857 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2243,Z3212,Z4644⟩,⟨⟨Z1046,(R Z7104 u74 74),Z1046,Z1046⟩,(R u113 Z2532 113),Z3614,Z5188⟩,⟨⟨(R (R (R Z1364 u11 11) u28 28) u31 31),Z7256,(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z1364 u11 11) u28 28) u31 31)⟩,(R u49 Z2707 49),Z3884,(R (R Z5346 u91 91) u107 107)⟩,⟨⟨(R u104 Z1856 104),Z7628,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2972,Z4308,(R (R (R Z5545 u36 36) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6753 u68 68),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,Z2351,(R u127 Z3257 127),Z4700⟩,⟨⟨(R u24 Z1087 24),(R (R Z7158 u74 74) u108 108),(R u24 Z1087 24),(R u24 Z1087 24)⟩,(R u49 Z2549 49),Z3684,(R Z5212 u36 36)⟩,⟨⟨(R (R Z1497 u77 77) u95 95),(R Z7286 u108 108),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,Z2769,Z4180,(R Z5378 u36 36)⟩,⟨⟨(R (R Z2029 u71 71) u111 111),Z7732,(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,(R Z3017 u90 90),Z4366,(R Z5579 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5773 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z2138,(R Z7803 u108 108),Z2138,Z2138⟩,(R (R Z3118 u108 108) u128 128),(R Z4476 u36 36)⟩,⟨⟨(R Z914 u90 90),(R (R Z6843 u68 68) u108 108),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2381,Z3417,Z5085⟩,⟨⟨(R (R (R Z1180 u71 71) u88 88) u95 95),Z7196,(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,(R u113 Z2624 113),Z3799,Z5307⟩,⟨⟨(R (R Z1549 u90 90) u96 96),Z7412,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u127 Z2841 127),Z4240,Z5409⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5803 u102 102) u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2167,Z3177,(R Z4582 u36 36)⟩,⟨⟨(R u24 Z982 24),(R Z7044 u74 74),(R u24 Z982 24),(R u24 Z982 24)⟩,(R Z2478 u40 40),Z3517,(R Z5161 u102 102)⟩,⟨⟨Z1294,Z7240,Z1294,Z1294⟩,Z2688,Z3864,(R (R Z5330 u36 36) u90 90)⟩,⟨⟨(R Z1759 u102 102),Z7488,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2940 113),(R Z4290 u107 107),(R Z5477 u102 102)⟩⟩,⟨⟨⟨(R u15 Z621 15),Z5865,(R u15 Z621 15),(R u15 Z621 15)⟩,Z2317,Z3222,Z4662⟩,⟨⟨Z1064,(R Z7124 u74 74),Z1064,Z1064⟩,(R u113 Z2536 113),Z3619,(R Z5194 u90 90)⟩,⟨⟨Z1447,Z7263,Z1447,Z1447⟩,(R u113 Z2732 113),Z4124,(R Z5351 u91 91)⟩,⟨⟨(R Z1922 u102 102),Z7696,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2984,(R Z4318 u91 91),(R (R Z5549 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6762 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2356,(R u63 (R u32 Z3268 32) 63),Z4716⟩,⟨⟨(R u70 Z1110 70),(R (R Z7166 u74 74) u108 108),(R u70 Z1110 70),(R u70 Z1110 70)⟩,(R u113 Z2569 113),Z3722,Z5221⟩,⟨⟨(R u32 Z1502 32),Z7291,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2781,Z4188,(R (R Z5384 u102 102) u107 107)⟩,⟨⟨(R u104 (R u72 Z2065 72) 104),(R Z7743 u108 108),(R u104 (R u72 Z2065 72) 104),(R u104 (R u72 Z2065 72) 104)⟩,(R u63 Z3025 63),(R Z4394 u90 90),(R Z5585 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5647 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z7759 u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,Z3071,(R Z4406 u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6777 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2361,(R u63 (R u32 Z3273 32) 63),Z4732⟩,⟨⟨(R Z1124 u88 88),Z7177,(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R u113 Z2574 113),Z3758,(R Z5234 u90 90)⟩,⟨⟨(R u32 Z1511 32),Z7343,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2802 u102 102),(R Z4198 u90 90),Z5394⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5783 u36 36),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z2144,(R Z7833 u108 108),Z2144,Z2144⟩,Z3149,Z4508⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R Z6861 u68 68),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2393,Z3458,(R (R Z5105 u36 36) u90 90)⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),Z7201,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,Z2647,Z3823,(R Z5314 u91 91)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z7439 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2859,(R Z4258 u90 90),Z5415⟩⟩,⟨⟨⟨(R u72 (R u70 Z276 70) 72),(R Z5811 u102 102),(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,(R (R Z2184 u74 74) u108 108),Z3200,(R Z4608 u102 102)⟩,⟨⟨Z1000,(R Z7052 u74 74),Z1000,Z1000⟩,(R u113 Z2525 113),Z3572,Z5177⟩,⟨⟨Z1305,Z7246,Z1305,Z1305⟩,Z2693,Z3875,(R Z5335 u90 90)⟩,⟨⟨(R Z1788 u36 36),Z7587,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2953 113),Z4299,Z5503⟩⟩,⟨⟨⟨Z694,(R (R Z6740 u68 68) u74 74),Z694,Z694⟩,(R (R Z2343 u77 77) u111 111),(R Z3227 u128 128),(R Z4680 u107 107)⟩,⟨⟨Z1076,(R (R Z7132 u74 74) u108 108),Z1076,Z1076⟩,(R u49 Z2542 49),Z3639,Z5201⟩,⟨⟨(R Z1470 u31 31),Z7270,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2745 113),Z4142,Z5361⟩,⟨⟨(R (R Z1947 u6 6) u40 40),(R Z7718 u108 108),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,Z3003,(R Z4348 u107 107),(R (R Z5557 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5758 u36 36) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z2115,Z7766,Z2115,Z2115⟩,(R Z3094 u28 28),(R Z4418 u90 90)⟩,⟨⟨Z886,(R Z6791 u68 68),Z886,Z886⟩,Z2366,Z3320,Z5073⟩,⟨⟨(R u24 Z1135 24),Z7184,(R u24 Z1135 24),(R u24 Z1135 24)⟩,Z2593,Z3762,(R Z5280 u102 102)⟩,⟨⟨(R u32 Z1515 32),Z7352,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2806,(R Z4216 u36 36),Z5401⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5788 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z2148,Z7842,Z2148,Z2148⟩,(R u127 Z3154 127),(R Z4564 u36 36)⟩,⟨⟨Z970,(R Z6878 u68 68),Z970,Z970⟩,(R u63 (R u15 Z2411 15) 63),Z3493,(R Z5114 u90 90)⟩,⟨⟨(R u24 (R Z1205 u8 8) 24),Z7221,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,(R Z2671 u36 36),Z3830,(R Z5321 u107 107)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),Z7443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2880 u40 40),Z4266,(R Z5428 u90 90)⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u102 102),Z5832,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,Z2191,Z3209,Z4624⟩,⟨⟨Z1023,(R Z7097 u74 74),Z1023,Z1023⟩,(R u113 Z2529 113),Z3589,Z5185⟩,⟨⟨Z1356,Z7253,Z1356,Z1356⟩,Z2697,Z3881,(R Z5339 u90 90)⟩,⟨⟨(R (R Z1817 u67 67) u107 107),(R Z7618 u108 108),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2961,Z4303,(R Z5525 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R Z6748 u68 68),(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,Z2348,(R u63 (R Z3247 u31 31) 63),(R Z4692 u107 107)⟩,⟨⟨Z1081,(R Z7144 u74 74),Z1081,Z1081⟩,(R u49 Z2546 49),Z3677,Z5206⟩,⟨⟨(R (R Z1494 u77 77) u95 95),(R Z7283 u108 108),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,Z2765,Z4174,(R Z5375 u36 36)⟩,⟨⟨(R Z2001 u40 40),Z7727,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3014 u90 90),Z4358,(R (R Z5573 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z5770 u36 36),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R (R Z2135 u73 73) u107 107),Z7774,(R (R Z2135 u73 73) u107 107),(R (R Z2135 u73 73) u107 107)⟩,(R u92 Z3101 92),(R Z4444 u91 91)⟩,⟨⟨(R Z911 u90 90),(R (R Z6834 u68 68) u108 108),(R Z911 u90 90),(R Z911 u90 90)⟩,Z2377,Z3357,Z5081⟩,⟨⟨(R (R (R Z1176 u71 71) u88 88) u95 95),Z7192,(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,(R u113 Z2621 113),Z3767,Z5295⟩,⟨⟨Z1546,(R Z7390 u108 108),Z1546,Z1546⟩,(R u127 Z2834 127),Z4228,(R Z5406 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R Z5799 u102 102),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,Z2152,(R u127 Z3165 127),(R Z4574 u36 36)⟩,⟨⟨(R u24 Z976 24),(R Z7040 u74 74),(R u24 Z976 24),(R u24 Z976 24)⟩,Z2454,Z3500,(R Z5158 u102 102)⟩,⟨⟨(R (R (R Z1285 u73 73) u90 90) u91 91),Z7226,(R (R (R Z1285 u73 73) u90 90) u91 91),(R (R (R Z1285 u73 73) u90 90) u91 91)⟩,Z2684,Z3861,Z5326⟩,⟨⟨(R Z1736 u36 36),Z7459,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u104 Z2897 104),(R Z4278 u102 102),(R Z5469 u36 36)⟩⟩,⟨⟨⟨Z478,(R Z5860 u107 107),Z478,Z478⟩,Z2245,Z3213,(R Z4652 u107 107)⟩,⟨⟨Z1051,(R Z7105 u74 74),Z1051,Z1051⟩,(R u113 Z2533 113),Z3615,Z5189⟩,⟨⟨(R (R (R Z1366 u11 11) u28 28) u31 31),(R Z7260 u108 108),(R (R (R Z1366 u11 11) u28 28) u31 31),(R (R (R Z1366 u11 11) u28 28) u31 31)⟩,(R u49 Z2719 49),Z3885,(R Z5348 u91 91)⟩,⟨⟨(R (R Z1868 u68 68) u108 108),Z7631,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2977,Z4310,(R (R Z5546 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u15 Z762 15),(R (R Z6759 u68 68) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2352,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z4704⟩,⟨⟨(R u24 Z1089 24),(R Z7159 u74 74),(R u24 Z1089 24),(R u24 Z1089 24)⟩,(R u49 Z2550 49),Z3686,(R Z5213 u102 102)⟩,⟨⟨(R (R Z1499 u77 77) u95 95),Z7287,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,Z2773,Z4182,(R Z5379 u36 36)⟩,⟨⟨(R u104 Z2061 104),Z7733,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z3019 63),(R Z4374 u90 90),(R Z5581 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5775 u36 36) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z2139,Z7806,Z2139,Z2139⟩,Z3124,(R Z4478 u102 102)⟩,⟨⟨(R Z915 u90 90),(R Z6846 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2384,Z3420,Z5086⟩,⟨⟨(R u32 (R u24 Z1184 24) 32),(R Z7197 u108 108),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,(R u113 Z2632 113),Z3800,Z5309⟩,⟨⟨(R (R Z1552 u90 90) u96 96),Z7421,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u127 Z2847 127),Z4242,Z5410⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5804 u102 102) u107 107),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z2168,Z3184,(R Z4584 u36 36)⟩,⟨⟨(R u24 Z983 24),(R Z7045 u74 74),(R u24 Z983 24),(R u24 Z983 24)⟩,(R Z2479 u40 40),Z3519,(R Z5163 u102 102)⟩,⟨⟨Z1295,Z7242,Z1295,Z1295⟩,Z2689,Z3866,(R (R Z5331 u90 90) u102 102)⟩,⟨⟨(R Z1760 u102 102),(R Z7583 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2943 113),(R Z4292 u107 107),(R Z5478 u102 102)⟩⟩,⟨⟨⟨(R u15 Z622 15),Z5869,(R u15 Z622 15),(R u15 Z622 15)⟩,Z2318,Z3223,Z4664⟩,⟨⟨Z1070,(R Z7125 u74 74),Z1070,Z1070⟩,(R u113 Z2537 113),Z3620,Z5196⟩,⟨⟨Z1452,Z7264,Z1452,Z1452⟩,(R u113 Z2733 113),Z4126,(R Z5353 u36 36)⟩,⟨⟨Z1929,(R Z7700 u108 108),Z1929,Z1929⟩,Z2992,Z4322,(R (R Z5550 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6763 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2357,(R u63 Z3269 63),Z4718⟩,⟨⟨(R u70 Z1112 70),(R Z7168 u74 74),(R u70 Z1112 70),(R u70 Z1112 70)⟩,(R u113 Z2570 113),Z3733,(R (R Z5226 u90 90) u102 102)⟩,⟨⟨(R u32 Z1503 32),Z7292,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2790,Z4190,(R Z5386 u102 102)⟩,⟨⟨(R u104 (R u72 Z2066 72) 104),(R Z7754 u108 108),(R u104 (R u72 Z2066 72) 104),(R u104 (R u72 Z2066 72) 104)⟩,(R u63 Z3037 63),(R Z4396 u90 90),(R Z5586 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5650 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z2083,(R Z7761 u108 108),Z2083,Z2083⟩,Z3085,(R Z4408 u90 90)⟩,⟨⟨Z864,(R Z6782 u68 68),Z864,Z864⟩,Z2362,(R u63 (R u32 Z3274 32) 63),Z5057⟩,⟨⟨Z1129,Z7178,Z1129,Z1129⟩,(R u113 Z2575 113),Z3759,(R Z5244 u91 91)⟩,⟨⟨(R u32 Z1512 32),Z7345,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R Z2803 u102 102),Z4206,(R Z5397 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5784 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z2145,(R Z7835 u108 108),Z2145,Z2145⟩,(R u127 Z3151 127),(R (R Z4556 u36 36) u102 102)⟩,⟨⟨(R Z966 u67 67),(R (R Z6874 u68 68) u108 108),(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z2396 u102 102),Z3465,(R (R Z5106 u90 90) u102 102)⟩,⟨⟨(R u32 (R u24 Z1193 24) 32),Z7216,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,Z2658,Z3826,(R Z5317 u36 36)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),Z7440,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u24 Z2872 24),(R Z4260 u90 90),Z5416⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),(R Z5812 u102 102),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,(R (R Z2185 u74 74) u108 108),Z3201,(R Z4610 u102 102)⟩,⟨⟨(R u92 Z1005 92),(R Z7066 u74 74),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u113 Z2526 113),Z3575,(R Z5178 u107 107)⟩,⟨⟨Z1306,Z7247,Z1306,Z1306⟩,Z2694,Z3878,(R Z5336 u90 90)⟩,⟨⟨(R Z1789 u36 36),Z7596,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2955 113),Z4300,Z5506⟩⟩,⟨⟨⟨(R Z695 u6 6),(R (R Z6745 u68 68) u74 74),(R Z695 u6 6),(R Z695 u6 6)⟩,(R (R Z2344 u77 77) u111 111),(R Z3229 u128 128),(R Z4682 u107 107)⟩,⟨⟨(R u24 Z1077 24),(R Z7133 u74 74),(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R u49 Z2543 49),Z3641,Z5203⟩,⟨⟨(R Z1471 u31 31),Z7279,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2753,(R Z4152 u36 36),Z5362⟩,⟨⟨(R (R Z1950 u6 6) u40 40),Z7722,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,Z3005,Z4350,(R Z5564 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5760 u36 36) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z2130 u107 107),Z7768,(R Z2130 u107 107),(R Z2130 u107 107)⟩,(R Z3096 u28 28),(R Z4420 u90 90)⟩,⟨⟨Z887,(R (R Z6813 u68 68) u108 108),Z887,Z887⟩,Z2367,Z3324,(R Z5074 u90 90)⟩,⟨⟨Z1141,Z7185,Z1141,Z1141⟩,(R u49 Z2597 49),Z3763,(R Z5281 u102 102)⟩,⟨⟨(R u32 Z1516 32),Z7360,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u63 Z2814 63),(R Z4218 u102 102),(R Z5403 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z5792 u102 102),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z2149,(R Z7845 u108 108),Z2149,Z2149⟩,(R u127 Z3162 127),(R (R Z4566 u36 36) u107 107)⟩,⟨⟨(R u24 Z971 24),(R Z6881 u68 68),(R u24 Z971 24),(R u24 Z971 24)⟩,(R u63 (R u15 Z2417 15) 63),Z3495,(R Z5150 u36 36)⟩,⟨⟨Z1235,(R Z7222 u108 108),Z1235,Z1235⟩,Z2678,Z3854,Z5323⟩,⟨⟨Z1712,(R Z7448 u108 108),Z1712,Z1712⟩,Z2886,(R Z4274 u36 36),(R Z5429 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5843,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z2212 u11 11),Z3210,Z4636⟩,⟨⟨Z1025,(R Z7098 u74 74),Z1025,Z1025⟩,(R u113 Z2530 113),Z3595,Z5186⟩,⟨⟨(R (R (R Z1362 u11 11) u28 28) u31 31),Z7254,(R (R (R Z1362 u11 11) u28 28) u31 31),(R (R (R Z1362 u11 11) u28 28) u31 31)⟩,Z2698,Z3882,(R Z5340 u91 91)⟩,⟨⟨(R u104 Z1845 104),Z7619,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2965,Z4304,(R Z5530 u90 90)⟩⟩,⟨⟨⟨(R u15 Z732 15),(R Z6749 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2349,(R u127 Z3253 127),Z4696⟩,⟨⟨Z1083,(R Z7146 u74 74),Z1083,Z1083⟩,(R u49 Z2547 49),Z3680,Z5207⟩,⟨⟨(R Z1495 u95 95),(R Z7284 u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2767,Z4176,(R (R Z5376 u36 36) u107 107)⟩,⟨⟨(R u104 Z2006 104),Z7730,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R Z3015 u90 90),Z4360,(R (R Z5574 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5771 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z2136,(R Z7787 u108 108),Z2136,Z2136⟩,(R u92 Z3106 92),(R (R Z4448 u91 91) u107 107)⟩,⟨⟨(R Z912 u90 90),(R Z6836 u68 68),(R Z912 u90 90),(R Z912 u90 90)⟩,Z2378,Z3359,(R Z5082 u107 107)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z7193,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2622 113),Z3769,(R Z5300 u107 107)⟩,⟨⟨(R (R Z1547 u90 90) u96 96),Z7392,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u127 Z2837 127),(R Z4232 u107 107),(R Z5407 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z5801 u102 102),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,Z2153,(R u127 Z3166 127),(R Z4576 u36 36)⟩,⟨⟨(R u24 Z977 24),(R Z7042 u74 74),(R u24 Z977 24),(R u24 Z977 24)⟩,(R Z2475 u40 40),Z3501,(R (R Z5159 u102 102) u107 107)⟩,⟨⟨(R (R Z1286 u73 73) u90 90),Z7238,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,Z2686,Z3862,(R (R Z5327 u90 90) u91 91)⟩,⟨⟨Z1752,(R Z7481 u108 108),Z1752,Z1752⟩,(R (R Z2907 u88 88) u128 128),Z4282,(R Z5470 u36 36)⟩⟩,⟨⟨⟨(R Z481 u12 12),Z5863,(R Z481 u12 12),(R Z481 u12 12)⟩,Z2248,Z3220,Z4656⟩,⟨⟨Z1052,(R Z7106 u74 74),Z1052,Z1052⟩,(R u113 Z2534 113),Z3616,Z5190⟩,⟨⟨(R u92 (R u76 Z1440 76) 92),Z7261,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,(R u113 Z2727 113),Z3886,(R Z5349 u91 91)⟩,⟨⟨Z1873,Z7632,Z1873,Z1873⟩,Z2978,Z4312,(R (R Z5547 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6760 u68 68),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z2353,(R u63 Z3266 63),Z4710⟩,⟨⟨(R u24 Z1091 24),(R Z7162 u74 74),(R u24 Z1091 24),(R u24 Z1091 24)⟩,(R u49 Z2551 49),Z3718,Z5219⟩,⟨⟨Z1500,Z7288,Z1500,Z1500⟩,Z2775,Z4184,(R Z5380 u36 36)⟩,⟨⟨(R u104 (R u72 Z2063 72) 104),(R Z7736 u108 108),(R u104 (R u72 Z2063 72) 104),(R u104 (R u72 Z2063 72) 104)⟩,(R u63 Z3023 63),(R (R Z4384 u36 36) u90 90),(R Z5582 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5776 u36 36) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z2140,(R Z7808 u108 108),Z2140,Z2140⟩,(R u63 Z3127 63),Z4488⟩,⟨⟨Z917,(R Z6854 u68 68),Z917,Z917⟩,Z2386,Z3451,Z5087⟩,⟨⟨(R u24 Z1186 24),Z7198,(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u113 Z2633 113),Z3810,Z5310⟩,⟨⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z7434,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,(R u127 Z2850 127),Z4244,Z5412⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5807 u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z2170,Z3187,(R Z4588 u36 36)⟩,⟨⟨Z986,(R (R Z7048 u74 74) u108 108),Z986,Z986⟩,(R (R (R (R Z2503 u80 80) u108 108) u111 111) u128 128),Z3521,(R Z5164 u102 102)⟩,⟨⟨Z1296,(R Z7243 u108 108),Z1296,Z1296⟩,Z2690,Z3868,(R Z5332 u90 90)⟩,⟨⟨(R Z1761 u102 102),Z7584,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2946 113),Z4294,(R Z5479 u102 102)⟩⟩,⟨⟨⟨(R u15 Z634 15),Z5870,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2319,(R Z3224 u128 128),Z4668⟩,⟨⟨Z1071,(R Z7126 u74 74),Z1071,Z1071⟩,(R u113 Z2538 113),Z3633,(R Z5198 u36 36)⟩,⟨⟨Z1454,(R Z7267 u108 108),Z1454,Z1454⟩,(R u113 Z2738 113),Z4130,(R Z5354 u102 102)⟩,⟨⟨Z1930,Z7703,Z1930,Z1930⟩,Z2994,(R Z4332 u36 36),(R (R Z5554 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6774 u68 68) u108 108),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2358,(R u63 Z3270 63),Z4720⟩,⟨⟨(R u70 Z1119 70),(R Z7171 u74 74),(R u70 Z1119 70),(R u70 Z1119 70)⟩,(R u113 Z2571 113),Z3735,(R Z5231 u90 90)⟩,⟨⟨(R u32 Z1504 32),Z7296,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2794,Z4192,(R Z5387 u102 102)⟩,⟨⟨(R u104 (R u72 Z2074 72) 104),Z7755,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,(R u127 Z3045 127),(R (R Z4398 u90 90) u107 107),(R (R Z5614 u36 36) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16083 ok16083)
