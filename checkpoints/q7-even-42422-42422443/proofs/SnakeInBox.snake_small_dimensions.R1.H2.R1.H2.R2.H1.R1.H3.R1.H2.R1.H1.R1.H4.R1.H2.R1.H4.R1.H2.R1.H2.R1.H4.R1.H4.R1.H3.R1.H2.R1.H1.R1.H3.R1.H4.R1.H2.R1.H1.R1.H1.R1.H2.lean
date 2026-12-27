import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s38655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 945864778902454335) (lf 57349)) (node (lf 1826959) (lf 927847087293972544) (lf 990895278289027120) (lf 1826959)) (node (lf 178126521434116) (lf 117659019165768) (lf 178126521434116) (lf 178126521434116)) (node (lf 13282196226605860044900) (lf 860278797419986952) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342585993) (lf 3162443) (lf 127558314983528) (lf 11342585993)) (node (lf 10994736874783047434250) (lf 1135039060579942512) (lf 8560226107782356140102) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 131953073193006) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541480) (lf 990868890211549196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 936836693155233928) (lf 3539313) (lf 9002677717688710758412) (lf 936836693155233928)) (node (lf 16443220153) (lf 1080943082922901520) (lf 16443220153) (lf 16443220153)) (node (lf 16711950551) (lf 136351925076026) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 108858027065380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 107214867333178) (lf 9003001981259928535060) (lf 10537361555)) (node (lf 138001260109995) (lf 8855301932278463594524) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305041) (lf 123159127523406) (lf 15101305041) (lf 15101305041)) (node (lf 2056383) (lf 105015708942384) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3506479) (lf 945866978798223434) (lf 1204363)) (node (lf 12953329809) (lf 119859854393416) (lf 1098992666072973360) (lf 12953329809)) (node (lf 1035945575865442498) (lf 119858042454100) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 1004413776705437704) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3277139) (lf 7748299118475156291592) (lf 1155085)) (node (lf 1433647) (lf 864783497096069136) (lf 9002956978249003581520) (lf 1433647)) (node (lf 132506252353681) (lf 9298276001523035996206) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 105013292957716) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3416479) (lf 936830091722522644) (lf 14161436819)) (node (lf 101717107957927) (lf 9298122862643030704144) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 113262583201856) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 127558314950692) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 119859855032410) (lf 134148203610148) (lf 51131384569869)) (node (lf 12953559227) (lf 7896134290838605381660) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 138553095848026) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 127550328922160) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 303109) (lf 3359035) (lf 1004423677142073424) (lf 303109)) (node (lf 56628540203047) (lf 14631329882) (lf 9002956961756329164850) (lf 56628540203047)) (node (lf 58829979639883) (lf 819750795330633774) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868458) (lf 1098953083654496264) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956875) (lf 3539291) (lf 1044909887320358920) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 7084369458605781860368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668838203410) (lf 100061195862070) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104933028069) (lf 936830092729516052) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 10939924496) (lf 990873288056373268) (lf 1237015)) (node (lf 171531867521081) (lf 1080956280015552540) (lf 171531867521081) (lf 171531867521081)) (node (lf 68725987057749) (lf 8043744292016778559552) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 1004411579695415334) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 1080959575597105187) (lf 127550597431332) (lf 121508719763613)) (node (lf 1548445) (lf 95668786593838) (lf 1548445) (lf 1548445)) (node (lf 7315726437) (lf 1117015860944044116) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 1044940128856637490) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 122609640243282) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 123158389325908) (lf 9002956965054864048184) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 864786790799114286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 801717705861644300) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 7748524298456525225992) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 8855274904083629555728) (lf 12550856883) (lf 12550856883)) (node (lf 7852499029) (lf 9298167919530025418806) (lf 7852499029) (lf 7852499029)) (node (lf 16577880247) (lf 1099000914557960212) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237129) (lf 89620667236380) (lf 7748479269057321205780) (lf 1237129)) (node (lf 16711688377) (lf 7084369465202851627036) (lf 16711688377) (lf 16711688377)) (node (lf 138553499295900) (lf 16643981384) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056863) (lf 1099000915765919782) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 864793393975787578) (lf 828760191729549360) (lf 778267)) (node (lf 70922862534705) (lf 102265856262202) (lf 70922862534705) (lf 70922862534705)) (node (lf 6912794663) (lf 105015977697340) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 1098983324787834936) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 990900782491205702) (lf 155655)) (node (lf 4362346525) (lf 1080971125838446656) (lf 945864778902454320) (lf 4362346525)) (node (lf 1630279) (lf 136350717116488) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 105012487651336) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033271307) (lf 3342667) (lf 134153237332076) (lf 5033271307)) (node (lf 15772016811) (lf 6862891436130552741904) (lf 8560235114981610897478) (lf 15772016811)) (node (lf 53331750412305) (lf 9150512897748741242926) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663492304) (lf 105012756578316) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5570207763) (lf 3309941) (lf 891789696731316236) (lf 5570207763)) (node (lf 134153036562610) (lf 9664364560) (lf 134153036562610) (lf 134153036562610)) (node (lf 16644833494) (lf 8265123232001670463546) (lf 16644833494) (lf 16644833494)) (node (lf 17249018101) (lf 122609103093796) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627475) (lf 11274879011) (lf 93461709930532) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 85767544700956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821457) (lf 14362001492) (lf 17248821457) (lf 17248821457)) (node (lf 1958111) (lf 108858027065392) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1004423676739420234) (lf 1597587)) (node (lf 319523) (lf 131954482479176) (lf 1098993765584617520) (lf 319523)) (node (lf 8486466157489704943750) (lf 138549740404820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 945860934235734024) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930116) (lf 3490133) (lf 828737101985251336) (lf 1206980094371930116)) (node (lf 25841409253391) (lf 1008898685172187152) (lf 8560280157574954451026) (lf 25841409253391)) (node (lf 1080987069898670224) (lf 8264979114614571089974) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 1004400583371014164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 6936723450620822208532) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 9298167898639304491024) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 123158187999296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 134153237332004) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 131954482937968) (lf 1044936275599491108) (lf 85837127663781805736280076)) (node (lf 1548475) (lf 981870486714220572) (lf 1548475) (lf 1548475)) (node (lf 1925351) (lf 136355548954736) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 134148203995184) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 81373256810629) (lf 3506491) (lf 114362027966544) (lf 81373256810629)) (node (lf 10847144912192639614982) (lf 16107462768) (lf 7748479288848530505784) (lf 10847144912192639614982)) (node (lf 1486246157188947978) (lf 8855256906177794457646) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7584211051) (lf 1004384090159480844) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3342685) (lf 7305739390291907379208) (lf 11745222795)) (node (lf 62126769446929) (lf 819734302656217104) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605092909203) (lf 117659958689846) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 1004418175557320724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237127) (lf 107212048072720) (lf 6936777493816350752788) (lf 1237127)) (node (lf 16711622839) (lf 6862972507520915324956) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861204) (lf 8855446067257749012544) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 945860936248999974) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730829) (lf 1116999921649516590) (lf 936839987327270950) (lf 121508719730829)) (node (lf 1564735) (lf 1116988376374771758) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 9150566962934502342742) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 1098983324385181746) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 1044956072647655516) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 7674737350748855124028) (lf 128104447402121)) (node (lf 114912858300559) (lf 7896071250339426730030) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 846753702135431180) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 3228009) (lf 9002902895471056437256) (lf 82209907429036952849055752)) (node (lf 16308986035) (lf 105562780467216) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 864793388674187322) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 105014769303588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319061) (lf 13087506460) (lf 9002857866071852417044) (lf 1319061)) (node (lf 32439015923739) (lf 7084387479601361141788) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 117653516222536) (lf 778327) (lf 778327)) (node (lf 974959) (lf 860290894329774122) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 13087752250) (lf 97863783039024) (lf 1319063)) (node (lf 96718788228421268288176160) (lf 1116994973444538426) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638257831) (lf 127556167467103) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 909832140706365500) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1044943972181205062) (lf 1138821)) (node (lf 6510092321) (lf 1135012670153392192) (lf 1098987168514752560) (lf 6510092321)) (node (lf 12027736550504854519879) (lf 14362673238) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136904835899561) (lf 1004400582565707784) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3490127) (lf 630578717843881992) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 7600761199080276983824) (lf 9003002008747719229510) (lf 8633913991695749628042)) (node (lf 62127843385361) (lf 9298122879135705120814) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896947) (lf 1099000914021089292) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3424633) (lf 1098955282677366796) (lf 10134659219)) (node (lf 1499191) (lf 131951059927056) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 927847081589669952) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018089) (lf 115461539381284) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 1376419) (lf 103358119936036) (lf 14698373275)) (node (lf 1548349) (lf 10469670940) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 16643981396) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 114362027737136) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 111057922941002) (lf 1409359877)) (node (lf 1400995) (lf 688163) (lf 127550597431344) (lf 1400995)) (node (lf 57729796874311) (lf 1135030262674980960) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 990866691188293640) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3473751) (lf 7674611221371986198536) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 6862972500923845558288) (lf 9003056064037875679324) (lf 91277957943850287122137102)) (node (lf 50033618231379) (lf 7600923349557583544374) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 846758100181942292) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1243039678521843716) (lf 1597475) (lf 6936741465019331723284) (lf 1243039678521843716)) (node (lf 9076653869361651925142) (lf 819747501627588636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 927847081992372288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 105014500917286) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 878307492130979886) (lf 945864778902454308) (lf 103914386186389)) (node (lf 16980091067) (lf 9150593952646429409308) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 981897974504915022) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 891810589130145842) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617434119) (lf 3326269) (lf 990907379560972370) (lf 2617434119)) (node (lf 100616656707719) (lf 16913031292) (lf 8117459206319666413624) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 102266258800686) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927727) (lf 860278797688422412) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892968591) (lf 3440993) (lf 8560117987306438590472) (lf 13892968591)) (node (lf 1369155863667154960) (lf 8855256889685120040976) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1089988771729391762) (lf 138550679928886) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 1044940126843371540) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 1080953530431176720) (lf 7674674278363839266836) (lf 14429642899)) (node (lf 16711622839) (lf 7600842270470639566876) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 9298239982621621616704) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 1004423674323501094) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 9002956955159259398182) (lf 8117414155484147122316)) (node (lf 516143) (lf 12215189558) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 9298240000213807661152) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1004417078461595704) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 120953527591004) (lf 9740205138888510980100)) (node (lf 127554691580040) (lf 1080983770423492698) (lf 945859283089244220) (lf 127554691580040)) (node (lf 131405532717255) (lf 11677532206) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129454063665) (lf 909832137485139980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520417976457) (lf 3309933) (lf 9002947931467330224136) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 8265006115321614434320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134471) (lf 8855301948771138011194) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 14965669924) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1319049) (lf 1080971123422527516) (lf 9002902902068126203924) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1008923970718318664) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 936853737262678058) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 936849882931986480) (lf 1269911)) (node (lf 9445602264933595545760) (lf 105564391243840) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 630578720997998600) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 1044940129527726140) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1098987173548294214) (lf 1138823)) (node (lf 15100813469) (lf 113262784528456) (lf 945870276460675120) (lf 15100813469)) (node (lf 12027736550504854511622) (lf 16644374648) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1080992019110461608) (lf 891817738707189768) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3293521) (lf 666607514862911496) (lf 13624270987)) (node (lf 1392780) (lf 9150287701274697891856) (lf 8560280153176907939914) (lf 1392780)) (node (lf 12396716473473078771728) (lf 9150593962542034059310) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846332147) (lf 860278798225293332) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3187075) (lf 8560280119092047478796) (lf 12013723795)) (node (lf 65424633258023) (lf 9298086833846011674640) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 1008911876090298432) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 120952655151140) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477269) (lf 11275624532) (lf 115454224236580) (lf 33537319477269)) (node (lf 68723839311901) (lf 131951865233436) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 131955757547606) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 122609640030256) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 945870283775557712) (lf 2483134469)) (node (lf 1315106069256880132) (lf 14362632278) (lf 9002857882564526833714) (lf 1315106069256880132)) (node (lf 7047028745) (lf 7084369475098456277038) (lf 7047028745) (lf 7047028745)) (node (lf 1126030764498567338) (lf 105012488142856) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 3391835) (lf 909801896485978120) (lf 1171471)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 8855301946572114755638) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 909832138022010900) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312389) (lf 878301992559493136) (lf 891794094777827348) (lf 10537312389)) (node (lf 66524816023607) (lf 11275567132) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 963875879145603136) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 1004403883113906214) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 927848737299611694) (lf 990907372917112868) (lf 121508719730843)) (node (lf 16980123837) (lf 837765199477293102) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 981902372551442516) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 945860937054306354) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1044950569250971730) (lf 10134560903)) (node (lf 127005338427527) (lf 1008919579315667022) (lf 7748569360841078079544) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 8264979110216524578862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 1004396184787566604) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175837705) (lf 3539297) (lf 7674692286165279014920) (lf 26939175837705)) (node (lf 11289668611578869858322) (lf 837748700360425488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995624981) (lf 1135007169977679926) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 81371108990996) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 92369916755996) (lf 9002839851673342902292) (lf 10134659209)) (node (lf 1515689) (lf 8855220867485170778140) (lf 1515689) (lf 1515689)) (node (lf 123160135155868) (lf 14362001480) (lf 123160135155868) (lf 123160135155868)) (node (lf 1139548161054572732) (lf 91266713640998) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270351) (lf 1008906383028650038) (lf 7674737340853250474026) (lf 270351)) (node (lf 1564847) (lf 1080963977402253366) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 105013293342740) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 990893079467360312) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9731907719) (lf 3375433) (lf 1098999263142862940) (lf 9731907719)) (node (lf 1400875) (lf 1117015865977405536) (lf 8117477228414757322822) (lf 1400875)) (node (lf 8781650092566125297806) (lf 1135002771931070510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279994892218925104) (lf 945860934504169484) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 720655664502898824) (lf 3441009) (lf 9003001974662858768392) (lf 720655664502898824)) (node (lf 12685041813) (lf 79170474934288) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 12482936890) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 122607894986788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 107214062026798) (lf 9002947938064399990804) (lf 1269787)) (node (lf 103916399648923) (lf 864776895999770652) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600452128) (lf 1135030259721961544) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 105014769844266) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 105564055601216) (lf 101162317971504) (lf 1237135)) (node (lf 1663171) (lf 1135012670488936512) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 1004384089891045384) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440927) (lf 909835982755938374) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 945864786217418822) (lf 90117)) (node (lf 8191210140627507527822) (lf 963875884313002048) (lf 1044938474622779440) (lf 8191210140627507527822)) (node (lf 178127595175940) (lf 119858042454088) (lf 178127595175940) (lf 178127595175940)) (node (lf 13282160193960349040712) (lf 747672311309844488) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 756683911430455428) (lf 3195211) (lf 1099005865245966440) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 756690508969115664) (lf 936857581392625734) (lf 10994736881380117200906)) (node (lf 62127843434569) (lf 136351119769646) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124957392) (lf 1004423672578670604) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 936836693155217544) (lf 3178869) (lf 76969035464716) (lf 936836693155217544)) (node (lf 16443187349) (lf 1116971880478736400) (lf 16443187349) (lf 16443187349)) (node (lf 1843415) (lf 138550948364346) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 122608834625572) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 105564391079971) (lf 9003056024455457079316) (lf 10537361547)) (node (lf 138001260109979) (lf 9150449837458353291292) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 131955220676686) (lf 17248821469) (lf 17248821469)) (node (lf 2023663) (lf 105015977410608) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3522863) (lf 1004418179181199434) (lf 1335435)) (node (lf 15100813457) (lf 123156241842248) (lf 990907372917112880) (lf 15100813457)) (node (lf 963883583311200390) (lf 123156577386580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 936853734980976648) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206973497100812292) (lf 3293523) (lf 8559955857719852957704) (lf 1206973497100812292)) (node (lf 26941189349415) (lf 92368640999440) (lf 8560280156475442823248) (lf 26941189349415)) (node (lf 131956429430990) (lf 7084387493895012302902) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 81370236190740) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 945837291111481364) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 9150566924451595370512) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 12885590080) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 12818677796) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 123156577935456) (lf 1098976173398310948) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 8265069172313467502620) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 131956428636256) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 12818677808) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 1044949475577888848) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 15033720928) (lf 9003001997752602951730) (lf 10846928735012479320070)) (node (lf 1486246157188972619) (lf 7896026214343152943150) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1639378441399517284) (lf 1099000913752653832) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956871) (lf 3178845) (lf 74774038839304) (lf 9731956871)) (node (lf 35737416622097) (lf 819734301850910736) (lf 35737416622097) (lf 35737416622097)) (node (lf 12470512453668972421138) (lf 1008906378532159542) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16980582645) (lf 1004417076045676564) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691175955) (lf 13087408144) (lf 1044916484390125588) (lf 3691175955)) (node (lf 12953526455) (lf 1116985077034582044) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 9150548936441364922432) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 909832139229970470) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386137229) (lf 1080971124630487086) (lf 1099005860212703268) (lf 103914386137229)) (node (lf 2072765) (lf 981880387553411118) (lf 2072765) (lf 2072765)) (node (lf 7852597349) (lf 1117024657037197396) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1044932977064927282) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1098993770618060882) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 131954482479188) (lf 8560280143281303289912) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 105564793733166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 1004400582834143244) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429028706310520840) (lf 3342691) (lf 8117459179931387346952) (lf 82209907429028706310520840)) (node (lf 12282388627) (lf 9150422809263519252496) (lf 12282388627) (lf 12282388627)) (node (lf 6241820693) (lf 864793387868880954) (lf 6241820693) (lf 6241820693)) (node (lf 16577781975) (lf 105014500835364) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515671) (lf 107212853280796) (lf 8117414150532183326740) (lf 1515671)) (node (lf 16711622825) (lf 100066027552796) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 16912449608) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 105014769352746) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 102265520717882) (lf 936846584397054000) (lf 188431)) (node (lf 96716463925156082222497824) (lf 12483625018) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040927463) (lf 115461539487826) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 1099000916973879352) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 990900776048754758) (lf 155659)) (node (lf 6509830173) (lf 1116998268757737507) (lf 990900775847247920) (lf 6509830173)) (node (lf 47834058006599) (lf 138549740404808) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915945) (lf 74773166424072) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885902347) (lf 3359055) (lf 134148204101727) (lf 2885902347)) (node (lf 12550758539) (lf 7084252365015470014480) (lf 945864780647383110) (lf 12550758539)) (node (lf 62127843434513) (lf 9298086850338686091310) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 76973062479884) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 3342709) (lf 945832893065068556) (lf 3422740499)) (node (lf 134152768077972) (lf 117657408552976) (lf 134152768077972) (lf 134152768077972)) (node (lf 1794139) (lf 9150593969139103825978) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 114362027737124) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111123) (lf 11275624520) (lf 990885382684229668) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1008892084880998428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206689) (lf 14630469716) (lf 15101206689) (lf 15101206689)) (node (lf 1958079) (lf 122608834625584) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 1044946171204460618) (lf 7158066364012550996100)) (node (lf 352291) (lf 138551552344136) (lf 1044956066809086000) (lf 352291)) (node (lf 5436416071) (lf 1008926174573494362) (lf 5436416071) (lf 5436416071)) (node (lf 7449960523) (lf 945830694914506760) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321394720907) (lf 3359063) (lf 891787497707962376) (lf 86321394720907)) (node (lf 61026049810471) (lf 1080956279210246160) (lf 9003002015344788996178) (lf 61026049810471)) (node (lf 1080987069898670224) (lf 9297996782744185028662) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 860288693830090772) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678521843730) (lf 3408255) (lf 7748380189865518874644) (lf 1243039678521843730)) (node (lf 135801968418983) (lf 9150666003643397701648) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 131954281152576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 134148203995172) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663780156267462668) (lf 138551552704636) (lf 936852081955274788) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1116978477548601372) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 138554572243056) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 860288695843356722) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3522875) (lf 114356457824336) (lf 1105927)) (node (lf 100617059377319) (lf 16107724912) (lf 8117414170323392626744) (lf 100617059377319)) (node (lf 12175328519692063694858) (lf 9150404811357684154414) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211047) (lf 105012755988492) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3318163) (lf 7674674271766769500168) (lf 13892706443)) (node (lf 1369129474381430800) (lf 7896026197850478526480) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 133605361344659) (lf 123157516910646) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 990896931314827284) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 963877532305375248) (lf 7748434233061047418900) (lf 1499287)) (node (lf 12953526455) (lf 7084333436405832597532) (lf 12953526455) (lf 12953526455)) (node (lf 12839366271999406669852) (lf 9150593972437638709312) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 1004418176765280294) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6936696433977169445004) (lf 1135002771930857507) (lf 945847186716229670) (lf 6936696433977169445004)) (node (lf 532543) (lf 837769597523804214) (lf 532543) (lf 532543)) (node (lf 893029) (lf 9298140915524447191126) (lf 893029) (lf 893029)) (node (lf 3211529) (lf 1099000916571226162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1044956066809110620) (lf 1122313)) (node (lf 128105521160329) (lf 1080981571400237142) (lf 8560181066288524214332) (lf 128105521160329)) (node (lf 131405666967751) (lf 8265006131814288850990) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 891817738975625228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 3309929) (lf 8117504215927661133832) (lf 79724190736521)) (node (lf 16308920467) (lf 7600923328666862616592) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672326) (lf 7896071256936496496698) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 122606955348004) (lf 2039929) (lf 2039929))) (node (node (lf 1220745) (lf 107212853379100) (lf 7748524305053594992660) (lf 1220745)) (node (lf 67623924949035) (lf 837755297430192156) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 119852807913544) (lf 778319) (lf 778319)) (node (lf 974943) (lf 891817740988891178) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 107214866645050) (lf 1098976173398310960) (lf 1319055)) (node (lf 96718788228421268019740704) (lf 1135009371954053178) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911047) (lf 12818677855) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 945860937725395004) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 108864469827654) (lf 1204357)) (node (lf 1319069) (lf 1135014321366990912) (lf 936859778536783920) (lf 1319069)) (node (lf 12027664488512367419398) (lf 14631108698) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136905372803241) (lf 860288693024784392) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3178833) (lf 6789032397843495747592) (lf 11476770955)) (node (lf 12684976269) (lf 7895909104260166680592) (lf 1044943972449714246) (lf 12684976269)) (node (lf 62128917192721) (lf 8265123225404600696878) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 105013292859412) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3449251) (lf 9002812825677532119052) (lf 10403094675)) (node (lf 31339772796967) (lf 136349106503696) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 105558754000960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 115455096930340) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 1597608) (lf 108856349163556) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 117658213859356) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 16912449620) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 114355585286192) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 122609103372362) (lf 2483101701)) (node (lf 1466531) (lf 1335380) (lf 1099005860212703280) (lf 1466531)) (node (lf 57729259986953) (lf 1135039058768003184) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1004423672310235144) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279629) (lf 3490135) (lf 8117333079141820743688) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 783705504831881232) (lf 1098999263142969436) (lf 91277957943849737030778894)) (node (lf 63227757764691) (lf 864791189650931766) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250681444) (lf 891817739512496148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 107213659176976) (lf 9002776801278559600660) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 837761900137103388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8265069192104676802624) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 860285396503117862) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 107214061240366) (lf 1044943972181000228) (lf 121506572230805)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 8043744299713359953998) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 1004411580500721714) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 990907373118521426) (lf 4764917767)) (node (lf 127005875314855) (lf 113262784577614) (lf 8560181064089500958776) (lf 127005875314855)) (node (lf 981897982089117834) (lf 7600896323561772761134) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 1004393985764278284) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 828737105475076104) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 8265069186607118663734) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 1044916484390510612) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 1080971122617221136) (lf 7748461254658811691028) (lf 12282159239)) (node (lf 12953526441) (lf 783712102706954268) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 9298276011418640646208) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975676) (lf 1044940128051331110) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8117414157133615890572) (lf 878307492667850806) (lf 936842186350526506) (lf 8117414157133615890572)) (node (lf 1581247) (lf 100066833104950) (lf 1581247) (lf 1581247)) (node (lf 827429) (lf 9298276037806919712880) (lf 827429) (lf 827429)) (node (lf 3293453) (lf 945860937456959544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188989884648439812) (lf 3227975) (lf 122610311331932) (lf 1188989884648439812)) (node (lf 1044936279962468488) (lf 1135026965952036954) (lf 9002956967253887303740) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 1008901980485648430) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225344864161882050265136) (lf 909804096918732812) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114908697043081) (lf 3342701) (lf 8117513223126915891208) (lf 114908697043081)) (node (lf 12685090995) (lf 9150449830861283524624) (lf 12685090995) (lf 12685090995)) (node (lf 16577650899) (lf 9150449853951027707962) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 105015306240036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515681) (lf 1134996726765027356) (lf 9002920916466635718676) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 864776895194464284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1008926169741606984) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 945860936517435434) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 945857082320945200) (lf 1269903)) (node (lf 1153027620231151776) (lf 1008911880922333248) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 1004379691844468744) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 105015977803836) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1098987168514957382) (lf 1204359)) (node (lf 1319057) (lf 10939433032) (lf 990906273405468720) (lf 1319057)) (node (lf 127008023109831) (lf 16912810108) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 891787499385962504) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 3162451) (lf 6936642379230459625480) (lf 11476885643)) (node (lf 12617859212) (lf 9297861653864642740240) (lf 9003002010946742485066) (lf 12617859212)) (node (lf 132506252353743) (lf 9298167915131978907694) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662547) (lf 747678908379611156) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3219847) (lf 9003001976861882023948) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1080943082922999824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 1080969471201968192) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 122610311200804) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 13087604820) (lf 120952453464100) (lf 33537050976269)) (node (lf 1423205656265465914) (lf 136349911810076) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942187) (lf 136353804124246) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 120959097602096) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 106501) (lf 3211577) (lf 945870277333106768) (lf 106501)) (node (lf 1315106069256880132) (lf 14362894422) (lf 9002902918560800620594) (lf 1315106069256880132)) (node (lf 57729796874249) (lf 819750794525327406) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788193594314408036) (lf 74774039224328) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3440987) (lf 936823494652854280) (lf 3154255887)) (node (lf 1071961176664260774) (lf 9150368766067990708240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63228026183699) (lf 9150449851752004452406) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 909808494965243924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286293) (lf 864780748316999696) (lf 909808493555744788) (lf 1286293)) (node (lf 171528109367350) (lf 92369446404124) (lf 171528109367350) (lf 171528109367350)) (node (lf 68725718605909) (lf 981890277923520576) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 860290894061338662) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 107214061338670) (lf 1098993765584617508) (lf 88521223348365)) (node (lf 12953559197) (lf 864786797241565230) (lf 12953559197) (lf 12953559197)) (node (lf 1597603) (lf 1008923970718318676) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 1004418177570586674) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 1044957723190165586) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 1080977171206242382) (lf 8560226100085774745656) (lf 6715398561535624495238)) (node (lf 1695823) (lf 8855274920576303972398) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 105012756086796) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 3162467) (lf 8117414143935113560072) (lf 44531361882121)) (node (lf 11289920815357227327522) (lf 102264245534736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7852433491) (lf 8043744286519220420662) (lf 7852433491) (lf 7852433491)) (node (lf 16712130775) (lf 122605479493652) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376981) (lf 878297595318222876) (lf 7305757411287486660628) (lf 12416376981)) (node (lf 16711622825) (lf 9150368772665060474908) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 14630469704) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204125884) (lf 122606687453222) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 778273) (lf 1008913531129298998) (lf 8117459198623085019178) (lf 778273)) (node (lf 1581121) (lf 1116992774421282870) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 12818571300) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 1044940129259290680) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11342520455) (lf 3424585) (lf 1099000919389798492) (lf 11342520455)) (node (lf 32438747488267) (lf 1135030262339436640) (lf 9002920943954426413126) (lf 32438747488267)) (node (lf 8781650092566125265038) (lf 113261375242286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 945832893937762316) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674566190327676371080) (lf 3457393) (lf 1044909887589253128) (lf 7674566190327676371080)) (node (lf 16443220147) (lf 963849490866438160) (lf 16443220147) (lf 16443220147)) (node (lf 135804116164807) (lf 117660227125306) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 105015977410596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 100066833752118) (lf 8117513229723985657876) (lf 3959660571)) (node (lf 103916399583387) (lf 7896071240443822080028) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 1117024657037197384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 122606955888682) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 107215269199936) (lf 1098979471933243440) (lf 1564823)) (node (lf 1728707) (lf 1376328) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 105012487553032) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473695) (lf 1004413780866187334) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 945864779774967878) (lf 155653)) (node (lf 1318945) (lf 1008911880586788928) (lf 103361341259824) (lf 1318945)) (node (lf 1459221260487163908) (lf 123156577386568) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13282196222757368004680) (lf 1004393985495842824) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 3244363) (lf 1099005860212703327) (lf 1138699)) (node (lf 12550791339) (lf 6420169578360718196752) (lf 9002947965552190685254) (lf 12550791339)) (node (lf 44535523123217) (lf 138550143057966) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541456) (lf 1044940126306500620) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1204243) (lf 3228021) (lf 828739301008605196) (lf 1204243)) (node (lf 16443220117) (lf 1134986279256653840) (lf 16443220117) (lf 16443220117)) (node (lf 2040023) (lf 8043744288718243676218) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 111063492804644) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 105564391891008) (lf 1098959680724369428) (lf 12550643867)) (node (lf 138001260044443) (lf 10469572636) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304993) (lf 136353267253326) (lf 15101304993) (lf 15101304993)) (node (lf 2023647) (lf 122608163455024) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3244337) (lf 990902981514461258) (lf 1597579)) (node (lf 15101075617) (lf 123158389325896) (lf 1044950569250865200) (lf 15101075617)) (node (lf 1035941177349128326) (lf 131952670539860) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 936823495659749384) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094371930122) (lf 3342675) (lf 9002677715489687502856) (lf 1206980094371930122)) (node (lf 61026184060971) (lf 11275468816) (lf 9003002014245277368400) (lf 61026184060971)) (node (lf 123159329751184) (lf 102266795671606) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 860285395295158292) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 3539325) (lf 1098959680723779604) (lf 1220629)) (node (lf 101717107859607) (lf 8855446040869469945872) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 117660629778496) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 7248535588) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 123158389915744) (lf 891813885987192868) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 9150512887853136592924) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 136354475212896) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 7248535600) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 1044949469739343952) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 15033983072) (lf 9003056040948131495986) (lf 10847144912193109418018)) (node (lf 1486237360290619402) (lf 8043600166933097791534) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868452) (lf 860268902083624972) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745239183) (lf 3244381) (lf 1098953083654111240) (lf 11745239183)) (node (lf 62126769446959) (lf 100065222246416) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605361377491) (lf 113261912113206) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 945860935041040404) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 81371108605972) (lf 5838921751)) (node (lf 12416639145) (lf 1134999475544096796) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 9298122889031309770816) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 936853736994242598) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572181645) (lf 1116988373152940067) (lf 134148204101668) (lf 121506572181645)) (node (lf 16980091037) (lf 1008901985317683246) (lf 16980091037) (lf 16980091037)) (node (lf 860261) (lf 1135043453861691476) (lf 860261) (lf 860261)) (node (lf 3293443) (lf 1044957721042681906) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 1098993765584724050) (lf 13355901063)) (node (lf 101716168335497) (lf 981902379597906006) (lf 9003002001051137835064) (lf 101716168335497)) (node (lf 114912858300615) (lf 7600923345159537033262) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 860288693293219852) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 8560181037701221892104) (lf 82209907429036952849072140)) (node (lf 16308953267) (lf 9297996761853464100880) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 105565599039546) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 91265840758820) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747849) (lf 10469269532) (lf 8560136008302017871892) (lf 10805747849)) (node (lf 1531963) (lf 819740899725983772) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 113255335444552) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 860285396771553322) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 107214866546746) (lf 945853783786012720) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241712) (lf 102265856360506) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577798375) (lf 122610311200831) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 891817742196850748) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162407) (lf 1004423676470984774) (lf 9518673074317735018500)) (node (lf 4362346513) (lf 1116998271643877440) (lf 1044943972181000240) (lf 4362346513)) (node (lf 56630687948871) (lf 13825802318) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 860285394489851912) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033517067) (lf 3440975) (lf 134155384815724) (lf 5033517067)) (node (lf 15772115115) (lf 702640711539064848) (lf 9002956972751445442630) (lf 15772115115)) (node (lf 62128917192777) (lf 1080959575597416494) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679251) (lf 122604942622732) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3252619) (lf 990868890009862156) (lf 3422773267)) (node (lf 134153036513428) (lf 119856431841296) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398278219) (lf 9298167921729048674362) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 114355585286180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 13087604808) (lf 97859890708516) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 1134992876326420508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821409) (lf 15033172052) (lf 17248821409) (lf 17248821409)) (node (lf 9445859000902036996286) (lf 111063492804656) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3227955) (lf 1044957722653294666) (lf 1089541)) (node (lf 417827) (lf 13825761358) (lf 120953527566384) (lf 417827)) (node (lf 7047028807) (lf 1080987067146436704) (lf 7047028807) (lf 7047028807)) (node (lf 7181262891) (lf 1004418174752014344) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3408215) (lf 936823494652755976) (lf 9731940491)) (node (lf 91276186993368266130636814) (lf 1134999474738790416) (lf 9003056058540317540434) (lf 91276186993368266130636814)) (node (lf 131956429430928) (lf 864791188845625398) (lf 131956429430928) (lf 131956429430928)) (node (lf 66528306159701) (lf 1004403881905946644) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1243039678052057092) (lf 3506559) (lf 9002758786880050085908) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 9298239956233342550032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 136352327729216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 134155384815652) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 819750800632234030) (lf 945859281344233508) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 8043744272225569259548) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 138555109113976) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 860290894866645042) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3244349) (lf 1098992666072973375) (lf 2617319431)) (node (lf 96218610196615) (lf 16643981347) (lf 7674737348549831868472) (lf 96218610196615)) (node (lf 129207314800843) (lf 9297978763947629002798) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 76972189581324) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3375457) (lf 7748461248061741924360) (lf 11745222791)) (node (lf 1369155863667154990) (lf 8043600150440423374864) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1089990970954113218) (lf 131953610063926) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 990873288258060308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 1008895936393117712) (lf 9002812830075578630164) (lf 1761431)) (node (lf 136902151184567) (lf 783712101901647900) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492374438441861148) (lf 9298167925027583557696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224522429) (lf 990896932522786854) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117288054694580748428) (lf 1135014320159031342) (lf 990883183661023270) (lf 8117288054694580748428)) (node (lf 516155) (lf 864791195288076342) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 8855446079352376918102) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 891817741928415288) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188959098322862084) (lf 3342661) (lf 1044957723861254236) (lf 1188959098322862084)) (node (lf 101166412513416) (lf 1135024766928781398) (lf 7748569363040101335100) (lf 101166412513416)) (node (lf 114912858267791) (lf 9150449847353957941294) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 891789698409218060) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059469) (lf 3178861) (lf 8560226073697495678984) (lf 114908697059469)) (node (lf 133602945163411) (lf 864770298930003984) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 8043645209526441345082) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 12818186276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1515669) (lf 981891931620196380) (lf 8117459186528457113620) (lf 1515669)) (node (lf 94902964506261946789871642) (lf 102265050841116) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 136347495596104) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 1004411579963850794) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 1008908582051905594) (lf 891813885987192880) (lf 1564833)) (node (lf 869299194305118368) (lf 105564391145536) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 134153237332063) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 990896933999181884) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 108858899685446) (lf 1335429)) (node (lf 10805813393) (lf 1335368) (lf 1044946171204288560) (lf 10805813393)) (node (lf 12027736546106405347334) (lf 15033761888) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664621465828) (lf 1004403881100640264) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624254603) (lf 3211601) (lf 7305541231908302716936) (lf 13624254603)) (node (lf 12617859212) (lf 8264843985735028801552) (lf 9003056051943247773766) (lf 12617859212)) (node (lf 12396716473473078771784) (lf 9150566940944269787182) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7718199347) (lf 81370236092436) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3506553) (lf 8560117989505461846028) (lf 12013707411)) (node (lf 65424767508531) (lf 138548129792016) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439179) (lf 963875879145504832) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712016057) (lf 122609640030244) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 113260973285454) (lf 111055640854564) (lf 1286173)) (node (lf 68723839311931) (lf 119857237147676) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 119861129461846) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 115461539381296) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 73733) (lf 3359031) (lf 1098989372571549770) (lf 73733)) (node (lf 160531180961796) (lf 1597524) (lf 134148204101680) (lf 160531180961796)) (node (lf 7047094345) (lf 1135043456814514296) (lf 7047094345) (lf 7047094345)) (node (lf 16846250155) (lf 1044940126038065160) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3539287) (lf 828737101985349640) (lf 10537246853)) (node (lf 96218744414351) (lf 95667175669776) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026200147) (lf 7896071254737473241142) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087124272316500) (lf 891794096455729172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220755) (lf 878297594512916496) (lf 828743699055116308) (lf 1220755)) (node (lf 9076653868811560468630) (lf 864783497901375516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 9150512907644345892928) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 1004400584578973734) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 11678277678) (lf 945870276460675108) (lf 103914386186381)) (node (lf 1581245) (lf 9150666010240467468316) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 8265105228598277226574) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 936846585403932722) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 1004423677276291154) (lf 4765048839)) (node (lf 100617059360903) (lf 963883583041880142) (lf 891813888537444408) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 837765193840148526) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 860280996711710732) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3490145) (lf 9002839845076273135624) (lf 1187857)) (node (lf 32439284424723) (lf 9297978747454954586128) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 1008906378532257846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1044957719029415956) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 1116982327450206224) (lf 8117396136133673811988) (lf 14429642887)) (node (lf 1581241) (lf 7895990175650529263644) (lf 1581241) (lf 1581241)) (node (lf 139103322218653) (lf 13825065032) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 1044926379995160614) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270363) (lf 12215148598) (lf 1098971775351783466) (lf 270363)) (node (lf 1564859) (lf 963870387090407478) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 105012756471820) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 1004418177973239864) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989885118226438) (lf 3260743) (lf 1098999263142838335) (lf 1188989885118226438)) (node (lf 1044936279962468488) (lf 1080987066810892384) (lf 8560280145480326545468) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 1080959575597318190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 1004413776973873164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114909770817677) (lf 3285391) (lf 9002956938666584981512) (lf 114909770817677)) (node (lf 12416606357) (lf 9298023783451228373008) (lf 12416606357) (lf 12416606357)) (node (lf 14430134423) (lf 12482838586) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 122607492284452) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1515657) (lf 1135014318951071772) (lf 8117504222524730900500) (lf 1515657)) (node (lf 94905178124557991190806554) (lf 105563585773596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 1080987063388209224) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 990896932791222314) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 990893079265738800) (lf 1564827)) (node (lf 1153027620231119008) (lf 1080969474960392256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 860268901815189512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1098983325056270396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 1099000917913403462) (lf 1335431)) (node (lf 1581217) (lf 13086916680) (lf 1044949469739221040) (lf 1581217)) (node (lf 118211393151111) (lf 113260972638286) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465768) (lf 1004411577682149384) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624369291) (lf 3195219) (lf 7305577260705321746440) (lf 13624369291)) (node (lf 12617859212) (lf 783718703803252752) (lf 8117513262709334491216) (lf 12617859212)) (node (lf 123709085573265) (lf 9150666020136072118318) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 1004393986301149204) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 3375485) (lf 81367081975828) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8265105194513416765456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1116998268757803072) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 127556167467044) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 117659019796566) (lf 127550328537124) (lf 51129237020685)) (node (lf 1423205656064114716) (lf 138548935098396) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13060808272824844976162) (lf 138552827412566) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658034753) (lf 120952655151152) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 1004418179583852624) (lf 2483200005)) (node (lf 1368103) (lf 14630469667) (lf 9002920932959310135346) (lf 1368103)) (node (lf 12101532530700077023240) (lf 100067235512366) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13429788193594314408036) (lf 122604674187272) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3473755) (lf 945830694041813000) (lf 5301739535)) (node (lf 1071961176664260750) (lf 9297942718657935556624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512453668972429395) (lf 9298023804341949300790) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16712114419) (lf 1004413777510744084) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220741) (lf 878307490117713936) (lf 936830091722620948) (lf 1220741)) (node (lf 1405189058732695606) (lf 981877088213221404) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 51133398294557) (lf 1008911876090396736) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 1004406082137194534) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 963877534318641198) (lf 1044956066809085988) (lf 103914654638221)) (node (lf 16980123837) (lf 95668786495534) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 1008926169741606996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 990896933328093234) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 115461539594322) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 1080977173353726030) (lf 8117513249515194957880) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 9150422825756193669166) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 76972189679628) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 3228003) (lf 8560136001704948105224) (lf 44533509398541)) (node (lf 11289920813158002606098) (lf 7600896307069098344464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5704933397) (lf 8265105215404137693238) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 1098983322371915796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237141) (lf 837759151358033948) (lf 7453331363877431509012) (lf 1237141)) (node (lf 2039993) (lf 9297942725255005323292) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520860) (lf 15033172040) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 1098983323579875366) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 1080971125167358006) (lf 8117513241818613563434) (lf 221207)) (node (lf 35738222010417) (lf 1135007172930797622) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 105015306608690) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 1044936275599810616) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9731907717) (lf 3457353) (lf 127556167499880) (lf 9731907717)) (node (lf 10994520702000933650442) (lf 1135030264486920288) (lf 7748569368537659473990) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 11677630510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 1004418175020449804) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936828446616682632) (lf 3482023) (lf 9003056017858387312648) (lf 936828446616682632)) (node (lf 16443138197) (lf 981863889644355600) (lf 16443138197) (lf 16443138197)) (node (lf 118211661586583) (lf 123157785346106) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 122608163455012) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 107214598897718) (lf 9002956945263654748180) (lf 6107144219)) (node (lf 138001394393259) (lf 8043645193033766928412) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 13825114190) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 1098983323848310826) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 12886237248) (lf 936852081955274800) (lf 1826967)) (node (lf 5704851461) (lf 113260972589128) (lf 5704851461) (lf 5704851461)) (node (lf 66528037642341) (lf 74773166325768) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 936857580520210502) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 1004418178912763974) (lf 90119)) (node (lf 2214830097) (lf 1008913531800387648) (lf 936857579513495600) (lf 2214830097)) (node (lf 178127595274244) (lf 131952670539848) (lf 178127595274244) (lf 178127595274244)) (node (lf 136905372803303) (lf 860280996443275272) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3293515) (lf 1099005867393450088) (lf 2885787659)) (node (lf 11745452171) (lf 6715317483540607893520) (lf 8117513257211776352326) (lf 11745452171)) (node (lf 62128917192783) (lf 8265069182209072152622) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731804368) (lf 1044957718492545036) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 3277173) (lf 846753699786522636) (lf 3422724115)) (node (lf 103366442500244) (lf 113259361976336) (lf 103366442500244) (lf 103366442500244)) (node (lf 2040033) (lf 8265105217603160948794) (lf 2040033) (lf 2040033)) (node (lf 141303956283625) (lf 111057050353700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 107215269986368) (lf 91262686642212) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 927827290380369948) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345474257) (lf 138552290541646) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023615) (lf 108864469516336) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3309873) (lf 990902975072010314) (lf 1335443)) (node (lf 303139) (lf 131952334995528) (lf 115455969345584) (lf 303139)) (node (lf 1035945575395639430) (lf 136350717116500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1004417075240370184) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094170578948) (lf 3424597) (lf 74770012209160) (lf 1206980094170578948)) (node (lf 61026184060967) (lf 92368641097744) (lf 9003056057440805912656) (lf 61026184060967)) (node (lf 131955422773392) (lf 837769591886659638) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 801722103908155412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243008891726479364) (lf 3359103) (lf 747678905225494548) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 9150593946049359642640) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 119859653066816) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 14966161444) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 131952670957680) (lf 990893079265738788) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 9298086840443081441308) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 138553498501216) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 134153237332016) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 1044957723055947856) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 16107044899) (lf 1098976173398786098) (lf 10847144907794593103878)) (node (lf 1486246156383641610) (lf 8264961095818015064110) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1957999) (lf 666609717040283660) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3277149) (lf 9002812823478508863496) (lf 13892722831)) (node (lf 62125695688721) (lf 7600878292670588829712) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953375891) (lf 12214501430) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 945837291984273428) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237139) (lf 927848735286345744) (lf 1098959680723877908) (lf 1237139)) (node (lf 1515703) (lf 6715398554930970476572) (lf 1515703) (lf 1515703)) (node (lf 68725718556701) (lf 8265123235300205346880) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 1004417077253636134) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 1116988376039227438) (lf 828753594659766310) (lf 121508719730837)) (node (lf 16980091037) (lf 1080959579355742254) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 8265123247394833252438) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 105015306715186) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 1099000918718709842) (lf 13356032135)) (node (lf 128105521160359) (lf 1008923975214694486) (lf 1044936275868319800) (lf 128105521160359)) (node (lf 131405666967755) (lf 864786791604420654) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 860290892316508172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 891787500258377736) (lf 82209907429036952849072136)) (node (lf 12550824083) (lf 864770298124697616) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262509879316) (lf 7600923351756606799930) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577650871) (lf 122606686879780) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458901) (lf 10940022812) (lf 846758101054357524) (lf 12416458901)) (node (lf 33539064487979) (lf 8264961085922410414108) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 963883575726948424) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 860288695306485802) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 12483584058) (lf 1044932977064558640) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 1080966176425508922) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 120959097626716) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 1004411581171810364) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1044943978019749958) (lf 1106053)) (node (lf 6509830161) (lf 1116999922857476160) (lf 108858899480624) (lf 6509830161)) (node (lf 47834057990151) (lf 1376340) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388457) (lf 801715506838388744) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3457359) (lf 630578717038575624) (lf 9597722763)) (node (lf 15771984011) (lf 85771570872336) (lf 8560280150977884684358) (lf 15771984011)) (node (lf 53331750363153) (lf 9150548926545760272430) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 1098983321835044876) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3375481) (lf 1044912086343614476) (lf 5570453523)) (node (lf 134153036562580) (lf 123154966773776) (lf 134153036562580) (lf 134153036562580)) (node (lf 67626206978123) (lf 12885491776) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712114361) (lf 122609505796132) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 1376291) (lf 101158828245028) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 113260167282716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 16107044948) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105473) (lf 122609103093808) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3277107) (lf 111063493083210) (lf 872488965)) (node (lf 1368227) (lf 13826023502) (lf 1098999263142838320) (lf 1368227)) (node (lf 4899528713) (lf 1117015864165466208) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 990896930509520904) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3424599) (lf 1044909887320260616) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 6715398548333900709904) (lf 1044956067077619804) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 105565330604086) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 860290892853379092) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 765693303735009300) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 9298275985030361579536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 138551351017536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 860280998456541222) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 878301994572759086) (lf 936857579513495588) (lf 86322065875085)) (node (lf 12685107357) (lf 8265105201110486532124) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 963883575726997582) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 891817741525762098) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 1099000918584492112) (lf 4764803079)) (node (lf 127005338443943) (lf 16644595832) (lf 7748524324844804292664) (lf 127005338443943)) (node (lf 120410416439435) (lf 7084387489496965791790) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 122604942032908) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3408225) (lf 8117396129536604045320) (lf 13892706439)) (node (lf 1369155862660497424) (lf 8264961079325340647440) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 981902380672499858) (lf 136351656640566) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 1004423673115541524) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 1008913528579162128) (lf 6936804515414115024916) (lf 12282159251)) (node (lf 12416639145) (lf 95667980976156) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 9150666030031676768320) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 990883183862710310) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 878304194132918326) (lf 9002812839971183280166) (lf 8117414157133615939732)) (node (lf 516151) (lf 100066833006646) (lf 516151) (lf 516151)) (node (lf 958565) (lf 9150666047623862812768) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 1004411580903374904) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3162439) (lf 120959097733212) (lf 9740205138888510980100)) (node (lf 127555698237606) (lf 1008926176385433690) (lf 8560226102284798001212) (lf 127555698237606)) (node (lf 131405666967695) (lf 9298023799943902789678) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 1004411577950584844) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697059465) (lf 3244397) (lf 936823496532164616) (lf 114908697059465)) (node (lf 133603213598867) (lf 7896071233846752313360) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 8265006138411358617658) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393785) (lf 6375735332) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416458889) (lf 1008913529384468508) (lf 8560181044298291658772) (lf 12416458889)) (node (lf 94905178124558541550665770) (lf 7600896313666168111132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 138546787287112) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 909832139498405930) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 1008913531397734458) (lf 909828284765110320) (lf 1826977)) (node (lf 1153027620231151800) (lf 12886278208) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 860264503768612872) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 990895278490615868) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 122608834936902) (lf 1597573)) (node (lf 12953329821) (lf 1597512) (lf 1098989367538040880) (lf 12953329821)) (node (lf 12027736550504451858438) (lf 16107503728) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9150666052579048063144) (lf 860290892048072712) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3244369) (lf 8559919828922833928200) (lf 11476787339)) (node (lf 1540266) (lf 8855139796094808195088) (lf 9002947967751213940810) (lf 1540266)) (node (lf 12396644407632502259728) (lf 8855446057362144362542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577896691) (lf 122605478903828) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3539321) (lf 8560181039900245147660) (lf 14161191059)) (node (lf 30239992635415) (lf 9150512881256066826256) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 981890277923422272) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 120959097602084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025429) (lf 113262785265742) (lf 114354578391076) (lf 33537051025429)) (node (lf 68723570860061) (lf 123155772080156) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 123159664394326) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 115455096930352) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1099000918181838922) (lf 1409392645)) (node (lf 160535408844834) (lf 14362001443) (lf 9002839868166017318962) (lf 160535408844834)) (node (lf 5436416009) (lf 6863008546213539004462) (lf 5436416009) (lf 5436416009)) (node (lf 15772246187) (lf 1044909887320743944) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3359067) (lf 891787497708060680) (lf 702640716170477700)) (node (lf 131403384971431) (lf 783705505637187600) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 8265006136212335362102) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 1004411578487455764) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312403) (lf 819744752043212816) (lf 846758097833033748) (lf 10537312403)) (node (lf 1515577) (lf 92369446305820) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 9298086860234290741312) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 860288695038050342) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 13087653934) (lf 990906273405468708) (lf 121506572230797)) (node (lf 12953559197) (lf 819750800967778350) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 1004417078058942514) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 1044950575089516626) (lf 9597689991)) (node (lf 127005875364007) (lf 1008919577168183374) (lf 9002902921859335503928) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 7896044228741662457902) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 765688908842614796) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 3514795) (lf 7305757404690416893960) (lf 26939175854093)) (node (lf 63225878470707) (lf 7084387473004291375120) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820755) (lf 1080963973643927606) (lf 6241820755) (lf 6241820755)) (node (lf 16712130803) (lf 105013293449236) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 8560117993903508357140) (lf 14429905047)) (node (lf 16711688377) (lf 8264925057125391384604) (lf 16711688377) (lf 16711688377)) (node (lf 138553499295962) (lf 688200) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153060609606779068) (lf 105014501408806) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270359) (lf 13087719478) (lf 9002812842170206535722) (lf 270359)) (node (lf 1564855) (lf 1008906383364194358) (lf 1564855) (lf 1564855)) (node (lf 16376463589) (lf 122605479125012) (lf 16376463589) (lf 16376463589)) (node (lf 3375377) (lf 990896933730746424) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188989885118226436) (lf 3342663) (lf 1098999268176199772) (lf 1188989885118226436)) (node (lf 127555698237576) (lf 1080987068958376032) (lf 7748542346939895201862) (lf 127555698237576)) (node (lf 8191291231262545068174) (lf 1116988373153153070) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 936825694683004940) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114909770817673) (lf 3375473) (lf 8560280116893024223240) (lf 114909770817673)) (node (lf 16443187379) (lf 9664266256) (lf 16443187379) (lf 16443187379)) (node (lf 16577650887) (lf 1135009369000837178) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 105015708942372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302433935496) (lf 95668787241006) (lf 8560226080294565445652) (lf 828750302433935496)) (node (lf 103916399648939) (lf 7600923335263932383260) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695248) (lf 1117015860944044104) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 1044940128319766570) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 1135014320964337722) (lf 1044936275599491120) (lf 1826971)) (node (lf 1630403) (lf 1116998271979421760) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 666607518017028104) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 909835989198389318) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 936859779543466058) (lf 1597575)) (node (lf 1843361) (lf 117660831105096) (lf 114356457701424) (lf 1843361)) (node (lf 127007486173319) (lf 117659019165780) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621449384) (lf 909801897895477256) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 3227987) (lf 7674512142180183867400) (lf 13624500363)) (node (lf 1540236) (lf 837761899331797008) (lf 8560235120479169036368) (lf 1540236)) (node (lf 132505178595473) (lf 9298239972726016966702) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 860280997248581652) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3391869) (lf 846758097832935444) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 9150548910053085855760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139035) (lf 1135012667535720512) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 127550328922148) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 117660831776854) (lf 7248150564) (lf 51131384569877)) (node (lf 1423205656265465884) (lf 927827290783072284) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892581) (lf 123159932829786) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 127556167467056) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 172037) (lf 3326265) (lf 990906273606893648) (lf 172037)) (node (lf 30239724199943) (lf 14631067738) (lf 9002947954557074407474) (lf 30239724199943)) (node (lf 1663051) (lf 7600878309163263246382) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 1098983321566609416) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301985295) (lf 3490139) (lf 990866690986606600) (lf 5301985295)) (node (lf 1071961176664227982) (lf 6863008529720864587792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470404365078758055954) (lf 12214403126) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980549875) (lf 936853735786283028) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 107212047974416) (lf 945837291111579668) (lf 10537312389)) (node (lf 171531867463734) (lf 1008898685977493532) (lf 171531867463734) (lf 171531867463734)) (node (lf 68725718605853) (lf 1080969471202066496) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 891817740720455718) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 1008913530592428078) (lf 1098999263142838308) (lf 121506840682637)) (node (lf 139101174472861) (lf 11678318638) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 1080983764853276756) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 990889780932476978) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 115455969452114) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 117660831105108) (lf 8560235107285029503032) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 9297996778346138517550) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 860285394758287372) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3260771) (lf 7674737322161552801800) (lf 44533509398537)) (node (lf 11289920815357025861650) (lf 8264979093723850162192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158293) (lf 8855446061760190873654) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 1098959680724262932) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376969) (lf 864780749122306076) (lf 7674692292762348781588) (lf 12416376969)) (node (lf 12953526441) (lf 6863008536317934354460) (lf 12953526441) (lf 12953526441)) (node (lf 138553297944732) (lf 16107044936) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 1098969576328912934) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 1135014320695902262) (lf 9003001993354556440618) (lf 221199)) (node (lf 35737953509409) (lf 864793394311331898) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274535) (lf 105015709261880) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 105015709368376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11342520453) (lf 3539273) (lf 127550597431391) (lf 11342520453)) (node (lf 10994736881380318601250) (lf 1117024662070427760) (lf 8117504250012521594950) (lf 10994736881380318601250)) (node (lf 1712209) (lf 123156980039726) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 990896930777956364) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 3506545) (lf 666609713886167052) (lf 936836693155233932)) (node (lf 12685090965) (lf 1008885487811231760) (lf 12685090965) (lf 12685090965)) (node (lf 9076798001593970114710) (lf 131953878499386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 108864469516324) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 102265857007674) (lf 8560280123490093989908) (lf 6107389979)) (node (lf 102816351084699) (lf 8265006121918684200988) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450596896) (lf 117661569302606) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 105015306240048) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 13087801408) (lf 945859281344233520) (lf 1564815)) (node (lf 178127595274312) (lf 11274977352) (lf 178127595274312) (lf 178127595274312)) (node (lf 66528037642313) (lf 122604673597448) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 1004417079401119814) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p38655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1394895540d8a864f42a05c3d9018a4c12a04c2090726501e0bd81a6a80b063c0608202a8031e6c2b493fd096222dc45c89291242233445694010af5500e0bd856927fa12c445b88b9125224843f588ad034e50060eb84eca7ff1e6c2a193e5041623640d387f590c21fd29e8c21127a14ff60bf871f0962144a9fdc21b02ed4fe639383888aff15942bf53f78ae215b428453f58bd2186a9f9c20f27d54fc632b86550b794fbe1eb814b06594fb6105854327d715943cd857b27d31bd49f3c8d11223244c48853e58aca082c2a1857aa7c702cc0e853e1a302137495553df8ee61dec3a853dd807e04b49edc8170809134635384d0a7b3060c05781caa7af1e9c3a951d1a25a13748e852739dc213748335169a2d2137493953d5a28e137491444d1824213429e9cb9b0a8636929e8c5650f4615ec9a783e8a79f0fe431b85bca79b16b400f826087170f541c553cb83ce07c40bb53c983de07f40bb53c7a7724f1610981f1039d4f0e08b84d2a783016c13053bf8ade15c426653bd8be217b43c653bb850a0e2216ec22d05b94ee61098176a76f0b1c63653b587f6045c26853b38e4e0e2a9d8cd2d17360e4c68053458f4e4d129d7c3fb09a123ae03988eb0f9b232c3e653ad82960cca9d5c3f70bce109247bc22f0bd209721f8c3d3043a0ee41f8481b91ee206a9d4c0bb05610e361ea838ca74f0f54393838ca74b085405980fe857f0f6415f53a38b8a18129d0c2bb273f198c32f85bca73b08ac043828287eb1edc1fa539b887217142025399902a1f42882d399216a036c882539981ba037c84952eb8c5a4bac9ca539780764e4a9cac22b011a0a0a9c9c5cb080d21ae465886aa5ab042401e84df261243ce3f2812c8fcf232c3f3481790da1fa642987e8902343cc26d90f88fb316a42d587328da316842d187328ceb17cc96a41438926083c3cf85650c9e0f4405d8365119a234c49488fd0fee206c49387d911f64e3c15880e501ce19d433b82790bbe0134043802f0c5217041418819102e232c48687c511ba2044006859d0492050c36881e50ede05e438c838ca7231edc11283f2a71f193c1e882c701760aba9c6c0c501fd0efe1df938b8f560fca9c4c79707cd4e1e2b2879f092615f29c2c22107e51d6e05980af0eb6017c01553838b96100a9c0c0db161d4dfe2e4937d806608e29bdc5c90e72190a9bcc5cd0c5208ac043823b050220544005377a6be1e943c6537587ee15cc2b88428a6e7088c9ae4829811a0a02081c919105103f608181eb01f903ee06380faa6e3048426a536f806a100c037c06f0f971f2c432534b87964d2a9b6c03508050bb601592dd05da0cc29b5c09508a54da62b892df00560604101536790aa4d96494881aa6c715942be81a526c3233c3f6c9210fd94d7e39187210b794d76062810084bf08bc12f535b812a115296ac22f25a94d661e983f4a6af1c942a9875688f315cc0688478a6ab025422b5353878e1d629a8c56504224d2c2be934f90ba235646b88d4a69b0ef43a9534b84220faa9a4c71f02fe0dc29a3c3d50e5e4d1632a878c83a715bc1ea87310f1907460e881e703a54c962ce93250c854d0e2728107025d4d062f08055082d4cfe11c8071267b200c3e5c91b0f954cee32d8684a67303cc05b5337809e01ca99ac7270f194cce3d38750a6631904997c8ef10094cb63928750a65700bc06d80a2a6531eec43153278b4a167c212532591da246446d423b844e00e411d53238c4e18fa990c195025d4c7e314863ea63b100c98dc6432633219c477c90d11dd4c5e39c86b68f871f0c48386b6a62b1b9c0ab83309103220448c8862a62719a4253531191022464400530f82ca0564101530d8b9e00fc2728406a617137c084812ea613174411d47e5900e1c1e47a87e48e031c04383878ca60f196434253058cb60afa981c7250a594c0630a92fd8e0a1a26388878c8c8b0fe497e43258bd2099c192806304c1190632285930c811a0e34187750d114bfe3138642a5fb18dc04f8454a5f716f433386990f1904460898111040511e63328478a5f30f6415e52b98ae6199423e475b835e06ec057820302224ae23acc7590ee21d6a95cc22f016e00ac0d781bb25714bde0a5834702ed4bd62b98478a5e71dbc33b892711ef24a447b486f923222023ddc7bb10dd4bc6437891911c9205648c8814a5df21c4441483f829a080a3e4c7c9107d22863e188a091cf177420a47bf8f7e239a417c7c3105d21c63df8870a5db189c223480f901e246c41552eb888e1f1c40c52e98c864b9e440891911d94b96321863f0f2619da443c91b101d0ae61ec82b88f8f1f1c443480d92322032971c8d325c323f43ec52df82a2055401552dd82a6053c01552db8292051c01543f387a60fca96cc725030e14b296bc0bb0586039a96ac06704c10e961d2821707e54b4e420892912390fa61e583e8a5a31de43ba828705794b3e0c1818708ad4b36117801f0b5a098a965c4e109ae498211cc22704714b263bc877105160e32963ca41096228ea504c7790ee206141c549c3926a282449e82c7136124d649a89c30586254a95ed2bd13fd4b1616282c915614afe95f92c1258735742498af6a58312342418d80a57f368c588848f1abd24d616282c912694af64db82c514954aee02f92b980c6080a95bc2c505922aea95ac21107cd) (ReplayFast.packedGroup 6 0x874a50c35f26b1527e05880ad00554d462b0852e8e83102c369c6d5028a13ba328c71d02f60f342a287950416159446688cf10821fb4483837306e2069c0d487410e7e4d4404386290d1e041c31f88ed102a040c46d828105ba1b4c32888dea93b0204a4dc21b01f152660a58330a9270b0c05d9492a92f0a64a4ac047016d524e1f4947101c95246395818905de0e3aa47c28525f124963fa8924a91b05fc38f8372a9170a4414c548980b6097aa43c5e904bd521610c85550b1d520e0c3852ea90317cc213547f8b9a5074a3ed32f0c8551a61059468a8f70644398852e8cf30dcc13c92f88ce719e43af8672a8f30824a395477a8da51d642e88d50afd51ce3d083e8a8e31f6c42e546f818a4be2a36c7a307d151ae0ce9142a8d34e1ca33d36103515196062944ca8c71e8c1f49461a69e15f2a2fc5d50c35517647d8676a8b71c9429754598c9a102c231490190be2402a2bc40b0879515602c8082a8a705f438d84b10a25514646a88fea89f0314142944d8cb64be2a25c66525f1512632982b0a88f09e4a22c0a10531510e4508868a883241c46743f587a60fd2a1fc85d11aa504aa1ec86b0ff9016602b8059040550ee00687fca85708749ac5427824a05daa0fc1e511c150163ee8900a807196423d54018b9e509a9fec6590cfd4eee05e80e6a75b1e549d4c5450af54e8642487950a8a23542bd539b8cb60aea9c4c84b11b14d8e13c8372a6a31cfc2e4874082870f540a1475b808e1d6a9a2c53d28050bb61eb82ec857b08bc15e53438d9a500299fc3d727594c5e1ec93a0a613082c9b152eb80664cfa96bc22f283d4b562e89316a56b0f2c9a8492f87aa50aa496c56f280924ae2b393fc925300d49cd49278e464d12490c08d25d5247e1e893a892370f649dd491987964e22489c22725a920a63168828921b00f498448fd8ba208e246bc03f2685232e2e3823885b308b416c4235844e08d21f5c3cb07d50abe1e882ae84ff08ac13f428384560a0a140c22b050122fe10692d68afb15942be431d879e0c72124c229049109161148244848f08a412342438452090a158c3d105610ab61e882ac863f0f3c18f431b879e0c6a1b7c3cd06dd0ace1e882b2846f089c11b427d845609f216fc22d05bd0b6e11682da90c30f2c95a43e787960f9a1f2c3cb07c90f8e1e583e288c315ac23047f990c21fe242fc86110bd212e430884a9047218441147dd90c21f720f2c8d703c922a646b88a88fe7235c3f9489191ae2242429c8d7117d1f6e46b87da90a3214c428480b90a6202a3eac8530fa91f3e42987ce9067214c419400d9196003244cc8cb11311f4e46587d29147232c45148fb91fa23ea447c8fd111d21f647e887c903f23f440f48a79226229a457c913115d21ee489887a920f248448f48b9924222e2421c9211085237e49488de8f8b24a43e248b7925222da455c9291155222e494888a908324a44204835925220d247ac8f5120d231e47a88c6909f23d4427483d91ea20f2462c90d1189225e4868896910b2434442484d921a2132412c90d1049225648d88949077246c41d48db9232236a3dcc9190f71226e48c889a8edf24bc3b748e392561dba470c92d0edd237e493876e8b3b237c2ce48dd91ba167246dc8db0b391ffe471859c8ffb23842ce41e58ffa07923fdc7fb03c91fe63ff81e48fef1fe40f247c58fee0792006c7c500191f063e0800c8f7b1ef400647b98f7200321bac3cd06e90db61e6836c86e30f341b84373879a0dca289c5670a2513ae2b484ea89db15a427644ef8ad213ba231c56b08c515ee2b2857a8aef15942bb45798aca15e2a09c21128254fe61ea93f8a60715bc98143f5844a0fd29e0c22f27814f3e11893cea7670f549d953c387f64f0aa1cc35507e14e1e1079386a6971e8c9a553958c5a4e529b5c3f926d54dc63539370a6ab0fe49aa541d8b9a08ea993c05d264d4d261e69348a6b70fe49ad530587b24c1296cc55325b10aee1ec82ba85830f64160447d8ae611f2294c56f0a5111661fc845888a70fe4229445187f2114223bc57308ed11d62b9847488f715cc23d432f87ae0cba199c3d706650cd61eb8334899b0fec266438f87aa0e3a1c4c3d507110e1e1ea838684c308bc130425d845e0972131c22f04c513561fd84d4899f0fec267425b845e096a213c3f7084d13fe2b884fe865b0f5c196433187ae0cc2968c0c925a10e961ea83a485e308cc178429184620a42214c3f7085110961fb842488430fdc210442387ee108a22ac3f908a9115e1fc845689a70fec26943ef87a60fba1f6c3d307d914c62b785308a5b15bc296452b8ade14aa297c56f0a5d4b3e1fc92ce8b1f15b42c7541587ee50729e6c35128294efe1fd93be8b7716ec9e643bf842e0efa98ac3d726290c961178324a86f196c34354358202017c12f42bd84b609842f682bca867468439b919aa86300fc20248b391ae22ca41bc913106d50be02f8202a85b196c340542b850a0e1aa14c21b0201509e35a9425880a21ac48451d1820e4f72895d12b23a1508e10e83f2a8431f9c484541f80be506412f541d80ce17cc214541b84661c9c39082f0a8330334064802aa82f16b400f825ea82b0f5c36e814b0661504e2b287a30af544368a0920103364432964c18d259150461c9940ca81f1c942a9875489a30fec268512b89b6)) (q (ReplayFast.packedGroup 6 0x57b41828f3b2bde2f7c09d8b35072e3cc47ab866d2b9218f2af7c23504dd57b611a8f531e6e1de43c383d31eba1c5c379826f17ed244e0fd81ed02ed08d677185d3046a244caf2cee3007a08e440288ef1eae572432155e18fce5782489c7352bca08d448995e71eb957ae38595e98d361b22af3c5d50e161b2434d84dd1e9157967718235007a08e440487e72bc604b2af0d5e12bc704240838f492bbe3cca489cee3046a00f411c88090fce244c799810709ca5786771803d0259244e77182352bbe244c7a455df87aa0f5cae9c1210d4e0bc211acee31d3208d41828f5d0ba20bfcae98e511eae3b8c7988237100a23bcae483d907a618fc3378f4517de318c13682c701e62ba2ae9ce99046a0bfc050816b1e6209b4ae955d582d63802ae4c6292b923cba11acf311dc63d5c2e68f3b046a011411b880511de0a7c14b80932b92190c31f873d0cde3d347a281c5267108d67988e0103fe07b41e982351ca203e406c95df154108d611a82968c2f127c08042359e763b8c7008033046a201447783d507b20f4c0498f5705221734ae485a90b42577caea86172bc22f7a30bcbf90c7a1b0c3348616abc30f4c1cb873d166a07147a655d59eae3cec3c0877907a657547ae55df86b209b2aeecf3b07ba3cc2aedc3392bad576616e88310fce04b2aebc12d28421ad2aeac7530e722fe2ae9ce5103fe07b41e98e0101f2036455055d18b82573e336863eab9b021c05355cb8b021582ae4c3d507b218843138291013e3d0a9cec62927391f9609687e51195571e01e95c5825a1f9411c53a3885a17749d155c382d609b2ae0c4f1276956fe27895bd8bce109aaddc2390d6a23d440355b98d1e1ad2adbc69b278556d61eb83d92b67016c12d5403893e500aad8c3cd0e3a237aad7c85f0edd13262d58425099156b6118822f0575132626484fe86eb1c7c0bf8374ab571ed4a5155a98f5a184c34046a18d4a1a82ad3ccb7195a123c56055a58b021292ad1c2eb02461a6c185552b80565064a9555a1807a08d2acfc7b3044612842c7559da5f20afc144824f0b79566e36686f4a9e3193c24882c70ced22c605f94f0911f1dcc3c1868088c3083c05e84610afd1d7e05e88b11156223c46684630ebe5622accc21d07d9565e01985d12b2b01cc99e8238ab270644398852ca8831e54a2055918182030c015558f83060604a9cc07d00f200aaa38d47107d50dc60bd871d06e108961129538ab1b1b9419a558b8f4656221ddc3bb07e5543610784892a195626107848f0afd561e36a8145063956162a281a8ab0710bc9065581844255c21abc3570f624d62abfc3b5270955f69c4857aaaf7046c0155579a5ba00ac1718330aaef0b9c1c547f191f61fc2abac20b02fa14e4a33d4670af555ce367831caae30ed41f6556f8bfe30b261ac5ff186955b60ab84fea9971b3437c411b823e046c1014be797ce30cca658b40aad711f4251556998362f8ca658b38aacf0ed41f9556586a61dd49ac54fb877253eaab1c1850756072aab0c3d5030a080aaafc5510b1d55760c2838caab71994068847aaaaf0dccaab83e8aab30dccaabc84310ad5496a928402a8db352c68e84811a69187e108946c8c3b18742cf861eaaab4b8c072482f830a20baaa9c0cd04aa0afa3fdc7fb01c952c610794b101cd54fe332953eaaa30ae4aa7c1f906695536253858eaa6354c40d3554b9b4a55262a28b9a88c31184aa3c88f11a551062bd94410e7d551605e80bb1911550ea0c82beaa830fec1fc852aaa7f034415f54bf830a073a446d4bf111954f60c58202aa7701ac07355398f6e163aa9bc7710eea14bca9ac1f325e954ce49281a8aa631fcc424552f90862072a96c23d123d54ae14392f882830f3442087c506e2050416983308a2705f428954e183e614ba972d4e1089123c615f87d183f20cca2edc7d10fa6236c478864b25ca176c46f5529850a512e068944aaa4f1f5443655258c0a548e3df886485db0bb413655218f021d5aa8fc219298d53be1ea94eeaa3b011402c802aaa3707cc08054638422518aa8cc0c101fd545e0c8838a85db040413b80c30c12098c2de86e105d9545645788d0aa2722e4467551187d206a4a87c7f310b9543605e80e4aa1752cc20254858f525212a84c7a72675541e3a088ab2a0b23342bf55038266072a9c2c7b527094e9e2c08756905f0a149d347c1905e1f02a80c279299305eca6454ff8302060c01554fd847a09d2a64c397299153ee110938a8ff74b843fd54f98ee61dec3ab54f7814e190c3ea88f2a9eb1ea43938756a9e71b7c3c654f18ca61182a77c72b07161a86350878ca9db085ca75c7b507e553a632982aea9cf1814a72c7bf1005538e967847ca9c31f1c3fe54df8c6a0a42a6ec72f0719536e392854f0ead5366142948f03e64e9aa6bc17b072606a2a6ac3990f2e0fa2a69c207299e19461cb8650a9a302ec16180e4a99f15143ca857ca99b0a143b88775071a07cca474143858e050aa65c17b29931c741b954c78f66163aa62c2110f4615fa41fc571107d530e3da868690fb21f446954c1827204cc01554bf915e13baa5ec7b7294519e605c81df0cf152ee0bd94b9835252de3f688cf0af152d611c94b3901621b2a58d2e30afd52be9b287d6a95b020410d949d295707e40bb54a9a5ba0ccaa53c0bf08c552963988530a947) (q (ReplayFast.packedGroup 6 0x35ec79180412c0238e4ada82651fbe08e4379901990061efc9d14d7b9c6a10b480c8d7b2c2637ea6bdc6ab0f161de43c395b504ca1a047768ef70e2e19b43798d7aa087403c8218f1d20fa3f0402095df287a415a821cf3120863bfc7d790130082577c801943d89b608e4404886b2725410e216962b2bbe410c791905d0082136caf25043abbe10b42ee83d507ae0f6480c8f110d1a136c82182630b5216ac1788021022a0a447498ee9007e08ac314943d0809410e21683d507ae0f6402580190036016c1788dfb0b6224a414888631dd208acaf350198082588a807cf3107aa0f5c80790432b9258acb0f801b00b60bc434e90191c7e5804794561fac560f541eb83d904c616ac17881152bbe587c791905d1dae010446584dd2a15587e1ea83d707b2098c2d582f1022a1764aef961f1e223a4c26e803f080a21943df86030cda3bb2b0fc0412c3e232ab15cf311f5e3bcc7e380411196177440187bf0c0619b47bf562985220a5aae4cf31085a10e477f8faf2032404cb0b82fb1fee581c14b504387aa0f5c78e90831f820104aef869d05e20bf482b81051da21374ae2500fab9238d678e9043201e38d2b13c0930521403e798900f085e3c740208239101221ac9b6561d83920a5a821c04120fa1e2c3bc8681047220243e9886b2726100c798900f0856410cb0e858120d2138c0b58ed0ac3b1e2c0ff84a3095a11f406a80f32c0e3a147bb961b810e028ab0cc0f32c07160425655c9ac32586c79883d707b20104ae48e392112404c02d82630b3e16a42d588cb10061efc9d186eb0d925874b0196258e9e0a5ab0ec3d507b20a441e18093053d580e3c087792bbb0f0c3ab55c98082587479896171fee581cae486291ec619b47b5842d2bba08e2ae4d5fd0d1657227fbc0412c3a3cc47fb842d2c0557260208f312b923864b11c42d2c4308e4b0fc80910d6100aae4c0412c3a3cc41eb83d900b6098c2cf823910122014401886b11de1efcb0f866d2b923e1ab0fc6030c0218f421686eb0e6a1b2480c55fd8082587411695fd0ffd587679883d707b217642ee826300b63862b0bc62700823cc411c8809100a21ac47784030c7e10b4b0b561b9e623bfc791842d0bba3bb4336860311d223bcb0d93231e09586eb03931f1dd1586679896131dfe404cb0ac43900823cc411c880910061f343df96152c2f19b47c3561587ae0f6430185d904c6012c0395613806a10cc02796118806583e43687cf00e558362d48262ac1700d4219804f1e8958267a288caac0f0f541ec96058c6e027c14856038472200c7c687bf0cda180ab00c0412bf710e4afd55ff90da57f640588caabf7013caca55f98066232aaf3c5dd0f76236c473862d0c52116c22a902eabbb539430155d58fce04baa73c62d088d4cf616482c718c54c4e5748ab5058a2c427aec5a908a93d4e45984ee9e9b11745834f498b8e539c4654f45a67a01ca3f2c1070fc93d0e22d80d52625228e45188089e630f5c1ec8ee38be6019c1314e99807a1f92728c5cd04724cbc97f46b3803202da11ac6b31e9a3cc474c82351dc613847284ee39dc63cfe02085d31e7752d42034f37901608e2359cf311d323b8c3598f450ba6010411c880910d6100c21b95d49c032004404880510de1f4c47784470146122c31f46b39e623a643598ee30082174c11c880910d63cfc201842f2ba91ace7988e991c023b8c02085d30472201c47a85812b8213c4345869b0a123d74375813b0d663cce39a85609ca33d7418183052bba3cda700ce011ea61e040fa8f33275611947a185311ca13cce7988e991c023d4c2f38f491dc601042e982391002226c3c081f500323cec29895f71e66136c7ae8305052d3cee7288f4308ca114a799c3d507ae119421284210032006c274845308aa142c2d884bf05e2043c7994e519e623a6477185810ab206540e285d300823944797c239011220243e980a69c033cc474c82351dc61e040fa85c71c023d242c08041047220044048803020621ac3df95e709b63d74181830505fa3cdc79d8f33021e1a5416f82dd06ce0ce479793a31e7e57dc298813b0ab157de2328644abcf3cc474c89292ba95796a8582389c033b8c2e38041047220244358e010805578e2ee84109c033cc474c842d08723cfc70095c10b5657daae4c42d08053cc6ae48f3109ca3d727abc51526a93cc6ae48f3109c63d32798d5e31dc600f411a8f311002202408187e7024e3d5caf3830105ee3cec799839307320b7c2ca95e49eaf57242cf85d51ea63d5c26e8f492bf210e4afb8e00abf33cc4404886b1dc600f49c155f7885a3cfcafac4f12be7017421355e79e62200c3df880110de572409283d507b213747a4869b2bbe0c1c3a795e70d923d4c37593a31e7e13c426693af0a161454010801b1e86109c2d482911e5e57c6046862d0891578604480a6ab93578c771803d21e63cc6ad08ee2846b3cc479d8ee3046a3d4c2e395c9007a08e4404886b07a64c347ae830104de2fba798c391053e57847998ee3046a3d4c2e395c9007a08e440288ef07aa0f64af883671e5e024c1488f571e621884ae755f1ab9204941c895e1060e0f541e995ef86b22f7aaf0d5df1e923b8c11a8f530b8e572401e823910121374af055c99d3205b4ae455ed900e23d435955c99dc608d47a985c707aa0f4c11b880511de) (ReplayFast.packedGroup 6 0x1c121406f808208d4aef806f1c263b1472282d11c533b7426d8f3a85a3010417d82391d5e2014412833703f607b476b817701aa03cc75082d11d7d384e0e1806f01aa010437995df0472202440388050fce1f3447a88251fe2384c96a963309ba418c71480f31f2a40e417d8feb20ba0b461ee82d0ac67571cb18c1052c6957fe15182cea5ab577c27292d52c2e38a296ac4e52bbe57fc34586b50dd64b54b0b9056abff13941ea83d72c614b56079878b0ef20204342861c9c27010411c88090fce577cb19406f846a1bcc06a80412bbe4b54b1e806f1c263f3611c88091ed721ac9864e1385ee0104aef963b20c501be02081c3047a3f6c7e98e1309ba57fc026806f1fc210bc2ea8fcd0e16179c7b5563da5aa0104aef81751fa658ee26e8f3aa5ab3aacaef8ec505ee3b7434684db00823b5c11c880711ea4b541798eaeabff08e426f810921e50b4633782d09fe3013403642358de6010411a8f37121508d60b582349c6b070c1ec83d307ba0a8c633434187aa0f64b13423580820be417e95df04723fc4403883d046a4dbc71a84db1fd60d041ee8f949c6b010411c8807107a3fd41a083dd1f4d08d617a95e70d160b4c11a8e350d693fc637582f905ea579c2d1868b0b560bf4aef963b038608f41ea905721063fc413984db0d6e57fc1ca8be4ac77070c11e8f6aabff0f4c5f84f6b84da186a71ac2f52bbe0b4c11a84db1fa51bceaef81c300821bcc17e95e70d160bd44658809100e1f3447a816b1c6a013421c80729c6b38a471f8f6b1beb136c35a46f38082070c2fb95df047a0f541eb8e351d8a391437984db09ae3b74765869d05e2004c00d82f71196200c3df95ff1bea58ec0e185df0c0619a4b0c8ebf0ce23a82affc1fb03da01ac0bb46f380821bcc6fa95ff12511bce02081c30bee08f41ea83d700861bcc76e869d05e2006c17b88cb101221ac202963b886a58fc75f46f3abbe3b1434680411196201c47a86b50de605d47554e358082577c1ea83d71196202440387e710d623d471a84e51252585c7148175025a3f4c08286f305e21a2c35a4e358082232c40487e72bbe38d4b19d6331cf158c6b1e82f09c6b01040e188cb10121f9caef963b2c62418c009801b05ee58f427190512c8238a402684391c69590640187bf0386177cb2086030cd2586481c86711f2959062fb81c3047a10d481c963f81e609bc041563d820a04b2b1dc8090fce58ce08484dd025958be23284a6ac5b08dcb11d32f0c7d584e053853f25fd4bbe2ee8431202719c430150099caa581c7384fe58bba180a7d5d2ef088d38be163863e8e771a6c9d742658d0a185211acfe105fa3eaa0e1c23507ae0f6413288f704d258bc39d962d0386385e02080351bf5070e1eb83d911ee09a479883d303863bfc7768dfb1e5210bc18296131df5070e2e983d707b217a4131804b11ee09a4798823910121f340e18f872c4638220e1c5d30472201c42788090f9a0f5c1ec85e904c60064025800f1e62385cb198e2f00e607140ca81c3085e40247f283dd073e1cf48094e17900a20941eb83d90bd2098c00c800f11ee09a471f85d5060a385c1ee870b0276185433482d101aa02dc14f56398b620a42b1bc70b0c2958d6084963187aa0f5caef82f10d3a418aaf5c307061640662ea874f2bd538beb19806d01aa02da428c10702123bccaef8f108e770f5c1ec85e904c60064025800f11ee09a4798873b0b9e214477f8dfb1d2610bc01a84e51bdf4cdc3e5840490a3173c020823910121f343f3885101aa01b46fa84e5025a041c0848e0d2bbe38a2428c5cf008208e440487cd0fce21446fa84e52c6121460399633085e02dc759819509ca04c239dd62f07ae0f642f482630032012c00788f704d23cc46f7873b09c23c5c717901920111cee2e79631006a58d4202806f10da035440588510e7608e477680d91c951cee05b8195038608e477d8eed1e2e0f7439d839eac6b00d42e7842f1e763bfab18c5cf1bf64dbe0208f3a9c3321ac2034def8d560f5c1ec85e904c60064025800f11ee099c1348f310f0207fc3bc81ed1c3237bc0e280b7020216042b0900387861d4a711c23910121f34036406f806a01ba6f7c5cf1bde3bfc7768dfb1c9600d421780d900df01bc2024def8b9e010411c88090f9a21acb198def272e38e270cc5cf0d56136cb188e19038e4dbc020823910121f348018e231c51400e18495df1cf23e5480180d9085e01c2b19d63300e54dbe7888e23abbe0c2270cc5cf1c323bfc7768dfb1c9610bc06c936e9c33173c020823910121f34435840303fe07b407c878b2c663864714842b1c461604ad285590a2a11f2b19c06d085e3e1c06c8e6aac63136c35581ff03da071405b81010b0215841e183092bbe3c447149019200558be1eb83d911ee099c1348e131dee01047988fcd085e174cb10562d87ae0f6447b826704d2244a132c2650b8a174c78e426584ca08d2b15c04f2c4710bc039561f88724db2b0bc1090259585602095e4ac270f7468755fd80825882af3c3d507ae572608a82f0ab2f05b477b543d85920b1c63353a3860a3ca2821c515099940662179596a01f13948e84ff78082406411c4f6b9c7e1bcc7094e35807a56526bdc69b276909968078f3120861a3c71a82651dfe404cb0a8f312026585cafe8ff70c52581c7b542659c6a)))) (q (q (ReplayFast.packedGroup 6 0xd9c16c939505be166c345827f05060a8c154808b105620b4418883b87aa0f4c09383992bdd20c61ac8bea905b1cd4321482b905a1c3c41586c8905b1684837902f1eae4172415c3370e6a0e740cc8deb1055209e27180410ba608e440288ef101221ac41383410c4216842d888190e1e41bc1a085a10b52174c0208403105a41f41ac861a905b1e2c3bc85f7087210d43408e392c32412240cc6430e6a2062413c4e309ba174c7b98f750d361c3c41386c90e6a3de432186210c4e3d5c7b748278ba601042d085d51eae3ddc7bc8f6f0c4e100cb168439086a19a470396191ee1206638786c88fc70a8c75042358f3a1be41f5819790be245a085c06f1c96042c11a81972b2e3a4a0cbcefb1dee3bcc0f681f5024a041c01f830d032e06540e7835d024e1f8c40c88ef109a1cd479189031dd20d9c1ce48199c323c8c2e5803f020e070c11483670c52209c364859f0b42175478e85df105a1a547888f571e0a02349ca89211032116c006804b00aa109477f482d85be20cc3ff4827807e041c345869b05be3c4441884dd2ba9065e01f8efb1dee209c26e8f110d361c3c0cb8ee906823c8c31085a90b42172c3648735263a0d640ba861b1bf610e478e41979dee0f541b3819706b22cca0cbc3671dee0f541ec8199032e20b41ac8bb8905b3bdc6ed81c307aa0f5c15182a910560d645e5482b83860f2418b81e510ba0d641ea83d317be2fa43ce83ea904f041c77d81c307aa0f644138ee906ce3bb41518c54904f0d0479186210b96209a11ac06f02163bdc779823505fe3a4c01f8f230487090c4369392867b173c01f824310da101a121c107102508d617f830103f73a4c2728f288217392c08581fb046a3c4426e84db27463a4a11ac1fb1de6070c1898337047a0f5c1ec82431d26138c78b95eb052608d2121c337038608f41eb83d905263ba477682a302d609b45db41fb84863bcc0e18313066e0f541eb83d31df60c1c19e8f1107f6045c41581fb1dd120ae0238337038608f41eb83d30462024c0158eed07ba2f3403d826c867b070c1898695021e0b74415883b1dda0f7419e42438dd6090c77981c306260cdc4168f290d5e0c240b583c3038608f41eb826d17b920b679188511e221a5408784d705ba3c5c41681c511de24241828efb16be0d9c70ccee9068232ae2d085b10d912d7e1ea83d707a6328c655839916bd24262e5873512063ba4482c6290c85240e2e583410c42190a428cf230f021de40fa81170d36134c4288f170a5e581c7748903060a1d5a481c3d507ae0c1477d873d06ce32aa428c1c5060a3bec3fdc3d507ae0f4c3efcb63195e0e4c6524243866e3a4c26e84e509c63c447948f1704861d3c18342438d363bcc0e18313066e08f41eb83d90d9257ac2d08341046b3ba4776826f05462eda0fdceed06ce0f74651410b9de6070c189810b0b2a173c794810d046a3a4a086c107007e5762085cef303f63a4c0e183131c96376c12180050012043408588511e161f7c1e483d707b20f4c6208cb3159202ec161820d0ff521460b58dfb086e583c20242439d26070c18988510486070c189868f05ba3864418485182d6385a3efc337038608f41eb80f304da2f4a121cf29046b0f541eb83d31966329c182813b1df60e4c5b241fb9de6392c0fd82351e22041c12187df1e164f7421a842b1e3a3bfc3f0c5e72be91f7e0e183131dda00fc08383d708fe04b43ef87e1101a040c41d82dd067e0cec2cc879d07ba0f7c12294931591090e0928337122507ee092833703f607b412180f302ed0b2e122859905b9090e7768f0b1de6070c189878b0ef20f5c79186850cde333211ac03f020e070c18986952bb101beaef806f046a392c78882431e520bf417b82fb1d263bdc77d963109ba21441658ee8904f00fc1ea83d3080e21b443387e911de04bc3218399104d214601f83d507a60d047918eed0c420f74203886d10ce1fa4477812f0c86209e1cb8ce890271fa4096424380de577c78882351c96136c12195e71d260f541eb82f1020a1bce01f86f30e0e04b2379c8692619090e1218f22859738d477642438b620d0477495df1e22136c34681c30c52090c00588511d260be477d87390d6e240c40a86f30501090e2d883411dd218a4aef8f1109b61a341218e9305f23bec39c86b7120a23bc9bd4243abbe3c4426d868d1ed6242435b81250b620d0477482eb0b6e577c7888233038607ec0f687390e6e3bec78b82f303923bdc77682a30596090c021817685970d047748629010a0a047b588188487070c1a08ee9054600fc26d868d0056012c05b8f6b01aa204c41382432bb60b2a379c2a31dd91ad61518f82873f2034123423580de172c791406f8ba6577c3798235008201bc1cf8e792c7639121cfc39f0d6a577c82b8f3b89ba0424ae346b59e761bac35a95df1f9a58ca35ac04107aa0f5c27282391012201c3f388f50d6a1a2c1788105264238a27e6c4dd0e16418a79dc0412bbe3cec26e84e520c6175434e86c90e6a08e482e880511de190c310862906823dca79dc0411f9a58ca75fc3c1061d38a60098021016d384e20393190c7d0e7e02095df1da23b141cf8eab05ee38a21cfc3371c260c3c0208239100e213c1ea83d70d3a0bc400980210e163abc75083dd0baa02dc0ca839f0e6a1b22709d5df05f63b140208e2885a3) (q (ReplayFast.packedGroup 6 0x216a752c2a3048d398e2b8856f020a04240838e7d1cc61a9c26a4e9f8ae215bc73f4e898d364efa73fc117099d39e61fd93709ce3071c2ad4e6b9cde50547294e6780ba108a732c73103220e3272ac6271c27172c7094e45843a0d849ac4e3f845e09ba71cc067290138d61d693b29c331e9c99a4e01869e0cca6fdd5230c05376e08d93ae9bab01541234cd99e6e2292653c0890c4e38025afc4af0a662d7a62ac7250a512d7e294850d1b15248631b845692130f1c14f490381b603f457b48878cd221462c084a2909b189c3f188311e8618fa41dc299053e0ea414848318112028a389c7130f1920b60b98163040520ae2ab81870ac1209e2ab85611033061c298480f8e6e15223ffc1952bc11f8e04492ec8f7b0c8413046938e4e1d4a302c5dd08661812225c249110e1ef2223c227114a202c48643c98ef61dcc19fc6c70ea50b6e373956c85a316842cf8465084a0b2e00c84548553022431392e9088d0a0e145818d070d09ee13d8e5e84ff510c203427b84f60c14733427b860601042e9823910022054081827b201221bc40681c31cca0c4c13f82dd0b321a2c34a82491cf20154ae08e6a84ff070c0058009021e092473c85970d364f0c285844884f7070c1b3827b06260c0c732427d8a2a4f0a13dc2db05b2166c0058282848b0f9c0cb86f881171744347823905ba040c400405180a2200411c85950b220b74407824480a3203408182ca801b022c085806f038601042e9827d1cbe3914083800d1caa0144732831304722004406810305ba16643458695049239e402580551cd60f541ec84f1084e4ebc2d480210521014679f84e506023a3a006c1071baa174c020827f001a3994180833f1d1d00360e1822907aa0f241eb83d907a60c4c6538c41196608e41b482a3055209ec1e083c3101200345b28cd900a20824a6a87c510a909fe08385d30082137427184e51cf239fc747869b04fe0c04732427f83860c4c11c8801101a040c43782dd05b2166c2cc8245049209ec02580551cd613c421184cd08b6142c28a844b1ce109f60e1823d0f161de41ec82931e7e09f47528f6509ba138c2728fb91f7a3f2418095eb1f8e3dfc7e08681103109f679f85d300821a4c13e827f09c6138426b8ed11dba3b142ea869b0e161b2439a8ed70c5251f411c427f9e7e1a4c13e827f09ba1394168907720d241442ea869b0e161ad61e186c885a3139426e81070d26174c02081c304521e2c0ff81c90472200408182d120c60c2c0ba8e3f009a1ee404690350a2a3d5c9b585590b62160426684f108f50b4626e81c3047a0f5c1ec874f06020b4415186b51fb609bc1898bb68d6b139426e810703861754af58fcd1fa61b24189868b05b90b467cf95eb1f2909fe765827f1dba136c76285d30082070c11c87e31002165c2ec85e110de3acc2788421084e116c00d84cf0a16145475c808d089509fe2e9804103860c0411c8eab1dae3a8440083130c520a8c40a880d05a20a0213ec1c30bbe09f435a8ecb039209fc75587e306023b723f1c5d30082070c114868f09b608e4762880111b618843168f571d7109fe0e185df0ba60104189823910022034081824900120b74347827e8d6b070c2ef85d30082138476e83011d560c4c11c8801101a1f8c122427d8ba6010408384e309ca08e4400880d04fe072483b83010386177c7eb831304fa091213fc5d3008208e44008103101a2054405827e85af0824a88427f8386177c2fb839104521e2c3bc86810d6a209c18090891f4e18a415187ff04fe0b5c12248278f161de42fb8681038608f41ec8fdf1f02206613782a30cda2f1a35ac1c3047a0f5c1e98337062609bc16c8245179a2cc45ec8369054608243d095108d270a4c0e1823d0f161de41eb8e9f09ba138c2728f731eea3df418095eb1ece3ddc7bc8f630d0209bc189866d17b10e761ac830a868305d4185433f8082070c114890d020e43ca11fc10f047d0aae2e9823684fb0a8c7cd423f8d2a1302045c10b00de022c7d68eaf1cce01042e98107047220243f3812d1fe601042e98eaf0472201447784dd09ca3fac7fa869b047e3da41a086210b422064183423f9d5e13947fa84dd1fd61a6c7f980410ba608e440288ef100220540e182290c52190c39a83070e1e1b242d0823f1fd21ad4414423f89ba138c7f58f571fd9022e085806f03da07d413e8e5f1c8a072c02085d3047220044048807100a202c3f3886b11de0c1c18682ab1d12040c08382df0d16166c16c88151baa070c11483d507b2022c72a900925fe100c31f87350e1e1b242d085d505223a1404285ff0f7208fc62e42ab820e0f5c1ec83d306ce3954804833f1d124bfc1ca8b4b05562d8219fc36720120e5c97f8e8885570b5c0e1822907aa0f64120823f0ffe1ee43108085052109f6085806f04f90666189833e8117213c08383671076041c0e183c906ce18a413f828305be0e6c1ce82d90c7a0aac154808b0d221a4c3d08199062e507a13ec307061a09f4752882704f20a5a413c0410ba608e4404886b104e101a13ec0410ba608e440288ef1002040c40a8f3f105609f474f83411dae18842d085b11d42190cae787351da21c34364427d86ce20b413f827d0b36002c16f482d8fc6070a415c0410ba608e440288ef100e213c40487e71002040c40a81c307aa041c26e84e3104e) (ReplayFast.packedGroup 6 0x24c99c46ed89ba101a2fdc5710ae61c1a2eec7f709dd10ee2ee85df1dfe10ec27284dd0a223a24738443b9dfe17742ef843b0b2215c42b985fb0a221bb479c941523a20bdc79a4f399dfe164421d85dd0bbe17ec28886ed23a20bdc7d946ed8bba177c21d843902ea38122fdceff007e1bb42c885fa9dff10ec2fb8eb382da103a2fdd5e50b2216642fd95ba9d533f9ca0a8f3c8eff07142ac47079f66505479a443b8e0e1dfc21d4e718ae215cc7a59415200d10ee738843b0bee0bf42074e718bee39c425a840e9ce31c1c3bfc12527911c1e21d8f290bba3df4803816b0efe137475481090b2204b4383880704721bb221dc43b0efe39c4754c03d0dd939c621d877f0f0a17743bb85f727923df47d986ed0fca4fdc38b8e8909ba401a21dc1fd0f0a0cc42ef85dd0b2217642fb86ed02d63814019823910121f347548f411d6610ec7384eb380e6012c13b82609d5315c42b984209c0b15c42b98e1d282a3812738ced51ffd39ae2b885731f9e505479c4de58ae215cc73546ed8ae215cc3764dd785fa3bd25d4c04d2b292e862e3901291db0104201440f8252103c4764a378ade15cc04a845891db3a5c09485c72bf91ffe7648e791d511ff60e28f668feb08040f781008bf31fd43b7440f8bf210b475b405380a63dbca224053825215b42b78053081e1ff401c8fc510121f4c47690330ffe1562476c1290b8e00e47e288ed0c4e022451b47fd80761ff25afc45d1dfd28f667882c7189d1ff6793840f00a628f40508f2d0ffa0a7a51ec053081e3c2409485c10ada15bc3138a3d0faa23cc321937b2b9e1cd47388f84947b02242b6856f014e06542ac41c7838e156251bc56d0ade202440287d311de029c3218a31832a3d92476c12911da23d60b58e2091db202443585c12c3d1ee62e287b88ffb071c2b6856f1ed51f1e36788de8f73100c378c439085a10d47ff8f7d1c4d1bb62ef85dd0c573b9ca0a8f02897708443d1943f07d5103e75e840f1daa04a4761845d086215cc6aa440f9d7a014c0948eb7081e3b6c2b98571282a3a747be8df9009a00bc7598ec9045202243bf85c10c4e12ec40082391d2d12ee3dc84bb11b517e62b885730872108c02e8df8881f3adc0f781f701423d9c0e585730ae2505474e8229011204a43bf856d0ade3acc76485570e9e3b6c77085c10c4e1a3497240538252103c2fc8ebd1dc23b3c05081ef03ee07340298ee11d9e13847bb40538efe13842e1803b080e21a447a88630f76375c2b885630ade14342878ec907f64dc4754822d0d1e56e437686f111b618ac22088e111661f1c27584ed085a014c20a47c78ada15c42b98db50a722e823bfc5710ae6177c2ee8e9d282a3ada2fcc40f0969176e24480bd296114462b885731ec2505480e44b99d3e415225ac7770f0a3eb2207c12917523f343bf803b025217147449055011215c42b78573096a36246c58d7d1462101c25b84b90882218c3dc88db0096103c7dc44b5807604a42e28e8920aa02243c487770ada15c483985f90a2212c425a8d97146e176c3408d988bb7189c6f2856d0ac615cc334866b0f3e19b482085770952233446980d511f6176c41845f98c4e17142b8856f147a365422484b310de1f1c43188ed0ffa100c2fc863e8eff3f343bf85c516be3f7c7bc4fc78ada15bc29e8fc69fbf3a2401d85c5011215b42b7816b1c5a10e4201886d0faa3f7c7e380a69ef33a247bc906096bf135c5af4fdf81123a24286853d0b8a00ec05387d510da100c21c8fd382d638b27e6ce89204640a426b877f0eee15b42b78d8b1b1a14dc29c8d931de62e425d4ce89014207bc0fb856f1d9e3af40e68ec90a1a3f3426b8ba89f9b3af47678e891d9214343bf8b5f0ada15bc7e3c5431b3d3f162e3823a847f143411f4f798076101c431886d10ce21bc3ea88ef1ef13ee62ec937520193de6044862708920224b094f698ade15cc9b54eff80aa178420a46b78d1a1adc9854ef781e6129276ac7890eee15b42b9868109453ace2b8856f099e4efc00d85ab26e93a1e9f386fc8fef22bc3fb424391024e4a094c24320b604a47bc4243825241b484085710ade0fec9b88fc51d3e3b5401f84e3048504a68408eb30efe1ddc2b6856f0aae15640ca8ef71d0e07140e48ed50ea600fc77f8e892726362c82d886d09721fa40944ef78ade15b42ac85572102172c77b902d0c4e022401d8f689f5b05b438b93f69efb15c42b98e668f871f0c4344f79a0da3bdc816850d09ae3dde2b78d8a9def3bdc82d8f738ae215bc2b9845308a20084790c5b109a9204e409886c9def15bc2b98ef726d63a1a77bcf6f01423c8477b829c9ed31cd4840819529ed3bde77b8ed502763da27b8c7d3101208e27b7c56f0ae6027c31b84589ed342042b6856f1ed2135c26d8f6f20d93da601c85cd296a4e5a77bd0811ed200dc08484dd1dee4e5a7b7d0871ed71d3c2ae4f69833a41b40ca8f678ada15bc2ac4f658e6a15727a1c3c50ea53cde48886fc9e5315c42b78e788d6f508435b4f118eae0c043a84f0b86620ccc17282530b793bee05f94e89def205c0944eb39d661e243bb86809d6715b42b88d971df615c42b98eb30ada15cc77b4eff89ca13748438e8920b53bee2b88d989def128c8234ef3878e1d5a774ceab07d53b16a2886769d67121c2468d669d5f1e841f24eaba8ba))) (q (ReplayFast.packedGroup 6 0x1df43ba833ea6f71514414936103594dd62728f3ea6e3109406682b89b874c7403386651df9335e6e18d3f0672335a9b7c37706154ce641a9586a66f018c13051a984364ba2854d0a9087246a299ad2670872434a990c191071d4c76033825e8f971f2c03b50f3819243ca8d7d1af21594c2eaa3857ea1fb43a421690fca5ff019427c8426863b127418e52ed9c8a460a974c4a302014b9617d85d6864b0c9410152d98a0e128a86fd0df21514b564488914a56b549c9cb52818a0610828d7c42f235d437e21791a490fb21f42bf431d844616842cf937321bd075e4878917106a217c18e81d707cd3cde1f38f3710b147461088e86a1e7024c15c50ed881613ba840c211210102a605490e583f203e286fc101018e199a843d413269e2182840c7a328ea218283ec22126b141ce0b5830e9d0f3a1c2bf506d84963802834c7d3106102a62d0859f0f1640bc07c8e11018a199a052c6cf0df9000e05480030149418e02e93aaa0bb1994428505ba7ce15fa82bc1850715412648888f8a08f031415c50398e2a1872817c1e703e603e2816c215039540a6233935aa04701742124dfb9bf6100a7f9c6271fe5404e2c0855aa013085407c47bd8b46167c19087bd00360bc23adc22f0eb525761c8895c9c4700cc7114fff8b9a58b26edce891bb53fdead6952a9feb4e7cace4ff38b964c7213dc06f04f51f9629a87e48ddb00fc376475f890a1d7a230c48908c13fc610595849fd70834a494def841e37ba25bc5c5096d38661ea8e189fd300ec2034fe78b964bfa7efc20d29a13f4e24194589f9b14f4a2948ed8ba623b27bcc2691ef139c60a98e709c03052c7004371872e0dc2417c3b1105d284610c955e921b0824a6a48298416533a115c22b1051089e113890c90c31e8c43049f5818e500a4f0c7ab287125ce2b792d892bb4e14059895c92bf079c0f980fe92bb257c4ae89f5072625ca4aec395073225724afc9e114220e5c4af4fb9802a005c9f84fad8b8a587a7ccc5d309c64dba288c4df0a213e3e606848918293e2e043862905013e1628a84569ef3175438593f49eef178c2f2878c8777085c1dd4f6d8aa2547a7b5c093011e4be27b3c57d2a8e118a7b2c021002603d40df80b69ea3061c2964f4b8b5a169430a4f4180ca108a79cc1f103d20732264c01b02a2132277ec5eb08493b5603082029d533aa458784851b013aa62478481160d3a6674c848f091a2c4274ccb0f0922368a738c2510665391627084e522fd38f671e84371c8939ae735842d08564a9a735d295086a4a12123c5df048d391621c842f250138f671e90ed085a437a71ec43508564392708c573018e080a702c65d0b7937ce2c781e703d614bc3be92f49bdf0b1c05d84932aaa4e1a6f2c7a32569375e34e86c89843027428e8456925b086c4969539146f15bca9e48f58f6239123fbc223094203fa3f2c92b2a2615e23e7c20b034d1ade10581a88c570824a6b45fb8f36532a288c03d0d6d135634782dc896f10b4a1844178ada15cc77b40378bf6135420b84b50b8a17dc25b80530c56393cb008036896f12d421685c5096e00fc084840510da1fa440582390a2118ae2fb87f68bf7105c2fb85fb006e1fdc26a8417096a10b42e284b7007e0424202886d0fd2202c11c862a8bf712d42e285f7006a17ec02995fb1c9d17ee01a84b5085a171425b8dee806f12d421685c50bee37cc6ff8053006e17ea315c12f0ada15bc0ca8f6b1c9e067478d45119c9e144477e45fb896e5792288c19b025d135620b84b5085a171474485f71cfa014c01b84b7080a21b44058fc51e29105e25a8e89082e135425b803f1f3210b42e2840510ca1efc21d856d0ae6180c9778669094640f226ac5c50bee103c74f8f15008208e4b058fd2882f105c25a842d0b8a135421685c50bee103c7938041047220243e6816b266e38f226ac4b7007e1014436880b04723c9a259c79b2ae9105e25a842d0b8a10ec2fb84170966103c01f840510da219440587bf0c0619b411c8ef0896710b42e2961509aa00d425944d5885a1714202886d0f9e05ac99b8dfe882f12d42fb84b7081e105c01a8041096705ac6ff441789ae171421d84d50a221eec20b88db044e08b46eb4417885a10ec2598695082e013c17e816b1c2114462b6856f100208e43bf8f1a89ab17143108627146e3c2411c960b11e912de25b85c7096a15b42b884d51fed12de25b84e51e5912de26e8e891e2912d625a84b689ab1bac28444b78ae215cc31544b5896e14442fd8e711daa381401985c70bee12d420784d509be571225bc5fb1ce23b542e3843b0bee1f94029840f1e7237947028033044e1ddc2b881ef0ade15cc0b68e6b26b209dc5f88c21183a307c11c8305096e200475488db07ba18842208a371f1d1f962fd8e7109ba135474c45fb8bf63a2428845fb8ae215bc1fd93710bf63d042728ed51c0a00cc3f24f418bee3a7c2074f398bee014c6f2840f0ada15c42b785731d3e39c479c941509ae1dfc8064f398bee103c74f8e7100a637942b6856f09ae1dfc7a844d58212041c26a8e710d4e17ea754c5710ae63aa276acf7d1e723ffc2fb8ed49e7b586c7b64f399efa3c0c7be8f8b0ce211fc21d85c7046e200c3df86f10c053cd611c88090fce049a26ac5710ade041408484d51ce13bfe01e82388fef05ac20747078086) (q (ReplayFast.packedGroup 6 0x325a64ec2c515652cae59592b71a9e0b0c64e52b7a56e4eda595d6af16555ade1638c6aad6b0844adc56b38dfa02943668acaad632ae41628af0ad5f4adc57956ad85920b1c63056ab812602da68dc6291ffd1ace00786b298eb31d41618d1aad532c9c59785451531540e1e09502ac832914b208a2eab3b1df43c1959cad4f02fc1594fe5885a3f92b52c60f0d05545e1d49516ad470f0c14f56a182420b6a141c3a905c20a0a172c6bf05ca0c22b4fc78b0f120464a284ef38efa1dd4779569d87820a7ab4dc223018e127407f56998f420f9ab4bc09b2a0921f643e843c8153020405445b58b5e16d433356958f3a0f9a6a1c3f71a855a4e5bf8cef072e3532b47d68f173a5a461ca8b6cad1f53541c98d0296d70e545b5431d863a343ab46c5eb0851350e1fc8d432d17031c23b4f378f3a3cdab44c0c300d15a1e0bd8ff0ad0b1df4149838b2a0959e6031966caaef1df414b95772a0959de7389578aa0b18c414842ed8efa1dd41e182ed052e0cfc3a982312a0a1afcb22801f1c0959be2ea9504ac93085405980f8aaf717ac21050e583d243929ffc0c302a601a2176c3c305da4dee31882969b9f0f0c35f93d699bf07a4b244bb584620a62176c6672a920bb2264d6791ae90c766af82c518e10bb62f6827081530bb405480ad016202cc050821b0eea528c3c5877d0f121e0caec85f72a0a3d2caa485a10b46169c2ea831d25b6031c708966f0a1250a4abd817909fe11fc133811b02ee527c269812504a2064428c82910ea20a5c1c88cdf09922ed410481a30fda233c6e782c5296232626e7cdcf26f6374a66fd3ff19be0b145a7879d0412068c3f787ed1222233ca6894b1188d337e5cc879d0412068c3f787ed1222233ca68857f19bd4ffe6948b7527fe348a5dacb5b058a2ed2aa4c78b0efa1e243ba8f772a0a168433344c99a9e354c6a58b830f3e552498442ed81520d6405686592d06195432b80b10166086c3be878304ee09b433d860f045e040417681f303f259c41fd92cd099205dc29894990a120bf4acf82f927ae157a69ccd131a7232cc4468d30ac83120450b557b8f161e243c1806909fe0fecabd4c698292058c63440a984365274061967701525414b224d438b5a590265dcd1d1a8634d44468cbaac8b1e2c3be87890eea5912b36c78b0efa1e243ba966cad0718bc22a5681a56259fe2169290acfb10bc947567b818e128ab3cc2c518e5591613b8271069e59b2634cc692c8959de07e867b2bb113263c184c8aceb1e2c3c496738122023c1014f8f9f1e2a92b38c061084951f6366840b28fa13bab37c0c708d650a2b36d3bd04c559ae2a19086acab4b6cb2a802aa35303148d44c698bc617b413a4c6598ca578463456698d9a58d2b33c4c509fd5996109813b06b24f1c0e7807f00f606040c1802b04660c1aa8dc1e72a35598e1708e352c3f07c419844c989fe0fec32c878b0f121e0c9f892df0992587ab23c1f3071d54be0f49646a6c308f416982b32a5e0db27f8c54526c23fc26a3c71d0e3633bca8b8d46acc30eac82bc2e920ad597e19b826caaa308c411782332aa1055e3c18e71262a055c77e95fb09fd59762f18618acb700742125659817e12044464f538d9e3d4ca68565786aa0fd2b2ac13502ed594e117826caca30d1caf3564f841e12242bf564d84120e6448c81972c25592e1db9390aa2f0ba4a8b564983f20402b23c1f901fd24962a38924ac8b098c13a5643829a1422b20c5b30ccd58fe1ca9080ac7b0b841c5563b845e08cc1974f438efa1dd47a15635ab621c741cb9633923a1cfab18c5691f9a1c6cb16c8b911c5587eac88202ac37151c1b8839702f654c2a82c5e30c2938163308e048ebb02f4205875f08c613bc445875d2a095856174838aac271e4435786f8ac1f12144464ef38aaa3bcab05c14521d9581e0c28e34ac0317fca685339a672243aafdc23307f61a9c2de43f186a60fc2af7c2e5066157ae1a39498abcf0b94a4c51b3885e46caaf0c485017a223237fc231045e411a37dc6ff0eba1beaacad59518dd576e0c381ccabb30d6413b55d5872a1c74ae7c6af0e7d5716aaa8682ab77034c10155b984162a2a7a9c915081605147a947cf8902082c2a187ceab3b14c40f884feab2f02fc446c1451119249639f8925034d565663686af18cd561638e836e911b102c36a888caadb496c216924ca86b5224a1a555f8aa6520aaaac659094954f663f848918f554ae3cd857eaa47008400d80d2aa270b8498a54b782ae0cd23e7d4b70f9d53b61db94ec9f1f15d47c7542b86aa50aaa88c14509d953de125826ea6c34d842bd54e985e20c2aa6bc7950a8215ea446c88d08c553562a28399210d534619c80a4a99f092c1a2826ea96b14bc294818b275d51863d1946110c152c63cf857ea9271e7c2bb54818a9e14baa3ec1e308c551762518e3ca8b3120484052838082101a877d28321dd514e1bf8202a8a30474101473d8e7a1ce4932543f8bc21062a1cc1910312134aa18c8e5101a3752a10c15706650e7e1cf8800a8071abc37f5293891e1e6c9f350fba1f610bc9495283885e4a0a9f3c20f0afe4b8e97180e09bab17846ea53c98baa0c3a8ecd0cb085e4932858d1d9085e42c29d1c20907322462988c11b09a53dc601c8f712c35000e01c8f71000506b69888448835706ac0ea81ac867f) (ReplayFast.packedGroup 6 0x48426949558a9e1d4249dc42f21a924de942842f21e11d76b078cb88af759c427f44b39d522bda102c77529460812230c13b277108161ac80a90f060814307865508c2579cb1d961f1f724fc4b138025052e0f0405b4461840a183c054877d096611846e783c31de63ee4b55829688c3191c10284b30a0619642bd87750cf6087c625860f0b1e14cc230865506b2178c2fb80a90efa2a1c3ae8b7313f632b44fc8d1f1a22344c68a83cf0d9e4fc43c8856b0d5e58c4b1a89ac8ebb24dc49d8c650eba2dea49dc791187232c46598cb5017624ea3aec75d090a34823aecc6501761b3c10381950f22028469c86af0dea24543ed875d01c124de65e8c6f1a6e323c6a244b388c215ec102860f0bee1df43ba84b31b9e0f0c9eb8757052e1aac299823127e2274c5038a0f0d9e4fca259c0a90bc60d64102860f0af6118425986590efa191c4aa8791126e27ec68c8cad13f234442b2964f079e1b3c9f888cd11be56c438d89ad99c6545c68b49378152178c1ac82050c1e15ec23084b312aa19542fb877d126e26bc4d686cf13a64adc5b049af96fe281c64e49ad935a02ec3c880a1091e56249f388d100d6244413686f5259a1abc95b8b78935b26c495b8b4a926f02a42f18359040a183c2bd8461096625543c886590142191c1038937196e569c61c8cb10a8a02ec7b3842f27cd24de05485e306b20814307857b08c212cc4aa87910cb217dc3be8647079e1b3c4d680bb126e28146998a071a7a4fc42b586af0a8e58d437a8cef121e0ea46a388de926f06543c880a1091e24da4d6cc6b18ce56549f649558cb202845098d4d1a3e31bc69b92b70f36120405d8937a7ce1d76035826d0d66098a259c6590142191caa28d4b1a3a34d46a9946d041e1e54ac488cd11a6222c9708463085e0382230c57b040a196430785e30bee1df432382c3126e11846e783c3052e08c49f889fb135e26e43ae80bd090a140c44689bc88c3178c102860f0af624dc3ce820d0586196432a83590bee1df432384610a0612cc4aa86cf29a25ac448a8391073222cc14b9627138e26b45a649c7ad66598436449ad96a2582c5aa4955987630fc6218c41017a24ee24286cd08161abc23192d50de912ce6268c8b18f2578464844618bc60814307857b126e0b0c2fb80a112aa1d7495b846109651d7616189fb135e24ec4df44b3968e2d5c49d8b4c88c31e7410686590efa191c1cc96b1188e26b461f8ff1096611840ee8179188a10fc29889af27e230ec240875d098a310a4aacc4d193631e449dc6cf06723a1a49bc2c30cb202843be8647138e272495b93f116b6373c65089370a06312a49bc3990f2e0b0c63b8c89090a551410686470f0632646258545276e55d40a684092cce32522bdc2050cb2183c2f185f701521df449b8af315ce2b0449d893d15d61b3c95b93f11516373c57a87910af6140c577960b11562bb448786af2b3515ee3c88af1041615142bd88d112222bb435786f4926f081432c860f0bc617dc054877d0eea25543ce89371b9e0f0c9eb8757052e1aac299823127e2251c49c893f0d9e1bd448a88d51166504cb05934d0a06252a49bc6590caa19ec30783590bc617dc054877d0eea2a54281821f0b1e14cc54b8937141a2a1e64e96b30b6e1b22506c79d151a2a445438f53152524de3ce83cb0cb21df432382090732283419c893712722b1c5658ac927e215ac36686af2c6258d45664a978f3a2c1456a8b191ea62c8254ac6590caa178c2fb80a10efa2aec5618a95193a24e4b208a97129d2a565468a9515222ad45434ac38cb21df4104839919760ce449b8939158e2b0c56793f10902151425994bb159b2b34a8b8abe95772c145948ad516322ad62408a978d9e0ce48e849558796196405080a90efa2c0c4ab8abb162e255456992b70ad602fc9f88a991b9e08245918b2f0f2e0e6454b8503163e177636a840b028a177254bcff1164d08161ac85e3014202a43c18b2b2a9259bc30a865d2d5e5accb5c8e0102965264b0f82692c4e0a5c1c882f902ee081410f8b250f362a5c63a848f2d0e0b241618c9f16b25ab462d4a97964a325c74c8ae9165a2ad454b96ad15c12ad61628ab4ad730d64b3785e30c2a552405496b30b461e2c3c486b31c52098c1368043016e032c0498091052e4c3cb5bc3a929d15ace1e0813b061d2e065c082c71695587e3be878307520b84b0f838a9aa335441638c6ea56f1df495b56b18d9e0ce479b4b2382fa05ec59156af87860cfab43d6871aa233c45c096ad8a8a52eab43c2c716ea31bcb438c4ea87f124c695537b80aa50fa95bc3c126f63272568cac1256e2b42b07c2c718714ede3ca8f669d0f083c74351d18f3a47425bdcb77191e2dea743c79b091e3a1a65dc20929aa3cdc3678ace941f283c16189c8991f02fcb074c4baa8a312c1618cbb1a6a121468e4c4baa8a312c63b8c892c1e323a506c79d2d2a065cb5949c7941a0b0c4e3534d929a253c9f849fb93660b0c4fd52fb8f161df43c487750f060f0c14b875304621afc702863125f531261618c48a56f0b145575057883a01a26a7c77d0eea4d3264ec3c1193a0a5a6a4cc81058634aa596cabd058a2cb264ec2312c4e415c2de4b2395c6545c5914c75ad5a31d264bcae7193a2c02592cb25192e0b24b5b4b25ad622c9264ccc990586352a64bcd490586))))) (q (q (q (ReplayFast.packedGroup 6 0x496a5a8cb5121ba10d486c4b51887210dc93747cba6da00d43e54a9384662a4a4d6c03f09ca5002353c6a713592716183874f06150bb6176865b0caa1dd43be83c32d4602b414b875304620a444d789c5259a0204056865b04da09c417b867b2a365a12594c42f240d0bb63be877516520bb2597d1ed085e42d2591d20f085e430a176c08116460bb433280c510a250a2176c08105d92cb63358d5e964f1b1c2eb4b238efa1dd43a88b23164d2cae595843508564832595d207085a4872594c6c320052c9eb37827696471df43ba8f109643082ca5d4b1f8f423aaca3c4b1b8a72362a16bc17b05ad2c6610496b0962f1e2c41f8b058a32567257ad64302ed2bce21a956c95e31e2c3c48aeb8236133a572d4b10bfe3b12571c5ff0ced2b7e3c5878926212b7626d917a95ab102c8f64ad38f420faa568c5d32bf92b3e2438d5495971b0c1874ac989b644fa563d47526952b0e2179116957f084455dc7a328ed2ac63ba878315371b0c38b4901920251ca54cc3452c763c2a54ac6cd09d52a2e545839507322dc2545cd0d07262eca544c285030a0ebc1c64a87850a0ec414b4a3d85e20c32509c28507520a5a507c3c30efa1dd43ab89d307f6284a4e9c3c313871df43ba87532d5e1afc9cf49c190524e24a6449b1aa964f4c6e2486183164d42423d6b7061d207e03f82768ddf0f1c9ab46b788de034a1b6c62f08ce1142159c78b0f1218c41489697012e080a0abcabb05923542054c1570f161e241ac829f05320ea431882912d2e025c054821f0406052cb3c816104d902a60ab82990c620a7c1d48291012e0094b4b960504f20e44b5183592d3a2ed43ba94a30152191c3c1836d13621bbc35b86690cb2270c3c88861079a1c744e08b7f15d631ac69994c90ad6211c421881f11c60acc367823d1c022b4a4e0c7910cb21dd4a51877d0aca270446689d30a66151429b852f16f9274e1078a870af9270638e87910c8e1e0c42095b129920dbc36782d329322d82430c7910cb2195c3ba94a30c8e1e0c6738b6919de313c2b580bd0912081c2a283d10afa3d9c466840926ca0acc11e8e0104de328c30786cf158616f4563814d2ccd1ade5928b810a8a28f4a64817b109223543f9882901ba1ada377c775294602a43be864707960b0c10682c90f2e270432c89c310c22d5c62c8c8729921c742b588411086215448e88e32d2a1bbc39f85330a7e2b2a430c659004a191c430820d2a7a274c2a28b4e93a71c742b287971511218632c8797041a0d643c587890f062d246298545091215f446c885f10c20ce461b814b2bce080c9f8860f02e257624e1cacf1386274a4e0c2c905862c944e08b5918b61944a64817b0a8a20a442480dd0fe61ada4d8c77529461f1669782c319090db60ab829904f20a7c1d483912d460d64b4e8775294602a4507865906da1f145458af115ae082c9d094c88f8b055cb4e83592d460a7c1c883a9053209e4507865906da1dd4a5180a90f8a19643ba94a30c8e12cc4d88a95161e15145474a95961e1c743cb85652d6a2a262be88cd119e2364ad8890710be1cfc37788609363191c3c18a8915be2b745588829017e233446c936510be0acc430823d0672380455f47c58f2e2b3c54c96a915c65ad4abe94c886db1dd4a5180a90c8e1e0c54d89b116522bd455e8b1915ca082c0bd8565079602fc1b6885510c20ce456a8e0126c252621b6c6470f064d9442087c505660db411e83171c022b52507c0a90eea528c9894a0d8d5e1504a2049b193622cba505c055049127161a2961e9387270c50688289387270c16189c50ca231724e1ca0b0ca233ca3aec791275108163ae8ad082af02a43c487831386195432c8157015e084c102834f029639c40698ac92ac206d449ed627052d08160ab89c3040a02a449e8a0f152924f64e1820502ae02bc054893c95872bcc675493d84262a5414b893d030a5412507c213015e06d449e415781520814561821f1386055c3ba94a3140e283a561c20501522b0a579cc4f0176338c4468ce695df1544a414aed90aa5a52503c94f137e0b0c5034aeb817a02ec6434ad3996e0b0c6234acf99322c9a566c043016d2b2e2978c9295931e2c3c496752b752b0e5619675029605846344ac38d662b0c05b4197832e532a561c07f2c892adea1e8ab71a7d2aee6a882c3193d2ade1618c8c92af2bb458d82c5156d055e3ba94a3040a270c32c8157150e0d6410789570f3615d405080a90afe234c9708ac315760382563c8df2b621c6c6764ac38cb202f405d89b9141d2b06107952a957701ac13b4a87891231ec1618d20927b0d3c32c86570f161e24543827100f6057cadd4157938619642ba80a909660d644e18957040a02a43cd8575141e055c49e8ab5842215fa0abc8cd1116234445786590cae19543238a0f152a16944a3893f02ae51f44a549c3815208141ac8e3f0eea528c4e187832bb22a54021814b2cee05c4b3a4a97965a2bd254ac27704de016cb36475d8eba0b246244a93ad3e00aa548c27704de01ec1314957815208142ba877529462cac4ab8a0f8f060d64aec826f1c7e01ecb3695e71521255e5078956952319649f884a52d492a1e3c587892cf250bc1314a138a621562506c4891b0927ee1618c8293a72e0c1618b5a938f4b8c2be49b199420b0c6a949af8efa373cb5793f0935b) (ReplayFast.packedGroup 6 0x4e9e36e906c95a70b2456953a1893619649c4c7b30d0d2aae3cf8aaaa6d3184c13b5361889e11f25e3c6f5156f1da433b4aab841e124c2bf44fd839a132e050800c80ef13f4032842680eb132c298400180ee000403a4a9d953a2f1c55582c317e9255e55b8956a6af0fdc02e807f26d14d46210957b269b17bc3c652579eee18525ddd1530c3924ee49d9256953b2eec16482c515392eee5dd82c715414d0e71c82bf0cca55ea956c4d709c24ab298ec13902660f64a0c820303065302988d5ad0056506402d82bea5f708bc16052e3841a0fa296ac3c102760742960d3652a5941262ff864f2092566a40dc64f0562206c571c79915c54ade29d84b12555498632687990bfe19dc47c88ff115e4982072d47101c94a560a581769e6b00f479a526fa2d6138c94351c38b6e470a930c89128f9470e2dc95a30055470634d84cca2f7486c271913ca2a709b42f48614a24716ac30a51178bfe1bf287ac5af2cb543c62d5967099cf339c91784e522814356041805700ba11ea824d0490ced42de213806125e9428602e8082a12f10e485f5095a44a13748a1502da44613748a0413f83d607cc059902d2a0604fcac850938c66114282ec77d0ee21a02572c799091a2b92814c6c307861d6279dc79d10870844563481d8efa1dc434241df8c1a181c9af41d58f42193c0ea82af03b2077caab41d5903a4d94421885506e60754a394d798c12183c9af4037806e04a26a8c6130f5a1a1a098c5d31e7504ae09880050255350e13390389a7f189cae84d3b8bc658da599c3951665321e415902d0ac131660ce81a1226d30aea35910e967f2f8459b839317d92ac659a8bf9072e2f7a545ca8b2d252a4e6158c310a7e2cfa4e1c543190d16ee915842d241516d66bc8d1907322e2a176d6a30b6a03cc05682ed07862c5c69f80eb1a7601f403c821b02d616ec6a18a93060d16ee69d82ed0b6a0f0c58b8d3f02c2316410d878b0f1203ac10180ad01661dd43be87530d7e1d5c55896af0f061bfc4e185bb00523544142854f03253166b57878318b24cfa801c21b0276563c0e54fb9a0921bd2579d56d15e610ac92945118ba214427b3c535268531262e98c489ea71c94a404dcf8e42373a1f8c7ab07e13c4637095ee9e17194ca534eab8dc25942738c7252abd371637394209b8717cc98e4d538c5e40a26a8c3fb07ee2dfa58bc77d0eea178c58b87529a9b47dc21691ec962f1b1c58b45ed8bda370a6a5c46b1df9351e1628bbe9a8b088c2c74d3f81e61a0a69dc1750b6934e6079829e9a2f345c59c4d379a5633fc1c98b989a2f2f8c1c98bee94e329ac53884b114c53456317845099df33bc96084811b05344608e81929a1b017477e4cf39a7a2de429c8d3a99df4b046d14ced8bd611c48114ceb80b6311a2a4c549118b23144334b7d813a148c0c94ac995922df48924ac989b6139489146b98b9e00fc27294250d7125864b08ac927a9339e27184e1228d16d62da96a2997b19ec07e4cbb87864f5a5e9c33917a532e63be87750ead03ee111849d01f52e0e1058b82996f031407c4cb5872633f24e1c3c3138532ce2f6825c99532d9c1c98ca8996327cc1c989708b77411c2dd939e97972f2c1c98b30995b2fb46048339179d278e4f18bf299470b849fc4ca1a7a2301264fcbed1bca301264ecc1919372fbc19c8bd0993310e48494bd797e62f5c19c8c2e992f08441058b34992b47dc21c90b4992713842034c91a12a10b484b4c8f887210bc94a4acf959e357a646c08d29cd322ea5982aa9913138426b90f4990f14d459e4c8580aa50ea63dc231052d31e696d93fa98ef2f045f882c5184931d615585d30082542a637c5cf238531a601a8e5498cb456426d915298bb042426e93dc98b317b41e18297056e505c97d4321861e0c841864c5389b65002625c5d12469270e37f89c29893172c2e291c0988f17b412f4c45a46a13948a24c4389ca13749304c419882428426d90a49883139426e90f496fb13748dd4b298cd6430a4b0c4e527a916d617685b512c2178c3be83c32d5e4f5c58bc6c30c35283e5078437085642da507cb29217525862da85e305da5abc30c45b58b6a1954341902901ea03b4250877d0eea0f0c05993d70eae2df43618b168b6b25842da877d0eea0bb4a7d83c30eae41743be877507861d5cb57898710a2198497d49618b6a03d462180ed188a53ec3be877507865abc05987530d7e1b0c50789610945283e2da877d0eea31022dad51b188e02b405996830b6a1bfc9b98a0e8b6b312462385b51a8602b4b5783c319be546c3c5877d0f121dd497d9577277a5a24a4f4c478cca19846a18c4698930fdc2f58c491dfa0074b5789d325f531262f583f70cca311eb5792fa988b30fc5d98c438efa1dd423584a318830f0c9d34adf841652e24f1cc2d058a2f124c3c9a912f20b144c349618f161e0c2848b7f107e0fec56f81911c0a278c50d8a2313f250444b04b17962e156261fcc3f217610e490e4c3f886a10dc8604c3999be546c0808e112ce130de0268e2297672ecc860842d216d2ece21c958297032ef45f682c5180d2dfe284814d09fd2df632c83f71dfa00745bd4b718d8e2dc25bdc77d0eea1d4c19f8b718d7e4fc216bc39305ad2c5e58b850896d3290c2468a48933326644d1898512b250444bf4b6187265ac25acd0cb0872)) (q (ReplayFast.packedGroup 6 0x1a262818688912f10dc71b4689912e113c208844507fe099428d851507f2158c2b28ced09ca136c76390591bc6290c73681c5008e158405b80d50d121e9c6df4e6d87f215945218e6d1bc6158c23f8e7b1f4a19647cb878d01ba1e9c5878561018e4e927d2c5651486378c2b186891aba011421b8e2a9d533a646ae4897912e10425b4cb6914451a261fc8e6d25be13fc2f384710d121852736c5e50dbe16f26dfc6590ac615947bb878d0dbe13dc2de89f5129933b62b28d8c84cb1044132844d112f15ac2b28d810a9e14046be8d870d5e3612132c62f0c6616a4132866907fe111420885670ac622542c185010c2a37a43c684f3112e362a132c5670aca367c676862f0b52111423f85830a020992676c62f0c660ffc20885670ac611fc6f488950b0619fc3c68dbf09e6225e26d9058912b159c2b28d9e89673aa4259489389e214547c285b10999125608295c687ff104444b866b0b8617dc23f8435261e125444988950f762194736930d26da4b9c1ff84db09c24db42b290651f4a414c6768e2a9f4b13c47d285670ad214546ca5065a0ca386a736c4311bd937ae702847508f60254067802a912f10d420885c30ace15a444b803b2886422c201903120be218c73687bb20e237b428a901509e2365244bc4350822170c44b8e8b1bd6170c2b18e6d20e2355c2728ed9008e07140b5816902ba38ecb3980b701aa1f2a736c5c309c239b41ff552d806a00fc6f8816b1c8d510e01d84971102100a973ce1f02d63aea31dc6271c824b9c31d543b807a232a24ac56b0aca390424a889511054d06405941c99db35746af8ced0b0619fa736c86310ca1eec44a8ded261e417c7369014a61f15ac2b2866b09293e9647683ff09c23c62736c4f10ad2356244bc4db210a228443483fe892f15ac2b3957c888b104473685a3088a4c3c431886d112e21bc40584971c7637f472080411dbe387c71585152786089c6fb449790ca2254431886f0b4216fc2b58565006a422c7d28e41092e036c6458e4d1e263d5c783530f8b7e4db471d8dfd00824e0a44bc869118e225c71d8e3109c2203a44bc8630f76168c2df856b0ad200d4845889709c213948298ecd2b8254f4805489790d2231c2df8fa5101e225c06f8f9c9f4b3c94a9880df1f493bbe720907e888b1044736816b088a15ac2b2930f1d2a4c344328895092a19bc777480f8ace1594407530f888a50ec33788ed10da202c1138ea2888b16fc7928041211623b4431886d10de202c3dd905f268211141138ed8888b37ac2d385a50ad6159c2b18045022e00ac0428445261e40c29a0c56b0ad2012c02e841320294c3e04e8099261d422e26d8405288642162b385690d1a12f244bc56b0aca125c44b83fea0f3010c9aa8473012a147410180f1016d3d7e04a802a9e57024c0154e6d886e10ac79585a30b3e39b46fe8e1b00823b7c71584f1084e006c9d74edf8ace15a476f4e6d8ace15a47af8f01008239b48028edf89b61a3476f93929cdb01042d185a10b7e41e473682ab1e7e329c27084e51ff2402c13e8eb4a0f3159c2b290652726218c434886f118e39047fc8f57101e402a832c4e5203705ac75a4f5f8b3e57cc2788f5f1e264194272901aa0cb01042cf95f309e24e4c436880b044e406e0b58ec69ebf16fc2b3856909b61a3425e88a110d2101c986804102d63a52795c5bf0b3e159c2b490151e4a38ecaf9804109e2417c26d868d080e3b7ea2184bc9c8315ac2b38627088537b62b585692bc51046a968edf007e3cac2b58565082216fc2018865112a1254aa2908a882354b476f8f2b2aea419401f856b0aca37b483c84e30802218c43287bb112a125433484112a924212208c5690822406c2788d689bdb54b476f8f2b2aea41946f6856b0aca55dc4328895092a19a4845866b2b064212208c56b0ad2104420993410bb2013c7af861904d23902ac1c5670ac615a42b28d5b1aba356428b85830a02495aabec089088955dea968edf1e5600fc9c1908aaaeb00fc26e84012adb510caab4f2baa5a3b7c01f8437086a10ac72090852036179caf984f120ca1374aab88a110d2101c2e98f2aaabf06742a555578ace15a408484beaa97111443788c2aa9319c47d455458cde3ea2a9ec04f082554b6795816b1c8210dca9695318ad615944768897092d50ee2b58565287554b606f8fa8aa571a5416e55178f560fbaa85c4d71e7d539e313844880e300bc03854cba9625454277546184225182259c4b31aba12246aa54bbac0a4bd2a5cc3d70dba1e32a59c23d057d529e32d8d509243027c4905483829a24b4a145481893e0314982947580ce51d2a3bc60d0c0e16f295dc7b30cb2163c0f5847aa3674aec13150afa15e10e48d954758be61092857d0af085a42aaa38c5a90b42186aa36c17b2a625322192c325260951ae00c80c904c24c1234fc6a30d3e1e32a24c6df0f1a1a8c27f51b989b646e2a1ec0c925f150ee4768897092950be9d585e72ce2019c98254258bd20982969c7910e3a5324969873e912f225c43354218d321a5c3c6540f84ce4fd20cbc20d0f3a065c1f554058f5a4cea05fc0bf28914fce3d984a126752b1e3d08211091a2b1a36bc6d90dae16f29f3c4910f4222fca0294f0a7bb1e94361940ea75308349d453d584461edc9ac53d386ba0d6430e53b786a24cfa9d4d47101cd) (q (ReplayFast.packedGroup 6 0x5c4496883f1d32061c0c887a716c233f22c6c7b707fe160c2c687a90f661ebc122877100ee140c36485d50ad2366c6cc8d891422379c0c38f511af61a22508c5691b3a151c83585ff1ab12826134861c8f6f225427dc5670ad2140c6ca4245942201dc35583ff0d3a13ec3d787a90f6e140c3b9876b0ace076c3b085691b9635046e48a09048a15a42b38d41066e0ce4a4c8cda9413159c2b4839107320e545d68a091a0928462b28a2309f728441ff877100ee1a6c27d95931ea214b40f881f30ef215946c68cfd0e12357453d87a716c129ee2dc85b70b4616ac30a8e99125a11c2508c3ff0ee201dc34d84fb1ea21ebc3d487b70a061dac2b48d891b3a366c5c98d25175e3aac66444fb8ad2159427d8d970b060ffa2b1c47514f64bd227dc3ff00ee1a6c3ba87710ee6158c23f889f14f64bd428e87490ef2160c27d8560913f104423d44fb842636fa1ffc4fb07fe33b2344c3c1039d14be6a285bd089a14ba27dc5032a7a0ffe23f8dcd2a8a13ec6e683ff0ace15a42a78d9489f715a427d83ff1b3913ee6e683ff08fe13ec5088de700ee1a243758b690d921a5c34d86990d16375c2b385630ad2227c3c681c31bc6377408784c3114a20cc16e82df06260e5c6ef83011bc12ebe19c964c913f19641ff85690f1601dc34486eb16d21b2434c856324ae35645d7889e96d301dc2ea859f07fe15a46ac84712be62da26f3c569172537660c8873107151a263448dcd87fe3e92683c4dd20bd1a261ff85690d11225e2f395f289f7159ca9883ff87fe341a238c435112d0ffe281847108fe0ffc6e684fb08ea11341fc86e303fe158c03b942100ee159452185bd1ae317546b844fb8ef613ec53d4dcd818e07fc0fc856308fe1e346e683f7083601dc2b2847f148635142ea867f1d51373627f852108e935c65b48d5c88e30ffc06385030cb2159475443ff8a06341c23f80770aca37341fb84f109ee10741ff92f5089e3574238870b0ac610d482c8de909ae1e3428d906a88e315940e98cfd00ee290c6ae8da508e22d840c38213298220fc6b88dd896c315946d38b970ac2151c1cb90531fde13741828ecc88e315940e98cfd0ac6076c39289730f1a2e5c1e983d71a52332c21a8b6087ff341c2818dcd09e2159423f877d0cb211c440c953507fe35726e6c0770aca11fc23b847b1aba2ebc3858b689ae313746f14d078a06225266ec5d50d912ebe03b865908e259bc5b4c4352749227e03b869b0d3a1a2c21a85670ad240ac7e19059021e130c44f88851ddd2c760c5802a94f707cc239853094cf543c1f340778aca01dc6f98a238ace367a222c47508ee1e0c208c1f909fd09960f9853080ef55dc1328df300ee104432c83fb088a15947d28b692a6d10462b4856508fe11d42788d9680ef01dcabb8df304ca11142b2847f1f4a379c1fb841125ea37ac0f98a7b0d531c9429844119be615946ae82650efa206423f95772a6a19646f983ff8ac20bb474c4077aaee55d46f98265088a076c2b4856508fe01dca5283ff14d2299c2848d711a0e0d7420887830efa198432c8e05103214c46e686a9175e07c40f9849105a611dc58e961b2be604949fd4411a5ea11d40f980cf0a62109c3bd87710bce1c5a1ffc26500ee11fc2228df32aee15946f383f72a9211146f995752aee104423f83ff04ca3f6403b877d10323cca03bc47f082211141ff82651be655d4abb8fd90e6a15941fd807709e2131423a968b0cb23814511894d092229d203bc5690aca11fc6b8807708ea5a2c32c8b1d0922373203bc5650ad2142426893cd19ba0d7471c80770bce3f0c7ee83131ea901de284835d2bea01dc23085609fb3076c2b4856528f6422ca9a83fb29c213c471c85e714ce142468395f500ee3514382835d276e118429793cb19ba2ebc09285472c363f641898f4ea9c311d423b877d29c154d6294852b0efa54d2abecca7283952960c894a4aaef15ac2b28df31b0155d66f98cecaa93290c6f55537898a38126f9c5070a0610442b48df32a6e153c6cd8d9d0d5e3622a9bc5672a6315a46ca4df38a06159c2b48d9504ca11fc9c095371be54e0628195309bd711d497a84f1083607cc6a285309bcf567423a4d458e521cb42de42659a8a140c22283f91a8a1594132841108fe37acaa4856b0aca36042b38d9f089e290c6a2826507f21114208856308fe13c42638523098a363470284e509c211ec7668de71d0207ac06393812a3a38c26f5c56b0aca36042b38d9f148655d427884c7098a36346f584e509c2011c76655758aca55266c684db09c2414a6a2c5650ad2365c6a2953caa8b087c2c7553d8ad236226a2d53104ca0fe41ff84110ace158c2b4847f211654f451c8d951b36356422687af0e0a163c6a281ed161612446cc865928ee1ca43c6553d88fe1abc10f858f0f523672a98c56b0ad235fa9d2c42b20214c3e063847aa5cf13c475a508b89c241aa736c5cf2115099613285670ad23e947368d949f4b15a42b28d969cdb0994208854f0ad236246ce86af0d13141c6cd42658d1209947d28e6d20cb027422b4fa58d12159c2b285851b3d39b6344826508a239b4278847f1f4a07fc3c5847a9f4b39b427a82650ac6080c04c8f849cdb1a2413284110ace114473684db1b1539b62b385631bc636fc802842b1ab536fe27c8473040536c62b585671b61) (ReplayFast.packedGroup 6 0x4e2635184cca6df4e2460a53598cea54fa972d36f061d3bf646688412b09351e109956090fb29ec97c434b843a1ed41a593588f1f084caed46b58a8e2e5a214cd471dfa10a497289a728ea141403584090d6a1a1423f9481093650b42fb8c1517f63064552879b10f91ad602e83f71a8e3bf44d395ad085229ec972867526165134b0f808300861e9c3da87b30f1e523c282806b08121ad42fb829f07223054abb8be317de3064607871d0422283243ec20f10f955de5568c0b041e123c43e54e9872a2832214cd471dfa4b9428289a700ba54fca05939b084a020c142859f0b56004c02295770f4e05d421486c929d12f7e5ef8bf90ca22cd2abbc6850a061292972ce392a7e399a77ec6b50bce57cc282861c8d6b351c02e83f70d6a54fc068944b045e38e42f986752a924c2c1a3961f2932020c02182892aee4b9414f46b59a8e3df402e8e67084a51d477e9645057607cc0f580c50d6a0d1c21446b5850a0f64a2a80450a0a004c2d5859f05e205d418386b506151f463e88c1695273a645fd49c393862a4ab0fc3d9043601f441f81750136587ca4c5645aa7e3bf415f45218f1a1484b22564d86020a7a389c20328a60e143898deaa2af455c26e925e9e0b395478256458d3e134ab21cbed05862ef26a3d5d71a8e5906b208aa4a9072aa45e2cbc505862fca5dcc2c317714e2659c94d518354c2e2f786e72be53c2e3cf85ff10f9351eaeb8f1b1a8e520c02e83f71e16127c99390f5084a2fbc2d587b51bbd3c2ea4186829a8f520c7858d47134e12849c44f0b87b6590c78d94830812269c343847f093e305410887a3181a2efc9858f0aac870f6c78d964329061e9c3c783db0d0611fc24f9327182a084402e84250b56399c6e1840902d605d4278857f1b8a303436488cd193a222c6328f0b18f9520eb2183f70c3a179c8319471134e57cc30d80c72a8e127c2d386850ef25914a419354ac8b031c10d80feac87590cb26437d8c6a0df41485643ac8a127cb215645ac9a1eb44d396450d0d593647a8f1aac8b179c28295f2ac87141473349a78cb234324bbc9a712ee0b144c2564197de0b0c5df5631a9aa2a0aaddd6732b75587e08e802aaba357441f947d197de0b245524429aa7e3714b468429057e17bc3e8561587820742a29c32928a5583ea9f96830c8a0aeab05c69b09a557f635d86c10b7957bea9f8644abcf0b245f855e387b2032404e82028d271eac3494d499a922c42af0c03b08053cae118805d07ee010c7954247854618a412380070501575e1aa95a6aa6f16c4a9b55d183d60afaad3c3b52b31568e6eb8306ab2f00fc2015595818e030422a557787ee08bc2f995770ce9560e32d80a8aafb0a7c0498296aaef3c442de55758cb25a32aa3c0c70cb2127c97a4fd3817a3f4caa38aaaaab31e9ca16554982964cda9edd3db025552de37394b6aa7b1454353553785124c5aa9ac7030a1154ce319851b08ad54c62329474aa572484a258452aa2f02642348452aa1f16ac2d18614a9e714740d98558a8f31194212546784960afaa2fc70b12c14ede36e93b6a8a3150c6f251178d9a445a1afc35f2b3106a60bd83970351510632c841d08f54e961518f8aa69f13847f452fb8ae253ca8a6c5ab0b46186a8a5c3bd29d5441e35082f083b31a3408495d681d30de417840e381c607640744ab78f32216442d891111f62adc37e508b83e20e2a83ec39328f205ecaac507b8f6a0fba834c72b2c290d5e1de9516844308841ab50558f6a41f2820ccb311ee1a1a762c2c70c9e1e7c55584931d89403628b84cc9d6317347584c65988631927f7c6a705b53f664ff89fd00553d7e087952a99d71e0c67583329e67184c3414e4b89061934446427b84f6392a78dcbef1a8f351c60b4ef78b5e169c30a4eef8d5e4ac2767c6af24c931be2e28c6e9d6300e4abe4ea98b52168430a4e8384624bea719c3d90f66196c3c64df387ae053ca288deb8dba0cc26f1c2e306593786a7f81ca9bbf4fc43404ddd8936547a6e6c46520c5372e2e6962328393726a0e80391b7f41a44044d95872e33926bfc5df0c0535c60ff81ed01fe02840b5800c9a831c2ca2f4d05868e4cfa676c6532b2d316662c90ff033e441a642cb911b2615146c644b989723c6a5d6c22919091bc62b885730f5d12e625c8bad1c6512e625c856d0ae63bdc3788ad089732eb47198e830072174c11c880910d63fa42b687850ae612e483d8e8920aa1374029906319b71c2c5bf44b989ca136c25c8ece975b174cafe85710ae610e421781290f5e4032378c57320821bc42158437025240348318e3296d3042426f84c18d1a13025b0cb61229a136c8a54b6189ca137492046058b8e57e4a728604873f0e7c11c4b1d8f6a1a0253dcdc301a251d2511c54504165102508caab269e2b4a45cc187043215440e748ad8a7624aa289c53d0a25227e45c88ac8f6f082ca3347af8bce10821ffc7a92a8901de1ff85030ad215ac03b8d7e8d13063c58e458d80863d7a238cfef09c63ac21ffc56b0aca01dc6c04245aa661cfa03bc07707fe1c242c682450eea15a42b2847f1b2e11c4278847b018e1a2436487a71d511a262b485650b1a365c23884f11ae201da238c5650b1a11fc03b83ff0ee61dc43ba82450f6e15a46cb8d8d148629143bc8563113e11340a68473083635742de85d508e2)))) (q (q (ReplayFast.packedGroup 6 0x3fc5278a51146a28bc52587910d5e15acb4996348d530fe41fd87710b0614a21f3c3f301fe0f3452783f707f20fec35495410a6214cc3be897304465b3c1f38a51146a28bc3c886af0ad64b4c39f8279120e51bc4db86530f8e238c16d963292e714cc0bd85b70b4a03fc3648a4f07ee0fec5288a3512861e441cb86af0e7e081c4918245124a2444092850312c228ec2c080dd0d9a4a1450b842d0de91aa60ca85b70b4a03fc3648a4f004a005c1fd86a9016e25cc5288a351286151c357911b02d64f824b9c3f707f607c427f81f50ade25ca354c3f707f607c427f81f50ade1aa44b9c5330a3e1e3432387c781fe293c5288a3514761e4435785692cd11ede040861a8d530fcc2db85a501fe1b24acf8f4b14a228d450b854714fd0fce07f83f707f643da1f3c39107260fcc7ec4217949e29145288a350416283207fd4230f8e085cb2d85330d5205e41fd89732cce0d9452780250b6603fc05093871fb21e7410483930c561edc3f689a510ae504c1f380f30672276cb4383c32c5103fe3e382170d5207cc0f396670b4a16b41fb83fb01fe03e45bf80810ee61e0c30d86812da5508e10b83fb12e625a2a09c0812a351f1e0128217002e0fec4b980b72d45085e1e68a4f0f8e29042b3871f042e504ca4994fb284558b6366962d125553ee51a853d07ee0fec50b8503147612c42058581250d524e23f84a11496285cb49914b11662244a3e961ea847504c22d82170f8e377651a89690aaa37742535413842e11fc520871f0ace1f1c1e68a4f07ee0fec2898a2f22da29f44db8a4b142e250c32782c70f3217fc7b392f28a27127451742178f8e1ea4aa2802506ca1f1ca428a41149e16cc2998513146a292c4b49509052226dca0982171fb1504e10483932c3e0dce3ce817f0e3e159c1e686cd12562304429885f109623841f482a506e5144e51a87c7290a25a43e38a41149e1c7c2b383cd0a26452a9c3c025002e53ec05b514b8f320fdc1fd969311c23d9e36686cf284628ea289c8532d82144a3e3ca41148a1f1c7b389fe842f009400b94fb22960ef410b80b705353d9ea09871f0ace1e9c1e68a4f07ee0fec51a8f6714760b6c9c389d6a82714d451a53878d9e1e6ca0988d1119a244446f94d10c8e5a3253cc4b12a211f1e53c83cd149e0fdc1fd9493146a291452596931482250c7b385650a6a1c7c9c387c7147558ce36789d6a92758cc517856b14f20f3452783f707f628d45228a4b2d2629047b38535090e1c7c51d94930f8f0b6c46687c713ad58ce1fb83fb2d9e1e0c5bf50f7ac660fe41fd8531105614a253fc3fb19b605ac4088439085e29fa871d0e3085a43dab78c7a72ddf0bb434056ed894a2bcab75c6590d015ba6240848d14b95b9eac18680ad9f0fdc1fc96ceadcb1e6482456cb87f20fec46f95b10e365b2ab71c2c312855b861d496df85c20c1a1f6c0812bb108767ec821d07da0ed47ec56dd81022ecab6dc33913fd5b6604093faa97f0d64b59542b87ee0fec36686cf28550eae1d594be94cb15a42b38a64ad8b02f405d96c4a80f1ecc250868494db0e5ca0345fb8f360fdc1fd86f90bf61b3c53656d7937e0b1453b56d595a2463ab69c3f707f25b4625184ad2d9f031c23e56cd879627fab65ca6f294a27bab64c7a1058a19dab63c64d0c9e5b1652c916d137d37d616489fe921704ecab1417d841205f40d3427f83ee1e3211fc0410ba609fc11f48338b9e1a3c7af8833121637d2197c6dd065d5b0e1da907aad83599c28192c6ad7f15a42b384c2ad7b1bac0cc56bba94a157ab5cc8f51fb15ade334845b09555ad601996238b9a588c11c4ff18f2a3fc2b56c39107ba3f643d883eead53267c2058996a1170b84197832d0ef6422ab4fc5cb26d95a4e327864d136e45b45174a0b8bc2282ab2fc77b0ea527261068311003e16b413195a913920b0c45f83eb00d6597a4e4c9cd13921e9ca68968d8bee1a02b43c34f049609b2536c9df05b629b2354c3f907f61aa2b41c3f707f2591253ec3f707f2196424d847492eb1274b45496d92da29f44ba56678a9e596a7ecc029003e009400b8fd8abb70c9c13049ffabae27fa4d0c5650ad215acaed8a5893032604a5289a0acc30fe41fd89e5294a2882a15c9db05b629a2a11c2db13ad15de3cd857687730ee43da9422a51f1ed4a154a7f87ee0fec94784d7251129e6b308a790f3e29fab30c7990f3629da53eca7d0a7229cab2dc3f907f631524b7c3bd053d25b64b6853f0a8a29ba4b6c96f0a6e25b288dd11b21f20364917564f8aa256128b6c66522d945fe205875f0e8145b61fb83f901a211f28b5c933058625e251ed26f146a25a451e9585027655840f9964f22d5336e1fb83fb19b610b494384dd22d9336e95484dd22fd28f666d8505147959469318439219d593e1fb83f90cb211f251ec5b70b4a1b241fb83fb05b600a4109813b039e061451e4cdb8f4e1d5c3be875929f21a041fb83fb19b5591632c8474ac671dec5bf526f946a37744b4516b87ee0fec5208a2f147612c4205926e9bbb37745178a1722d6587e2818a3aa2d7561452083f707f612c4205928709c604ec8b555db8a062952ac2c1872a8155de1788308a573034495c5561842604ec0e74deb85c237aa1a6c34d07dd3f362cf85ab0c0e377a45bc71b1f9a1e4435788b72c6552060c08137039d) (q (ReplayFast.packedGroup 6 0x184c4c944eb81fe141c52243a181fe141c52283a108fe03fc4ff8141142e0fdc1088abb072213ac05980f317661c2c4cd80ff0a0e13bc2b085590e4a32ea277c141142e28f42a188e089d711fc4ff821102822aec1c8821b01fe141c50b8337004a16cc1fb83f907f613ac5d990e5196e1c2c14d829108c25294471856112da238451a44eb93fe1e8c55a88d110f608440a08abb07220fdc4fa80ff07f6141450b806b02d613ac2fb870b12c2294ca2b8a5e89d703fc3d6850709d65bbc64344eb8282285c1fb85bb18b228f21d0c0ff0c26050450b83f72db908760a08a1707ee0fec85e842f24110776040916d2351050619b821d0f6e285c1d0891f22da26841f083df066e03fcb5683f907f6265c2828507090a02f4b54899f134a266c3af917f0afe25f446686dd1116118c3b4876509de13ac0ee84b1028226023dbc7b712850e861d088df8a0e03fa1d0c91f22da1edc1f083df142e03fc1d092bf11be37d452e8505274e242a46fd16d142e4afc07f8947129e254c28293a72962252c46f89388743247c8b687b7074203fa48fc9b72dc61ede3db89929217277453b950714d5237ea8a87408f6f02041ed80ff0f6e576430992bc8f6f03fc283833722da0314a14936909451c6e4f2821101fe519413c871b145654243618cbb0e4a11fc3f28a208e370844a6b83951df917ee3d686130e2d144e1fb83f908fe120c246968b14b1086632782188a1f1e9454d445f8bc204245d64445917e52bc48f43b38efa1d521d0c65b094a35421afc3f707f225d205fc2c3017d086611e82b0842f00d4b0840ff843203fc1fb83f907f60d7c10b80ff13d20854059890a842f086410b873501fe293c1fb83fb074214245bf82db0f0627a44988a45142e250c4eb83b30f36123c560882f11a2234c46c89b71326278448892e110be050c7ec89c914950e8610c80ff07ee0fe41fd835f93d252942ac835f029a13fc3b9821701fe27a439395dc86bf142410cc5030b4a16b41fb83fb043228ec1af83a1145e285c205927d090a10d421b894325121edc87043a184320d7c1fb83f914fa5a2c5258943142e293c1fd85ff09223d2c94f4219949e0fec23f82190a260d7c51a8a2f1476250c8b68a7d136e292c7a58a17058e1e642ff904909c21604954421984320d7e2228a348433285c10c840b1475086622d82172cce299452783f707f20fec93b90010b024a1c51a8a410a7a143ca498ddc842f294410b8a350a76290210bc3a106be16dc2d286c9043228d452786af042e1c6c4b48a190bf6117c3c8856b07ee0fec39f891d1ece237a38dd0750b0241322fdc3f7252216049424217946a293c3578791042e28642b580ff07f20fec4f796cd28565294537871b0e7e248c48e89112d96584c3298337137e27fc19c89db134a0b8412593ee8743085c52289ff0a060e6451a8a4f0d5e0e842c08972874328d42db85a50d9203fc1fb83fb24de4aac7a5968114fd0d7e38d8a40842f0fdc1fd821705b615d42844217949e086451a82170a8215dc468891101fe0d7c4e786cf2db6584a1afca4f043228d410b85410aee234448889d70d9e584c19b83391fb20e84acc42179cd6293c10c8a3507f60fe407f89f7294a29cc29a857711a224442fd857507ee0d7c10b89de86bf0ce47ec89ab07420d7a735ca4f21ee28d250cca35149e43dc50c8a4514a239ac520c0ff07f20fec4f494a5148139ae5278219146a15042bb88d112221e6c50c850b0b6e16943648a4f07ee0fec5bf86cb142e155cb3f86f4943328d42db85a50d92293c1fb8a171432294451786af14fa3d2c7354a19942e28d42db85a50d9203fc52783f707f20fec4f48a51145e52943578a7d14823d2c29d85812d0125ce51a8a4f21ee28d410c85b70b4a1b241fd92a1088b25cc9634219946a086494b847f24f616dc2d286c922361174215914b07ee0fe41fd8509088a28628a5c5b70b4a1b2407f83fb0a06452c5159661256e287a8a5ca4f0d5e28aa88dc3f707f6446c27084db250d446e1fb83fb2519086693d847f0b6e169436483f707f20fec8a5911b253608642c7877508ea28bc22e928da51a135c948529b948a452c528911b2b0a49ec23f85b70b4a1b241fb83f907f6150494893e125561174092929b2d065a2c2228a710926250a8a5c97322954a6e1fb8a19085610dc8b8816b21d1452e2db85a50d92293c528855714821abc8a584b12c3d452e1fb83fb22964a3294bc0ff07f20fecb5d89e8a4f716dc2d286c907f2446c1fb927b229710ac50b511b949e43de3578a5094ff287c258966092e703fc1fc83fb294a27a24b4c3f9252e160494d48e38e4e0ec49eb46f98d9e0ce437c48e187f622de91784db244522b60b683088d531dec3aa43e785da1a1210bc2db0a1103fe52786a90f221c742db85a501fe1b241e683f707f622dc10b964f146a2904357856707ce0b6c51d86cd256e22b445d88530b02160c488914b11c21bd452586470bee19fa1f3ca350d5222dc10b8a4f2c9e29044eb86cf07ce587a10bc21712d122de52286a9149e28d44ff87c78e3a0844a7443e794f2227c456421781fe293c1f983e70d521c741cb8a41146a085c45b961e8d5303fc52843e781fe0f9c38e8a5087e729442a38a3487cf0fcc1fb83f907f61aa41f386cb0ef61e0c298852903e614cc23e85810d0a) (ReplayFast.packedGroup 6 0x2ed244fc1eb0eea553243dc5a7045e16bc30c871504d9009e4da822f0046583c4da86ff2b5a08bca9f823127360ae40f58775004e55322dcc89f1255009e4da86ff2b5a08bca9f8231057202e43c1955103e61df4299823304620e3c516896713ce25044ea856b02f6081c01385031471009e1198231071e279c1e68a330b72009c2748145275e1fe429888c1125628fa421c2312c391ede2478f3a8ecb1c943aa475d846608c41d693f88e27005c10d871300f254e4a4f95188e27005c07e94290186527a33bc3c727c5185e105875c88c7102c44588ab08c61da487640a58f3602922dbc0172db2051c0a4949f295916ce00b808118f116b62f48269278116962788e388a27031c30b44ef8e061c243c644eb812a5252240ce3926164cfa1fdc4e309ba49721fcc65b19d50fde2e985c523390e8600b872b0e5e51da1afc5e11759088662c910c83bb14c429587250ac105066118b3b17e2535461440ff984a579c55340298f423ba200fc42f085a437200bc0ff0a0e007c4ff8017028200a433496d703ba26920a0c01f01fe13ac07f85070442007c52c814101fe0fdc282835d15aa29a2110c029003e0d7c522402993fe007c00b80ff00520b24283894e8053005c4ff87a1003e050446f83a12d8e28944a796c5041a2b4c9d4885b11f610e433b401f81fe5ae401485750742005c334814101fe0fdc1fd908109de0b241c8916d127e24cc255835b003e2bcc3859072805303fc01482211fb100a62ba83a102820fec840848107f245b40148081132d0fe61c88017058a0fdc1fc89b92d165b3c06382ed139a34e41cc964912b512062ba848107f500a60a08575074242041c880170cd216942d683f700521864a2e898c805303fc2db802906b609dc1368a130e16092cabb4481802e0b141ed85b300d6144c00b866901fe261c4d9835b04ee1c2c24089ba8b67005c16283db0cd2050407f83f70a26261c4d9835b0a0a0204864840b1379144e062845b002e19a40a080ff0b4a16b41fb84a3285202041ae861915e626321fdc01702822b1c50b40258b9e101200fc01f00490e8650b8017091a1244289894e803f03fc1fb806b1c7a1c5421783a0802f007c00b80ff06b60fec3898a2904de09dc966916d0b66529a38dc7ad28591c4e00f80ff002e0d6c1fd826f259a45b413b814107ee2bcc2d9c0810b6513be49a84ee87f703fc00f861314521c2c1ad814107f61c4c632816b090305041fb848112751c4e07f801f0c26298a35bd48f03e624ba2d9c8df094913ae2838a24804b050407f83f71c7a1c5401290c8803f007c00b85ad04c226a44be86b712662634275847f090a5a0c4cb44eb81fe13ac46f85b3134913ae4c680ff0a0a237c47a899f134a3f648bf84eb132d1adea058979131a0fdc4fa89970ca603fc2828507133e59644d245fb8ca659622d9d6b909df05041f944eb87f245b4aa3916a87e71e8c42143a182820fdc21b924c86a3432421690d0806f10bc21c9252804b10ac865401793fe0e8407f850707e6289450e801701fe0d440a589ff1bd611844f28963072613aa00bc0ff07e628742838a2507ee0fec16d8a1f276e0094a0b865b0dba0d449e6814b13fe08f416983d70282007c00b817102d6020c6329465018a1c2c01b87130e350fce07f93b7004a505c2838351279a052c11e83fb07ae050400f801709de16cc0b88083018a28d4632870b006e0bec3618203105628f41f98cda8b6713bc07f93b7004a505c2838351029627fc9fd93b922da03fc0a083f707f637ac2d98c650e165bb22d9c1410b6513be07f93b7004a505c8b6850706a24f340a589ff07ee05040b584ef1bd60bf449d84810b672984529896b13d60e4ca2c448189b61202277c0ff06a205ac0a58460804b03fc9e683510dba17ec17e80ff06a2052cb6c8a1702820fdc07f861306a22bcc23f86dd279a4edc4ff83db0a0e4e9c6a68a0721020e4411e85fb006e1eb413b8171052e03fc36e83d7003e00942d982910702514c35b878c874328a41d080ff06a20fdc1fd82db09de050407f83f707f605ac5318a7118ca493c385842d24bd13be07f83f907f652944f9850714ee13bc1c8839507262a049ee897089df05041fb83f92102421c23f96e90a665382275c1412cd50e860a580ff06a205042838a7714c611841d0966b12e112060a083f707f6493c21790cc8743052c07f83511bd61184658421d8daa29e20a0c4eb074203fc1fd850513fe050450b83f707f21e8c24084ef1766087450785f708fe2ad446988fb0eca5b3c06396490c8e19dc5318a7112e25294a0889f28ecb050450b83f709de283c1d080ff0ebf141c25644ef890245b41d080ff028216942d683fb02d613bc2fb86190e1602044b08a6312923b144dd44ef89de02044c944ef942e03fc283814107ee2cac1d084ac890327fc3d183a101fe141c2828141142e0fdcb748ab511a623ec2408a6b14aa193433b85f716562ecc4cf80810955120607f8141142e0fdc1fd848114a613bc5078b2b02d6517a277c3a125b203fa240c141142e0e84b7480ff0a0e0fdc20584a3240d0e8607f850707f614140a08a1707ee0e84b418a0f165605ac385896114c2294c52f840b0902481a1d0c47f074203fc28384a522da27fc27587a3156a234c97089ff0282285c07f83f7128626dc45f806b1766))) (q (ReplayFast.packedGroup 6 0x15b47e38d8c94b30f542b687a90e4e284252bc3470665194e05e865305860aba52ad6a513721a12529cb6b16e529464e38a04949f1b54a884a4b82ea3532522c6c50d7a16f23e1c7a7135e1a12011c5cf09c21cdc3e19392802b31ec0118015078202dc5da4a4187220834b584a3f846608bc1a793ee947b109c71e4317846608bc18b4a3b878631ea27ec1f503da13f251cc0651da928d60c88731075258f2517c4570c661d5a516c2132796072a515d24b09ae4922514c0cf005528961e281870aa65582506c20f141928861d6828d079216f2411c0b5015e2692410d43927651fbe6e1847928e91fae06c80331b7e50722bbc0411e8a0aaa21fc5af0bd2179c034802a854b18341d08a01032506960d280812a3619ec33e81e70a2618243078267008e06bc089809103e607c417f8c7b052e00ac0348421054a13dc13f42a594020e140c941a5808e024408980812a3619ec33e84a103ce144c30986090c1e17dc82a9653005609b411e947504a209340d241ab8e4a1d4a0d2c47f035e044c04881f703ea07c40bc812501421424a2485bd0aee06942b287a30422531446888cd119e24449b2888b0fda241c0d5839105260f0c18283a9157e068c2b08193140209fc31c86cb09e610fc3f782a50a822e72152c7eb054a2d745a4890b16b50a9644588b1054a2e9cad88b6e8fdf2d4c4588b9e8fd7477c8ee90b32316476c26d842f18e906ae23f81af022607dc0fa8179024a028414b8a2b04f218d435586c904fe1d5c36585330dea4c245ad8821174906960d7811303ee07d40bc8125014228a414b8a2b04f218d414686c90eae14cc0d58ca9034a2e8c5d88b57108620844118916834b08241c981a51a161fbc48888428357289410481ab14421fac9b2882118fd28a61c88a2894570a5c184828d220d28a66658a1f1b4928965d88a1f16cd15de23f81af02f202842bb839107860c142b08d29144a2dd22bbc50908fe06bc089809103ee07d414b82790c8a18d4146827f220e064c36584f3061214a43558533145228ac2bb8820945734d46988b7727da34ca514cc6b1696319c9f68c6c9043194cb534577904223546948577170615e2512cadf130e14e4697932d1a4d288666996b11b6d287e3ce884306721b3c0eb4a1d8f061dd438b4a198b7a249c30a4a17878e0742508c5eb269916e62dc821c802f005cafe4a07802e3f32502c0172a85274e00b89d29407005ca9b458d802e1632297c0170a5d280600b8d4493ff005c6ef4689802e1a224fcc0171bc127de00b931093eb005ca7f413f802e04fa4f9c0171af1077e00b81de8daf005c36b49f1802e4c724f7c017295127b600b900293d7005c63c49e9802e2dc24f3c01716f5279600b8a98935f005c4d749e1802e59da4efc0172ca9277600b966493b7005c702492d802e24b24ecc0172a71275e00b958e93ab005c7fb49d1802e56424e7c0171fe9273600b95789393005ca6049c7802e4e7a4dfc0172a3926f600b949e9377005c96b49b9802e4fc24dbc017262d1d6e00b875a936b005c9bb49b3802e4d7a4d5c01725b926a600b92da934b005c96f402b802e00aa2dec0170b7926862ff959a933f1914a958d152879266e39b8640932f1f0426a432f846608bc1a4832e932708cc117898d868e4fba13fc1f504fd169e2d385af0c35261e1058ff0890f0834243489f8f2e227a11fc4d7047d261632796c893030ec4a6c497d8f32445a4bcc211142125d62ea8d3a92e7024cb424971869237aa1a6c7b1069925b6351900c92d7033ca2049698cb6519a074c11d01d123f601c88fc92c7173c9a7495b8ba631ba4a9c20d15a525462b68e32929f053c6f1418b89364aea03ac18b00e925361d68ca2929701dc760494980ee3e4a4a3c0771c49251603b9044928701dc81f494180ee3ed249fc0771e1924ee03b8e76927301dc825493580ee407a499c077207524c603b8ffc925f005c15080272831248e10789c6923f1e74b00490b8f2e5752470c7912805237e34d8dda91830604a8148438f3a534230fc0c725e9121e16183ea86d71c5418443698f52536a158c61f26ce0ac218cc03b2b99009e4da822f0462411c0134317a7de25ea013c317136a210c01388c109510c5e4da831706321bfc2438369091223044a84319936a0c6437f894086330c644da822f046256b415c877503d60dacab3898486d726d418c95ad0f0655443ba836b294627421b5c9b5062e0c641b588df06b208c411795ad0efa1e243ba939b07b2169c71f89f924ae45fc2828a0291bf56b4118822f057207acab2436bab5a08c411782b903d61dd44218a012942265218cc317041e26d41b582c9157626d418c836b059208cc11891e306ce474a1b5c8c114910c664da8317063208cc11782312b5a4e6c15c877d2c8e27c21b4c843045e08c49cd8a5a8633083c1648abb04620e4414b4317804e26d44218a571346230453a864d0ad608cc11782310dfe56b415c894d090e1e0c3ba877d017207cc0f59551071e27644f683172942281218bc3cf046608bc11882c90f4208348f191d323920da41b583170632507a460c22f04624e6a455c3c52ac1121e01389b5108622ac243894c9157009c4da88430926122c52b4487890e251244fc39525c5210e06886651d05009e4da822f04621bfcad6953f27360ae4013889f1086) (q (ReplayFast.packedGroup 6 0x448c36447d58b9a08da029c05314711f060298a108f73014c50c44ef80a613ba3c6c0532bc51e2602995ba8a43014c290478580a6351a3bfc05325f91dde029882c8eb7014c883470180a637ca378c05320f11bb60298aea8d73014ca2446a180a6495a34fc05313e10c9602983248d0f014cb39457380a61a7a2b8c053284115be02993508adb014c8d9453580a6515226ac053297112e60298f7688bf014c70c445980a61a8208dc0530235112e02989be8877014ca77405980a6016220bc053124d103e02993bc881b014c3ad435f80a626d2116c0530e01080e02993468403014c980411180a604420fec0530f1907de029820283df1e44ae7412984120e4c5339408821b1e9c30986c32cbe143a084c05314721092036c00b000a028a029c10d00a61ff474b40538ae601b4086812900a6418c084803b0ba61ff475b842b2c4104a6086806d025205ac7244129821a042403685730252418c3438eb708562b440868e968253043429a84b90ada15bc3bf840e821b00fc084847f03de04343dc8128821b07bc086930d03f907be0fb820110ca1efc08681ef021204a421d85c50c0619c47784201821a07f65348f2c83ef080408681fd03ee173c431806d14e23c9c539822d04d23b9c1148416845b043453885cf10c607bc2b8857317fa30044c4840d11b5080608688650f7e07f40fb85cf021204a49778ef083fb3df403641f7821a3c0a0f7c03f021201b42b8856f0ae610ac21a8e67025229a480e84e5261a0cf44368fb30fd239e4b0b9006821b042403685710ae60aac404886b15a210ac21a8e67025229a4986901c821304343fe85730ae201b40f78e670eee1e142078129007e10b49fb81750e2e3a2480384dd0212204c376410d83ee1ff4761806d02ea29a482784e50b9e00fc7e881fd0f0a4fdc37581d9207a3ca47db8331115604342d683131e8d07de03685730f1208042b781f70ffa29a411687d508960d7c8198e8d1db642347b7803b0b9e3dec97c8f7308a2021c42690610c423d6c346845e86bf08b479f8a73045a07dc3fe8a690ae61f54225835f272e219c47785cb0a6a12e4443863e86bf172c0368789040215bc2b98e911c92398c73a803f1ede396497c8f7308a618a44268e7d010a394c346835e889707dc22c844b1e7e393a225d2b5089511660fb8e8d1db6423422595272619112e044803b0ada15cc37880a2845b01b40ba87fd14d207bc0fb85730ae2399c1fe93f7045a40742728eb6845b01b40fe85710f0a15bc2b984d51fc649cc7488ee114b63ca49df84cf1f960cc42d88021045a16b422c8f61206e178402a83130112112a26ac06d03fa15c43c2856f0ae6139426d8a651c923b243ff8f29277e133c11683310b62041401085ad08b23a7475e8055062602244cb41efa7ee01b40ba86eb00da29f40b581ef09aa31742e585cf211913567708ec309b629d20f7c06d0f0a1ddc53e816b0e2e1bac2b985711cce07f42b781ef1e52133c2668331020a008434585b10b5a11643e08ee114ca3adc76187ff1d3a3af40fb822d0626015472484d500761ae23e0c5730ae201b4733803f135a40748278fe31f963d8481b81f7045a0c4c02a8e9105ba1ae604487c083df14d425c856d0ade419c76485cf0d7200fc272873503de4f6a53ec6eb00da1c2c094843b0b8a05ac207803f2a4929d60fb868d1c9200eca0047d58ae601b483181f71cde00ec2b684a5094603543349017272e39544368ffb0faa3dbc79e484d80b609a4a4347fd82d601b23fad32f264512d62d585a30c31105e2f088da83ef105c036c06d066e14d425c81fd0ada15bc230855883df06542ad406d956a01b454d8eb280db01b40928535097215b40f781f70ade155c2ac83c50395037e43787d311de2132036c06d0a6a12e43438df901be37fc2b6856f0ab2065425a8809055512d63f3812a81bf139426e8e431d1238b2036c0df156a2a6c09484b500da3c3c02084392c1101b655a8a9b00d91a1e29a87fd097101b609484b5156a15b42b9816d14fa103c34395f910121f3403686f181aa1292343c5c50872317478a8e891e523cb43288ef481bf3da406f8e2115a63c2206fc47f0f121ddc2b685730fea037c34392be81bf1bc423f80df1bfe38742e9804114ea588206fc7f515aa037c5698ef095ab1bc42b98ad31e9a3c0a569c43715a11fd623f87f48fff15c42b787fe956b07bc0fe94271df238542b68571156a142255dc03317512ad67568e9f1faa00cc3758ab50e161bc47f18fcf0d1a10bc6294ab5806604a421d84391e9119462e7900e8c2f194430b4a9b8ada15c438a8508953300cc02680728ddb17143764a81885a2b4253fc313141529f601f80351bf129e62f4861894ef3c8422c4a75885610bc71345378a6e2cf2260d4e700161302538c68d0d1e29c478a4a738c4e18a47848f6f1dd529c67948ef494df17fc5a14a5394a62e32535c5c5007e101a534c70b27ed296e2b8856f020a0424267906691571a2c346868f277e3eea29ac53303ee296c455853494cb3ab438a840e94c7006404145358ada15bc29a8d9f1b4e14ec6c6453594c6150429a8da094c7364c29b8d8a94c3297c6d38d9f0a7e2e5a52fca5f173a14dc5ca4a5f8a7215146d04a5b8ade296c52eca5d0a862c6a52ecb950a6a2e4225ac04d009e12d252dc56d172e) (ReplayFast.packedGroup 6 0x11fc19b8eb711824e1474f48c181420cdc1c8908115be0d5459a43a3843605d4a4d868308fe05b419b829f053201241c8827913a242044608bef18360e8c6994f47995e318c6928d0f19da34824d2c9a509e201a27a2cc850a82150c5ce4e3f8caa20ea50ec9f303f9005e3098e3f0f4e319c4478a07143a105c00b4f3d81ee03bc0fb4ceb99d607f2796c7ad140d0eb63d383ad0e4e4f5c3ab82f71c6a06442ac4f298c0653941554f27aa92086c031899704bd18b611e81c30436546c3164df98f4e1d5a1c7cdf904660e3a229c09d08a53c86031825e9e2b145c2ab4f0f885647b2786c39921013c260ef870b27ad3c0e7338af29dfb1e741f24ef9827a04d40154ef58236134a778c9f1013a2762770c3d51dc12d2632a865716913bae11e825d081f070c2074ee98f823542601cbe1179e300c60085b917fd063602d94892b6616ac20789f1031a1a2401581890e653b9e6058c050a8a2cda770ca6916953b6e344852a87070e0c08e82f084f709ec006418d831e06343994ed58d124192764c2f1060d3b0e6918abf1b193b0617095ea94bb29746cf8d8d0a7a2e5a75ecc151d6f2ce42a18c0e9d671e7416b4ead8ae21b22371c6e30be93a7e9b78bee829f0b8c0a74e9d98f6005c3a94e978a0a55ea5a1cb4316620ce459a4b5996b210dc21a90d09d23167c2d586c88c5b265ca1a445d934a26ac735408d8c5a023422e8fab16bd3a363c1933e9d132fb455f8c04865f0d241978e7c9d072fb41f98c049cfb1eb4503888f0d021c5c32a8a44986330c455f8bf89cf32f4460a8c0d177e17ec6084e77982a2afc5f74b5b80a62d6c0fb46b983561582292c14b07ae1b9c16d86b903fa047c2924e7587ae3aac28486e71b8a07f4a3a852583e213fc29284d29cdf35746b18b850a8a3574a318d0e9cd717943744e638436376c9fd4e599c12394e21c8f9e9c9f443c21691089c933e144b04e43886e429a719d475141d38be853842f232538b68ce842d2325389e35283089c4b450c2169138998735dc6618b1917150f9e3d383e69c4300fc88e4e1d9b1a37946914c4b8b9a312a70cc6e1066137ee0b58dfa9c2b553c9824e0585260aea379c4e50de537fe3cd93e92b1137ee0b6826c9bbf377c1364df98b7a52444e84df5a10e2fba6f9d3f52b19374606180c11bb51e463cd87911ba137ae2e785d30b9647126f1c09508f937862a18ade9bbf17a42b64ddd8102086ca4e80c10186594ca568ddb827a277a685c6e71025080e1ea81fd0406342a651d5131dc503c6869842f24a902ae07580f10086275c0558ca29b7f136c8284db78e624c826d0c7a70d0135e62b993ae9aa3014c2134d4d9a8e1a1c0c94215842a07325d7c40f0ad91d363678bae8e8f1d1c3a64d4781ea03b40fb4d4583d626b497b4d3b8dc207f2648c05f04c12e8e00c8ba29587324421c8ac29a73014c2114d358f4a135236bc65b0542009c1ec87ad0dae07f2699cb3913822f8a698c40f04c1221e27188869a2b221c27293e09a1b0d646364d0b8e5616f25d1c00f174533ae97d86e30b79336e08d93ae8e9b1d340fe4cd389c613949324cb189c24552212c7c1084932a665490a3085e45ba654c439085a4272370c6e50dc216f2651c9a903ed326631981fc990f16c43744b6f96de10dc21590d698f30f644d4899698df27cc3ab4c6d83d607e44d6817683db07b40ff810098d7025c06941cb8426072a633c7790f161a0262cd0fb087210b48734b7b82ba05a40fb401f803e2dea629cc992229143e5d3877b0a1d287650e95a897fb17c4aed4bb198f61e9c4f38680975b07742ac4ba9847a070c0fb89ab0ad92e9e3618ba58f4a1d4a5d1c01b13ed2e7e0f981eb039d2e360df81b703ed2e0e5898b090d5e2c525bdd26b0872435a5bbc213107d2dae1ec82b70bd22daa5b8c2ef0b792dbe934842f21b12dae30a86d706bd1eae3d595d096b713e42114b578b8a37ea5a9c16f02be1a1a3d8c3451dc50fbe83d83ef0f6218525a5c16102e207da5a4ca4514392cf62078262963727d40fb4aeb822a00aa56ec3d505ce1a1c0154ad580f6084c4fa81ce956b0bb41af4529940214a254dc7730f061a1253ec6271c5d29d62d4829086f70a641bd829e94e717342e891849063564cb0244c1807220c2114d1ed238e47e411485e123f613048fa41ad8c4e06b246ed33f276e179430d42a58036007400c860705491a369db861b0bca34122cec0bd0bb90e161c282908a1b141c30e43a187aa0e840fe44c1a3de47cc2e486270a1a1a3446e859d110a22842604a718752522a534c18d031200aa533c6592cb9249e023815902ca1a1c49380b7035e0162532cb2b1a1a30fa52dcc39141d28e624f9306829f053c0914a19891e0fca508c1eb295527c61eb814b03ed27863d68613285926fe2f392fe936b0f640a682130d3e20fc0bb807f13e926b609a813d125d265e10d80c503ed1cb698790d484cb1134396826508f926261a38460924f00543438047139202da46dc1fd00a6352a2eec56b079e17720f7c54703dd235e2e9928280c7018c02f81f6915710e463a4073809e10cc0188072902f139446b8817004921f62f6887d1b85221e44384d709c245f2443cadd2301219604d81f6905b1c741cb8a2290270d144f047ff88aa114c319852c8d331b243fe86970d3219ec33e81fc8ffb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47465e80b30446128408086552b2a2074a8d80c3046626f409085310abd047604080f7280e047407580b30f16567c2d38161125a157a08ec0f7280e1fdc06093f31c7d03de09f811d279a04fc08e832f027e047407b94b70a1103de0d2867d0cf603dc09f83d70296351c24f94750a4a1422316ce3d17f5069609f814b023a06943418a9b29320cd42f481750c59263633d867d04fd144e697854516e90de663d89c9039503de09f80f7023a0cbe44795ea854b3864117832c81ef04740d2813f07ae03dc81790e5054a167c793898c854b37cc30d40f7834a04fc15280ef01ee51c44f8832f06970a641bd8f4a865f0694152813f01ee03bc1eb807d0cf60474a32940b050e27dc9fa81110baa0d02152c1a5027e54bc08e8a9b066a0f5c2f4895f1e4d047609f83d704660d2c36e89d906f202cc05880ad01da03d44d581f7023a26f419787ad0cf60a940fe437993b20d2c09f86dd07ae0cbc3d68233140e19ec30681fd08b216f431a82988697276409f814b07ae0de41198995027e052c1eb89d91a8e04744de80b301e627bc447834b04360694b7892f714ae0be4033895d1e9a007c289499593de223c4ec813f029606941eb8299132a275c2d4902f1e4e295a4f7c9d9093e069409f867b0cfa51c44f7468da7ea1a324f7c14b07ae27bc1bcc3771a8e0de41bf829693df052c1eb89951a8e04741a38e74932b086c14c89d7293632dc4ca49d7846603bc79e892d0136275c68849d984661c4c171813e86ef0a641bb829e92b3191414c45b784ae4c121d1d63b13dd069609f834f147e06941d186131cf90e8e1a780810436052c0bb8a3f074609444de8509022a4c521d1c34f1b8a14220d2c13f147e086c04080f901820d3c0a589d8827f04fc0e983a30c12256405680b104360204b2985b7034a31e451d80ed175209b251dc959016202b40e9813f0102594c1d185b7034a31e410d81ed1bbd25ee928842f219d256609f81d31bb92306948842f21f10e8e09f81d304ee020409fc1d3027e23041e196f118f60e8ca0589590b5a25ea1d1c13f03a62304b7883e728e20f0c63d82ed11ee0e8c05680b101e626a473196890a1213dc22f893c9473309c5e98bf0918304fc51d88c1027d26760ef899187862e9a4acc0b30f4e0f64a329509289e502c14980f5284a17a499b93f5003617540d58d4c87475a8c09f438f87860a6a1c6cc7b16e20e3209fc3a3027e2562101c11d03ed04fe1d1813f0c1a181c3d680b303a641544ce89910cf61c141c78c7b040625745998c150ac23adc7f6438f827e1c141d189910cf626743d68a390c1a181c05081d30cd20354149850519ee3054599838f004d2cce0fe80ed01ea02c405680b3040628044d489eb022235324c8c99d074602b40e9821b2852284406189911bb52a2e7738c0528c22fb24bfc97f15150e8e0e983a3176a25ea558cd3318350e8e14f83a303a6415464e899d827e16b4a0587ad147226721d1c3a3027d27b660a908117dd26765fd85051cf10e8e0e99055053216b4a058bfb07220e8caa383a92c090e8e60a8c0d28b22fba09fc3a3027e2566059895887470e8c63d81d31cf904fe09f81d3133a0ea414a8c7b05164394a4d89d98186398a4d1cb3718160e645f6499d827e074c1d48c7b052a0a2c4ec82e7026a0c1a1d1c3a9027f04fc05983a2932b0304148497ba1ca25ea4bfd68f1e9125ee10d949b1ba205da4aecab116650e8e1d18958827f0e8c09f895983a641542fdcc9d1d3d04fe1e08c7b027e27b4b2443a383a60e8c05980a10d0611fc73e895d13463adc4bf8b2112b10e8e5da8e7c871f262c4bd89950bf626720e9c1d3074612841f342ef998634620e9ce1701620e8c250822327e61ecc5ea81d32d4a2cd40ba86092a360404a03881d0caa0e3c118897314aa0bbc4e841d387462f543d993f30446567c2508e17016202cc5a2871502ea546c66f81010a060ea483480c30b4e157c7358add03a625cc7324bd58746567c29982230942385c05980a117aa2cd438a81750c1207b461c94072b06283c6b08cf5170a3accb2b8d0e97ab55fc1d193f31c2e02b45a2871528e20a4414b8e1707462d1438a85030bee02cc19b8391167230645f782092d623cdc3668bd4968b0e8c59ac4a10d0501d603a855e95632ac41cc839317d52cce5a28b3316693d36545801f1ab9385e1d184a102ea03f21d1c35907463052703c759035615621d1c359074533de0e1810b1c2e174c11c8c37100a382470388252bfd315ea8280192cd92dc61468b7107152d562d886351cd607f2538c39319ed297e2a08d2e874715d41d187a714e202cc05680b114be31ecb788df5075a2d54a058c7927ea50942ea801b0356064a5aacdf528e215d41d6893c8c57315c3158b549beb31ec0ef870d27ad29c614f8a5f87860e8a460c3c30d865bc40ef93d68a2733d46ab8d0f1ac21f1c6b143a38a2602cc1d19385066e2302289c29f074729c405080b3074611fc0768391066e4a3c17f800d0eee42040bc8eb715be2cd21d1c3a314e20d742d381750436144ca38935b016615d4389881d10c2297c1c88337251e37d2538c17504360e8c1ae9471293632dc0608a709e97026c1484f4999ca2dd41cb8d2e874726441d14f458f7a0c3275bc5751e8923062ba8e9e8747319c34181630746351c0bc85750166) (ReplayFast.packedGroup 6 0x574c08c8c65043e2e9a228c33514224c14489826d0cfa428c2f285e709720c1cb61867b0cfa01d4334873116fe087c24d858102321d6ca0d8451200259046344731aba61cc435350a39a820c3a84ec50309361082849c21f252942364d98752a10f13dc23e410980a607dc08480cb005541e602981f7012e00aa6edc16916f6042402980cb1bb541d665f8d0f067235824cac7a7132a1a12839c7a718dd28b61e08a2ca0cf26a4034506582764192520c6e1267d0cd62fb8a4100ea419c09d949502d2057419a50678bee419c520c26d2d8601d454d933f1481419e03a801520ca38a43e1826d15364cfc8a688471dcf3a446a04c0997da30245e78c0b166e1d345ff4ca197da268c7738ff7194128b609d8a2c8c2f19a44c78be31836306460a86171671346e03a86690f5e12848d790b11a3643ba832c0b5015e41864d493b890cb025c4324f8f88763e3a82bc641265e1f5282ac42b086e42aa827d15f235604c49364ddf884e354400c819288a30f54ac984508597108421185a905951406280842286a332546ef4037806e0d42553c6af154d41362688c6494830a7c5528c1917de29045e84c6f80ea0054637504b80ea5902824c9f3266514862798520a08f2bdc68782c318e12d5e21c8b56a08b1eb403a903fab8a1a0281ec46903ed40ee97a8f67019e109a7eac3811fa940de6ec8556a06747e485a91fb23c200d434780230aba47d2634d1fb23e6136c6344cd399324d520aac15519a5407e17483a90611407621590e89c4f389c7fd50178c52588a794d10f087242426f1c08f1bc522ae85d9197115648726efd1c723ee463c1fb85df1e512ab604f8dde95530714a4a4aa195422aa4b188aac99a7033c82b4c69a16a47e463491ee9963334c65891589c2718a4709500f8132115a806d31908053deeaae8e6521252ef62b0852c976f2fc425d8c228a6f151429b48eb85860ce45db424180ea19a47fb8bbd179e42d48e391f704823dec01a804d11d6180a6f2cc0f182a2fbca288b388a7330545f78b39182614e46f250078d0e02da5c8cb911a460e4c67c50038ae61332800c57119b9298e32d8a62851f0a3c05b4ff5a8e24fbc17c82971fea0a7a7fec28d0b793fee18495c9061d3fdeb218aa29feb0a4c845962697ef04dc2064bc987820a5a31ccbf705862f22147c095051e18e27f8c65b14093f8e85b87ae9fb31abc4eb4fd58c6a1cca790c40f1e413eaea3a8faa9fa338e48454fcf88722b427e6c04d073d3f2e2f3847c9f8f01d42524fbb8bce35427dbc47b1f6b033ca434fb3897216f27d5cdc508423d042f783329f27199406882c09f1f53742de4f8583fa1f043744f7d8032064c0314f7b8b8a172c9334f7782320bc27b9c19300a53dbe1bf81928b4f169ca0a4f6980c6521a7b3c9db08e9340e6b18d0f07322e125cecd031a5e0e4c5ce4f61aade30ba7a4cf49084d35be6898d6f07322e227aeccff1a560e546d54f5b95d2122c6904f4daaea19fa7a4c7d90f813cf64908478838307040dc81f68cbb11dc987865d18413cde34485309a2b1d1425c41bd837a06d40fb42038056046608c8202910f221c68a47178f0e1de438b445199321142793c4d7227d0af615e90469e1f2fec60b8f0b8bfe3062615cc2b24553bde22b8c998c5e3262759cbfb182e123460a4e7599ce14544b04e458a2a133a677c03f007643fa567ccef159d38fe73395f30cc2187a70cd53f1075296e52d8bf497d317fc5f44e17a5da391427192b09be711947ae90229a770f5c69d4ddfac1e2f526eed3592ab53746a9981fc867b139419e4d1186fe33deb1c82f084af0a2412b4ce38786143a661c6dd135532f65f18bef072a306a63ccc0b17c230144168b368c3316a42d0861898730ed414f4beb830a3d2a5f2c4a308fa2f564908dd92c092f4e568919e959f2b3c6ae4ba7974e2fc48408c22978316d41f98b72974f2f945f8839518512dc65f88c2907322cea5a2c39919c52cd689384dd23952cce89a84dd23e525de37f8976851708c409095d3051600aa537ca6f16812ac6568919094c7554c4ea4a5b8bfe2fda52bd1e32442205c89e42bdab6a016cad980c50579095e12b85bc9477223c1d143a18f5a0e82086c35b021927e663d89f88d3f084c34f408d8856023240bc03f102d1be63ce86f893431e644d04a05ab5a28124e9c6ff13a5280e2d08a02942b120c93049cf8dfe273a4dbc6ff136d1e463cc8790940f082c9d642658cba09924cbc3d9132d26260a589888d4b1e6c9f243838d4a0e0a37fc6ff0029103e11e840e93df17c40fe49e784264d5a0ecc4df03b10c961ec832490f721ec77b4445858611124ecc48d1e15275e1cb92d2939b0e5ca3649abac7627324cacc7b13cd1fde083918c8b4f11e46e144a19f1e305224fcd2d1a5e1abc691438d83120e321f3d5d3051a57ea19ad6750d0e1de4342432f97e22a9c1618bc084473c3c8f841d3984630a44c38b3a834b010c09f80b681d30c2c074830e827f004453140f79562305203ac0f709420f9c07b84a100ea1a0a08ec9611aad01d607b850701ee4fccacf84a104461ecca03881d0f16178c32a811d197a0404aca80b3018604fc0548a5b142a26f403a8a54827f03dc250811d027e501c65e93f30446040406180ad0162337c2f18a9b286a169c19a81d313bd04fe07b959f280e)) (q (ReplayFast.packedGroup 6 0x153c3b24e99938e4be2644d55304aa1e0c1d14ad7858e2b5a206c23d03861032315c7730c552eae5388c8496f3083cadc4b6596ca2eac19c8b78902332244084e978296279637089e48f173d6c69541ff83fe1e2c97a4e93a5ea11dc33084268a23144490c4e79962a34bc1648daa8f2b19d495c8794986711e46e18c329cdf0ad412d4e65849a2752159c2b308f9389e57b8d0f0592357a706cf17033a3a4a702ca2908f537866e9913d09ba48626edcf3f2335374e79f9196996b0a1c65a4dd1a28648cc32891e69b834e649ca4dbf813641e22c6c0151c52163269ece09085e3e1a69cd211085e431268fce111a7130d661a8d289a372fe47714d15a53210b493c4a979e7e44720abc157152d2fe6a258bf8819b4d0c06680d1084533e684b922a97f32fe4a3a859f26e133ce076956a99d3419c0154cbbabde581265ac92f05713286105857e992f2fe46e14c95970a355c29e8d5a8f97036c3e54c8fabb22fea634c581110d31962c18dd0988f512c49092b8980f138c816437990560de42b042e98462276cb3c82e90565080e11e81c304620ad4126828704052fde05780b500552fb611e81c317ed1ec63d88dc295472a8c5f682c9180d30d663f82c51b45085610a80c710a130ce23b8475019e311a618cad123412fe6a259475136e43c415c4be195a2465a5a2cad12335294e4e8949a9387294c4e18b4506ca0e5c52947959b86096c659805f08f91e463c887950f3e374a333c66703f928a60658a2897bf017c23d4bc39d324b0c6af43b38eea0eca3adc1190eb51aa63b986a88dc7106c3714bb9984240f24b6c96d17be3ba428c86ec974f05b40e54667881e199a5bec5d12bda08e24cec725271118ce319899c954315cc9da4a8ba1b610e493a4a83986a30ca538cb390a8e306a4e1ca711a3d26768dc91be93074ac426d92a89227364c691839519f10e1e73286a707120e1c35194388fcb4a7426d92a48f0f061c295469f98460fcc5f84655823e2df2319c4e109ae46ea315c77b0f061e1c67545fb9a0639ba29bc2550a6d15e61708ec10ef60e222adcd29196a2e5a29bc14b0d3e4ee21e4c63326b50e864e493b8866b403431f41b183624f2a120cc8f21f903de19a80f700ea005473e40f7866a01d400a899d066a184c2838241053209e49db96c3079211fc3828075002a19ec1d0845101ed12866028be11816270459b43c9853e0e4428385050f5a01d4983933b094239e47fb8e8884830cd403a8015133a028419a86130a0e1414b6182410dd601d400a855b07b2070c037810b07920aac403883d033238342178faf08a214da2adc3350e0a17ec33d87ad03fa0cd43038075002a183450086130e0a17ec33d83a108fe028438585070a0a5b0c9db84511c4e257429b855b1c0a0f2432a89c30e62520c4ae8075192e2a0c2bc88cf13061fb45d382c30c561f945e14655865e2ee461145fb866a184c38585070a0a5b0c30687ad00ea00543429307267619544dc83c9203e589c68d43c9802a11446504275940214c2120c3c904ea5b0c12083c987920cd430985072d860a7c1c88075002a11441e18aa1220a27b2120c3350f5a09021e4c3350f5a5b0c13683c9048350b419a87ad276e1a0412086591d2e00da1e4c3350e165acc19a826d0a0e5b0c1e483c31d3d0f261e480750c2d0f2619a826d0e16141c28296c307920f0c185904d02810f2619a86130c0e428a19ac075002a114419a43519af2221a19ac3350cd20d442fd83c904ea5b0c5458bf90786244a5fcc73518a64cd432088f310162fe25ebc6830f4e01d45eb4a8b866a17ec34187a715152fe6a0e90a897bf07cc0ff8ee897af5bac2524a8b80ea5bacad243c98bf61e9c19a8075002a2a2cb618275195a371499f86e50d060f0c1e494f9211a1604a9a4913a9f2244a545c33504ea0cd42fd96c30f4e223ca16933f048117ee19a96c304ea2f5c64e8a8b066a2f5c13a96c300ea32545ac80370bf6140c24d84232af6003c00d8a052c812f5e447933e95170cd413a8bfa9347268c5454b43954a123c60a4b219e92006400d8f72953f2fbc60a8c1b1672303c1cc940c95072a0c5908a9e8d6b3adc35a8da686a30cd45a183510f4e0cd403a8015135e1a021a8d6c3066a09d41a8888f12274cfc64e4351866a244c50896c304ea01d41a88683260a41747fb80371d3e140c3d9849b0add0d4619a866906a12f1669e8cd5067237025dccabf19e633a45908b78968701d4a4a808f0122319c5bd4a2d8f36416c3cd86f4887710ec7fe8f8e941b54fca1746399a2a350229bc0750d6656f219ac075002a0cd4228d06514590cd619a826d2d86114409a813d1fe23fd45dc839107860ea418282f9181218e42f385368c7301d4b208c9d165d14de84e914d2b82186ca3896c308fe01d400a86690a6e1c643c087331bb605e47a58527053202840e98b43154231a431c8bc5141a42045fc4b43968637845eb45378a1213dc33d867d00ea07f44c68bdf0a5a14dc19789c31b7e41da29bc47f206630c47cd853717ad2f7e2ad82d10a612ee62288075053e185eabe949488a309b422893ef267e0b8494a88dd0ef6087c2ea8cbb0c2d2e9e5dc8a9e930719a44c18bde88a3114413696c319391cc685f842f2415114619a891304da5b0c33d867d08fe11441e183a920020c2c4898a110eb6) (q (ReplayFast.packedGroup 6 0x265c03a80810c3a05b40ba8337043600344ad81f71c22351c07c8c7b052e274432282e90a06347c71e831d27222e0218ec0750c3a03547878c2485d304142848acf01f6156452e92a50de645d207dc4c703b903e61aa80c102c6050410d816d014200346a38075010218740ba80f90a06347c71e83c3068e302207cc0c10282058c6a3821b1c22265c03a80810c3a05b456782e9243a45dc95384e518ed030610d81751772140c07d80f901fa162403a88510182058c0a0899701020cdc14f829906fa1d445fd83550c8a09e403a861d01aa0c745f48a7118ee2cda18ec391075229ba174c391066e020403a835505d2278c6178b8085df18a480642e9981e3a0c5a08a5b158e2f9a0a0c1f3043607d40a08119046601d4040861d02da05d406a82ef196e26f402583471426574c1748c0e85df07cc10d81f5028204641a382f319860a5a0a0c08102da05d4177951b093a0d5403a861d066e0c341e1882b063a385c0a0431d80ea3c3a177c075010218740f9831d02ea0bbc9b9858102da303c7878e1685df01d404081f3063a140c0b681752a361604aeb8f1b05dd0c760ba821b00ea4ba2177c61d1e1e385c84e42e992b62e24564408185d2030c06081f901020d64b298e6285d3020410d8075293650a405080ad016211fc1f685f710f60d642d982ef0a0a141c47a870b0e0a1c44305861104da04d44ef8813047a38e412681c314962ad40bc882b05d20e0c268830907221a4c18e8eb714be13246ba431d80ea0c745a24693810201d43498eb7186a3bf2349c0750e6230d456f866796ea2e641628b4e85d308f40e1807509463df466983a919e60a5c1748308870714a45008d530efd0bbe040949b016201d41f6887b015a0d642d985f72852086c06a950f1d525604136813513be08f42f48bf50096093412881c30ada18542df85d505de140c24e85890b0239ac66d86670c660e0c1848391163230147fe42ef81020d6403a821b293602c4a1483ed10f602b42d9826d13be0934128823d038617a42b6813517ea3aa44d4850909460bbc2ac94f3160a1972177c3ed00ea02041ac821b293602c4a14887b015a16cc13685e90c2a17542df89df049a094411e81c30ada05e4025813517ea5604a8785f708fe028406a86930fde50e432a8ffb19e60e441e180a905de2e2c75b8ade8fdf2dfc31993df1ade2c62349c3ed00ea02041ac821b293602c4a14887b015a16cc13685e90c2a17544ef824d04a208f40e1856d026a2fd4ac0950f0d2650e432a8ffb19e60f0c0548731165e26c475b8a5f06722d9a349c3ed00ea02041ac821b293602c443d80ad0b6609b42f486150baa16fc4ef824d04a208f40e1856d02f2012c09a8bf52b02049405080d516fe18cc9ef8c8512f62f143498c1e8df717fc37d45f1810201f410d822f0be203144e88a7b2b665a847c945f1810256d41178079125a1fbc13086750b5617c466084fe8fdf0204ada822f04364c54616811917521fba66ad15109ba4962660c21b125a3bd2616cfef2629309e1fb8c25a18248348ce8a2f009e4baa60fcbc516ca335c246930898171d243a1827e9713388c62046338c66204258ccd1319822e2458c8d6c980b331c6c883391a4518ce7118632966f307c6138c25142a30724c3cc051816261c59b4bf5845e019c0154b6799c233542a38b66968330b45fa940d168133b66068bd119da304284ecd571afa363c6c48a151b21426604e8454a12f08f40e19295279615b283cc70b0c39419e2938456a0cb37149db8508a0b71c94a5a4b8b97162afc5b9462b8c5613fa82ac3c113f141360668c469b830cc46e08f92a07b0a4c18350338ef2548280fd14308724262806c5c90c864c649864ffd9e7e437a71fd5f31c7e16a42d78ed49fef0b8c7c9c32d066217c4a1a4f6f9e3618745958bfa9aeb3ff46ba4f619e1e47da77ecb971b4634a47fb8c7e858338e41608f932af529de08f8a76977301d45dc80fc94ef02742918a7697e70f5c4f8811917e537263c282f3039e06041a382f0985f420452d4bf381363dba5f4d119237a4abc6e4929897cf30bc5f98c2d1dfa2ade2ff8ab6977359ec07c4a8387e63d82537ca5b14de2a0c104891910aa21045f394c917d1197670880c70cba2ee423e4ffd971631cc68c8ff78c9e2c7a40bd23523d2205c8a24ff583f2048c5144faf851a0a5a7c7c24b2a7d297e6918a5f1a513e1e35781968fff1ffc2954c9189c2135c91442bba89a324415d4f7b8ae63e126a4cd4926253dce6948b0f058631fa6a4d33d1a9136d62b285690ad636d2788c1f91e2137063c192f89967103c131438d80420e341484087810e370405341679d2257a413a415b82ce011c0ad813b200d27be12e8cb30fb227ba7adc2b518d5260e95689829e5b568c1874cfb872e33ea302d27f21d646dc30292a29cdf41548d7458d8d661632688c6451ef5330e04d8d1086930d24661479180be39ba371c6610dc51a4e2ba8790874f0e9c3494ef18b5e3cb2501c6ff14052bae1198aea9493005403a8a48944f005403a8a26831b08bc0c649a5801e26926a6c0f51a992dae1178b6a96ab18c45aa4ba984363bc256ec23315b9292e1178ba88d33175434c4a2f94962eca510c095145d1d763ae8a209d3b1e9474e4b57806a2d5a79ec19f23f93c5e79e8f929dd301aca7e47658f52) (ReplayFast.packedGroup 6 0x160435c8558803b007409d807903ea007403e80b3039501f61e0801c80f30074062807901d602ac63d81b5169501e6062816b018a01e410d801d00fa4152062c0c5003a02cc07e40c5818a02cc00e40c7ac0e40da062c0c5018d03e63ba877d0ea5031e00e8075201240bc10a40c5803a04cc09c801d01662ed452940c383e65a5ca5d40c18e4e02b63d4875281031f04213404b98f6376453a8274803b00740258d7103d9012e00e80c10102086c03a80ad0a0a141c02580c50dfe4e3406681010e26556c0b587010232046c56780c30579012e0568507010201d475980ad11ea141c0408075009502b600e80c10102086c05680c50dfe4e34080871302c205ac08c903d018a04046e082bc81870a4c0a0904e815b062405880750102187400e80c1043602b403c816102d603ac0fb80c327aa140c71f80c7181e32745798b8113162ccc49686ec818f086c1888f93062e046438940c3810201d475980c12b0203040568161003a14242f890650a3d02b603a80810c3a007410d80ad0a06546c66f8d1f0c5902b60c480b1015a01d4040801d0182086c2848af5029a040406180c715d62b3c7c9958100ea187407c8cad1cc643d471e40f98c3a03e45ac8b80831301d4040861d003a03040c493d50a0603f40b0969b176a1c4c0e98c9d04363fda0e9cf0317f5062603a8081003a030410d8509029a074c0b5895f1c222b3c0c495811edd074e00e80fc831310a473384f1227a486426e8c0e82830e4418340f98c3a3a0c07c925a803b020403a847f0312141c47a801d07b2012e78d82e8803b01d40c485070946007407781610a0a012c37f892d2099012e03a81890a0e128c00e81610436384407780f300fa01e4040804b0c322ed47708f4b0531012e03a81890a0e00740b0821b01de03cc0b5807d00f223d428286eb018202045da8ee1125a1bb42ac8a5d00962fec384807519c62c8478d85ba8097221c63b8cef245648bc8a092230b8a076200ec18911ea141c282847f0182020410d807509462ee406380a1015a02c41c1815d003a0504025811116f64f349db89710692064c26882f91c72095413296288283128c37583d903ea01bc5fd8141096a1c2c9da81d30ab207742328f1b1a79074e0e1878103ea14b452e8fd71f7a414483b8313106505061ec83ec803b16bc00e887b12ee109c264404b80ea062428384a3018e0204060847f11ea086c5dc80ad01620e0c5bd815d0a0a012ca2580cd0cca413495c827905260a24142865d0a4e40a43bf895d003e1282025c21b0312141c5dc80750946031c04080c108fe23d405680b1070604444de804b16f605e40ae80a10a0a03545fd8385096a186438587050e2223dc21f8cdb0b7a5a242df846b0efe03ec0a082970c6640a41c881d2870b0e146718560870b338c1c28a711e3633e21c2cb7103a50e0e03a93fb13d616bc63d887b12ee4bfc1c88bb31d110626060808103120e0c0778385093a2fec2818e6707ae052c188821b00ea0c5c49686ed0c3a3c3c6078c11181a304c20584b125110e161c180ef0312052c1eb80c10102086c2849065262a08bc4968c2d17e621f21c1c189010203041c293d5093a3eac18880750c3a0c5c1d9838317f50ece10d814b196e02b4731825527fd0e16060821b03124a540a583d700ea020430e84a30a122ee483280c71c224c5405080ad016204440bc82e105f20bf4ac08d4d17ea0b6c291851919e60ecc4ae801f130d06260408bfb0b66160424e850301824f541c280ef02c211fc040807503120f6437f892d193a18747878b39181e304c29e92628b670304ac08081070a05840778075094616cc1ec86ff289654fc496869392421e522d9c47f0a3f01d40408c9d1e3637921c2c08117f60e1428180c127aa01d4040861d0a3e033464e80368a3f02041c28503093a11fc0c4438581022fec060821b00ea128c5dc95810a120534040861d070a0f644cb944b2a7e19941498289050a19d43ca865d003e19544ae94f916fd0e1603a8081070a31ec4bb83a913310fb678d8e58870b086c5dc80ad018214240a680750946020430e8e63083a0e0e78d8bb2863b17dc671409d88ce027213fc47d013b0274833827e85d339dc54f8d170e4e26420c4cced177d03061ae80c08283147c2ac40fb813609fc31a83848183058c0ba83370102086c03a861d06aa030408081ed26ba546c0638c49070631ec14b87130c8a03ec2818d1f1c7a2e0418e40fb8a122b3c07d855914ba3c6c90d40c180ea0304040861d02c605b40ba82e9014200346a38383052e0624281849d0b1216040a083ed17f60a5c24e864501420034624801f215e32a401e8239101220143f388ef0b66284c4ae803d18b2007c39a83691a9a0414093819f1fce34522d9c0751e350fb603a80810c3a05d419b80d51e1e309a0a0c0cd0842050474841898102030417480b100ea0e0c14b8c7b02c605b4050800d1a8e11fc30e8175066e1424251834705ee0fb42d981890f2a354c4908bd50d6e148c28e8b7f29f2268c4bf801e831301d42518c7b01da02b4a9f815517ca26f40c495048b6701d433a953f1e350fb6284808100ea18740b68175066e0fb4264cbb317f50fb6278841d0d121a7c75e855920590e0e18080c085d3593406041418eae18d43938f4a81f32a0c52d40c1818202c405081630282)))) (q (q (ReplayFast.packedGroup 6 0x9c569923e804f009c8f540718bce045cae084f1099e168c39487af08d60802013d1a3004e20041554027804e48f416691a3248e173403891cf102a203444d8dd5247657dc23291d7008218a47c582812226001c005936b073e142c165859909d2130c2789240804f468c15580df22260b34013924700e2473c8d18fc9100220244028815101a21ac477822b1baa34fc8eb923b248a024c2f384c10c864eac193842124860d2492096711349190e92391a3100a23bc4008f3f0b9a4c8c33486270c8621bc22d84430a760074b0192428983024c383889720c610a423689e681bf491c8d185cd00725074400880901be2012166d1a3248e17341669113283a202440287d311de1bbc91e8a7d09811bbe03891cf0546475c55683a9197517b62e687f505550b3603891cf0546475c15091a3248e1734155880511de17b486380f305262ab491e93230cd20b1c16645ed8dde48ec21785ec8ddf468c03891cf0556201447782a323ae491c2e695f7247a4c8c1638c36859b12b49898293272101c6038924523d60b343369246859b491c8d18071248a171c1558805100623bc3df93231fca48f491d8ad100e2491421a9531247d000640487cd000101c68f582cd22261bbc86380d92346174c15588090f9a1f4c4358823106648fc038923b00ce0e0a038c04f085e01c2419c4372bc1208e88991a3098248f2377c2cd222647ac8d18fc904d2213402d801d0b5a10a4411923b0ba608ec404886b0bda10ac0418275141248fc022865b0cfa491c0ba9397262a35e45b042cd8dde0b342f6cad123450b36166842f247620cc1338dc314f617b414992f8906710bc91d80670bd2109c16693150526346a166c2cd06191bbe863840d84d2016c1b5c04301050b3692391a30b9a01041668239100a23bc18482671a86521c334807500364c8c20684eb24790b36166826706110b361b582a1234601042e6923923d608e4402861d104a19a403a82cd07ba1bbc91b4823a79a16b23f7c7d326551f7628a8920866b10e433685c116ae165c19a46ef97da0bfc30b46bb80c6509235cc5d50e160dd466e4677858631f2308c9c72a09182e07c8da0894b4ae4aac84a887fb0ad414b40e387fa038ca5f445d98f61e943058611211910fe015825105e1038e38596a301c659bc75485d5078e31ec050843f038a00341ba443f81c602bc05a85d50c2a0ff41e3845d04d6084c18193c5087e073a22ec0e30baa18542f483fd04da0f1c63d80e307fa117405a8ad488bb175430a85e9015e1ae413643fd81c641e41fe443da43e44f4909803f1fe510ee3b9965e87fb24241e38759038a038c30e8715061d0dd63a487430ae23eca116c3d706063bac07b40e380ea03ec07184a5078e2652093c81d27ad038e1e3829f0cee1aec29986590f4e1bbca7685f7078e31ec07d8735032a028405a80af036e06fc00687ef27ae12e40fe822d0baa15c421d86cb08ba186c5c68a5501a228a414b847f04f2053c3738baf09e613a4514810501a202e4355845b00ea19a47fa82d305ee03dc035882320ea30144198b35024e21e443f88410fba038c56d83751619049e21e80550bc20ff420c887710e61fa447781270c824512419cf731066248c94983e11a5920ce5898ae907be28b2411c823208e3dcc4198b1323a22ba2419c9231d0e1e8c6964823966638720a7c6e9099a053a3f7c6770d76028400681bf036e02bc32c83c718f61c9c39195330fde07dc23e88231f751fbe06896288d832c242478d8c8d7719643d386ef078e31ec3ac8757142e17544d98a210bce2e7c23e46778f4e01d41e38c7b0d821aec819875718de077c14f80b5037606bc29a86768d830f1c3ac81c5053d1aee0e289088cef17549fa830301ed10fe0f98181087d03ee3d4867700ea005407d87ef0e161b0435d89fe8aab51d407b40fba90a20cc09d858b0f5215541e38ef3039e53e407d8296906719dc03a8015290a04ec2c587a90aaa0f1c50b80b5285a073c3ac8c6f0baa35048a685e90302294233bc13b0aaa19dc50b42c185824ae233bd4850cee127400a813b0b161ea42aa87ef0dde0f1c77980b5039e1d5c51081f313ea11f420f86c7136519dea4284a70aaa04ec33b4811808603cc29a47fd918a101a3f7c55526a51f5e64888b68f5728a45bd475180723cba389c03900664242229d36b08a60732380ca2907461e0c985847c8d7301ec4e4469f8baa07f44f98eac8cbb00743af463389364c1a251cfc709450d8e1b180168c5b0b2455b89528c3315e48458279047a0ab22f8c34f0b7f092c4b4894f1a8a16ce03f892e8a4f1e9c2fb86090c1e1ee484686cb0d5628b2231c0bd2776118c3eb451f95a2469a27ac2c512022612264cf3f231d12d62ea87fc89433cfc8d0448b877a1eaa1f6c3c317610ece03a9554870b00640088083803a020a1c1c5e728f10d2626b88d6864f16047e38850862f1c2c34c42e99dc62f7c13142bd9abe2bdc2458d5482bf010c1ac816f02be020c8508535200e015ca7142758026006c04140d380ae034a10dcb4f151e0b0c5ba421583e63fd20f6c8110872260a0eccbf509f236fa0e9c6750f2a148427f4189a18a10e4919414183fa0c9c59e4101973212345cb40fd9ac2358c3578c3081d716a441d40c58b02339a059c4f519b502ae22c8fd503f901f627981dc80f3) (q (ReplayFast.packedGroup 6 0x130229ecb13158a2ba43a68b148a4f3a8426e8f948a1f002c00644ed8d3602ca25dc15306590ebe1d792cb24c90ebe96584db24b90cd601a83348503002c023813b09810816493800b80160ebc0e1823d07ae0f641e9816d02d608b46fd85071c123e0430e8e531959002e00581c5040a0f0c2b0422d803a37ec54e4205814201bc11688ac80170284037822d021601040058fa71efe3e6c34780231f45002e050810b00de0ebc11681c307ae0f641e984bb00160bfc14084e1004e3f84189801d04090a061d783d907a600744ab400b8526070c1558801102a0104050806f045a41dc7de8f75054641bc17f86291fae0a04189800b011512ee11684bb075e3fb483b87790f021d541ec83d3003a055c39c906e89770f4c1ec83af0142042c3bc822d0f021d5400e8b2502ae150479f443f82d603da1d7c1c3047a05ac0b680f6845b0f641e983af003a10fc1168a9d06063e02116c16b075e1e043bc83d9045910fe0b583af003a0cdc09d830505fa070c11e83d907a610fc07b8a9c887f070c1ea83d707a63dfc7c1831317962f321d7c303038608f4ae1435fac1a0a42129c25314810a96b3785d50d3626e214ec213003a00541d7956327b202d44d440c78276141428381850426007400a83af2ac64f640e780c7016a13444d48785053a3444a5285570e4e20bc0698ba50e1e284214ec01d002a084c1d793d92ac602d44d48785030a073c28380c7019e2b7210ec0d1169506ae08c8f77087e0ca4343410d8d12134a070c63525fe0d7c50080ab0549029e05383591a2d029e053801d0e0d029e00b81ab0726007457485d12762029c5ce86ab1722087425d80e10ab6166414e86a5021a54243658769119a318cb2092c11a0903861c9801d15d2081c1c8850306d2343c6928d270d9a12c429e892b117622f445788a725c22a5427684e703c6066c217842b01c112ee10e80a7173a2e44355801703560e4c2e893b1072234dc25d850306d23494693853d125622ec48889a11a1d12ee00b81ab072617449d88d370f32029c5ce8b910d8e0074574839118f6156c2498ca10a8623349b28d171d2e15f4631824b1405087610e801703560e4c2e893b10fbe1b3c0538b9d17220e4414e83691a4e14f42dc831a853b2e44355801703560e4c2e893b10ab616649f685f70d05087600b81ab072617449d887df014e2e745c886ab072234dc68787990d9e007457485ff1bfe34a437a8369122a349c459821d063506ae0538b9d07220a749d887a50d8640a40d585070ab10a7667a8ce5053a34dc0538b9d0722143c3ef84bb1a2d143e14e8d37003a2b6c2488ce5067218b225dc3590dd6007456d84bb0a1e533c628450f892217fc16480bb27ce3ba440d44bb82960d6400e8c7b1d5227943638616853b029c5ce839118f61e9c6e7850f053a156c68b8c6f0b02295214ec391014e2e7425d93b1053a1fec00b8ce50412149c68b450f8722029c5d88b9c89770d74411850e853b0e440538b9d0622345c6e7801d18f60d645d886090c1e0a74b5182972afa16f41838e29051233da0cfc19f09751c1e1c880a7173a185e187829d8c2e5a8a00bc017003a2a3a00bcb7507962db40538b9d07221d944198d370f421d7c9d88707172e1ea43fa8369172a2e442b3871f10a21fec3ef88790e461d5c299801710f62e4c37381fd0c620a7243dc71f0ace58b243cc0a7173a0e443b288790d8e1d6400b829e90f32dd44198d370ebe4ec43838b970fea029c5ce839106d22e542b38b6d0e3e21443ef8c7b1d2e345a428c7a107960ce436795af12a51d7e419876501aa1d7a419c0a7173a0e445d880a7173a1e9c3b2839110661d5c00b96a29067029c5ce839118f627cc68b4765814e2e741c889950ec9208e63d8f088ecb2dd40538b9d072234dc1648d1710664ec43838b970fea208c3b286ab170a2b8c47c8503122226845c9476590462dd469b8391014e2e7468b883327621c1c5cb87f505922db43b28b950ace1c7c42885ff1709208e4118d3690a31e841e592f30d9a140c5c948338d860d6c22ec45d0a1d208e2488b848feb345c3278b4f0c9a2e3ca9f824b16c60ce44a988591222247c5c24707a762084468b8643003a0f7419c8a8f0fbe2e142ff8ae51d8a19345a78f8f171d1bbe7c78b4e8c8700744bc8a8e8a4f373c3d38c7b1762295423f85268ba3141c0538b9d0f4a1b0c1c88e068b330c742ad8d17021b029c5ce8b751b9e1e9c03a820b072231ec5d8810d14aa31bcb51957d276211fc55484cb0a4d15f66f7938f09d3028413c829c898755f4409431d803a12b218dc5031a49005e00e801706b22ce200bcb390636005c5a7826d21e62b3200bca8f16ea029c5ce847f01423f7c3ed88ff09862e6c00b8d37063a2612261c47f16ea02845478fdf25c2234c10685330f3a15f42c08b968637160411e8b75151e08340538b9d08fe0e4463d85330142156c3d1857d11a2234c46c883725c2217c7ef8b4f04962d8c18d8b9b002e12b218dca8f1c521acc367833912a60c6c5cc82d3135e271402389d4814f029cb488b74814f0e646ca4039a83a20243e9880110de00e43138089089251fc053850b1461130600e816902ba401a000c00128750d0621a8ba0859b1754b1b422b8c3a4fd407b40df8ba24df2013c0df004e431a06fc16b004e0d048634027a346) (ReplayFast.packedGroup 6 0x57023c0d08926ea3b5a265c581064e11ac26585090e161c24340865c8997160402684f1064e11ac27b882b175a11b400e84ad16ee1e0479888270e9e226407b830309962e9a44cc16b0996072a415cc0b1055224e3c18581064e11ac5bf440f8e861d24207487f89e21cea43ed1632a16458223bca2908ed21ee2788e450042224a43cc4e522d10cbe07f8ff1065d21467248ce6806700cc890803121591bc6839860f06ea1bc2124c5ab1d560982045c08b00120922426c0a100d611fc48147f58b0207243fa483393661d5a417c01b0026020a412c5cd19b1115604c8a2908a904ae0ca812a9047571c0048e229033154c35347fb8b0e1d242b047f58e9e1582223c44716d11a9636186a4810b17340424611846218423f5c5cb26451f7e2e28fe48f4b264c74b42c181a20b02365c7a90d9518ce3d98632856f0adc62b477981964d823b2c05f1eb5096e13085ab045e167c74c825a8ebf084400e8b788eab2f045c5418dab6a063239cc9db207514862908d788c731d2c31c47078bce3f8a378cc7b2119095e11882568d971c944aa46a586b60f0c22e468f803a411a337c60f07aa0ec44718c6f1f5e0dd2320c06b2bb118fe1a296e08c4b56a430fc61306b62d222e8c3c306d114ee1a28ebf060e5b846eb85a1127a5a72255c0e317ad1266251868288f301d42594475a2a609da1e4c01d15ed00ce019803d213d0e7e1cf879b0f3a34621cfcd770f4634720ffc66108ea179c20f841b02be0e7c97a820103d607cc30f81ff0b56141c5e183c90a6a09d402293af1bc10f2633084750bce05d42f9826e873f1eb47a64335866a1e843cb8daa866b34ac3c98d2e82bf057c33084750836142216fcd2b1b520ce466642d19df20c3a167c4911611057e33092f50196187c0ff84790b5203ac566815f124e03ec7488ebe8403198497a81eb08ea179c30f847904020b3ca619640859f179c167835515390b3e341957115390806330847506b217cc2f3826e814754fc2f9955a80db3d5c28a85b12a2e134c7b2811a8007000c24c404d88ca0c9a001c0032249009e02685cb0872085a001c003214a46140368edd014644048a3833515a2460c21791710bce009c8b984651aa60f241688200804f461400190a5004e028c8809147066a460c568842f22e2179c97f82ab100a23bc07680351dba3f9c39a82cf0b022e342b042cf859e4612051c02701aa000c85291850b962b447b8842f226645c40518624804f2b4401391730006429401a918500da10e4217918322e2179cb0182cfa302189c2e582391e7e2004402886f11de3f9c443853b09e2110c22d84208147461400180a2804f000c852806d15a210bcb1791708007000c8c19125059e44040139173012a37cc5409170804f0b3c88080f30086005403696192302449476e82df22e201740b881610d0e00ac255839f08da046c08c917d047e009a16fd12500062a048c142cfa24a46142e582cf230202148b982cf224a000c8c18ad11e7e10b4443917109e2119473342cf80da06b62c0831c81b3119481140a3a14a1fac8a34085811250740d686270ea214fca3f406d8ba242948a3863f2202036401791850cd24494539941d1002202440281030fa6209416782a12d6a3dc403680a30b361884899808505220d941bb82df004d18fe89285d1214a29cc0198239100a23bc8c280750cd23b74569932322f245cc5688439085e460c8b885e7070657dc97f80610d6606f414b46178f8a2c522e8c6170ba245c230bd1250006460c03a8edd0c7e440402184ab086a42848bc817502e2058413794750b4a3cfc2368617110d18fe31f8499893245e231fc669230a44946e586290c4e44cc312d5f722e5185e5c690068ba3449400191830cd216b602085c7119653947f24525812a0054021858d13522e3224cc49909572b448924499886e10d4852800323050e7e00e8003230612ac2818e67085a45c21a8cba30105000e892914700060d448bc842922e203762158ad080070d448bc8269228e44b415588010f762034001906322e210ac02a85e116be3a948b986452265000e8c2845b228e0aac40288ef1012226443585d300820d448bc8edd15a219bc9c9842b0bda190431f917122e6188431287e1112e221c27c839f22020a7c06e83910006288c24c439f88e62e343784351a30a05c40b0839f00f601fc8928269225a0aac404886b10022034135915906a2007400a8edd0a4a4404b0c8687230200ac1a4917d2b7e04848b88a7f004d14961a8801d073e4494134912d228e0aac400865d1d5205c40b0880910d6205476e80a1272e4e9489988650a4a140c70c84aa8a4b0e7c8928269225a0aac400880d04d6456444b850922e231a450584d10626009a1cfc3510cba18721a8c01d0cd219f433d91850c2e0e7c134884d081a16b413a9101224a3b7479f8dcb0c4218a4313913322e60ad45a58c210a4a0d421cfd1850cd2174433e867b228e461430b9171225a1a3c2e59125003a04fc2f08055228e01041cf82a1054644cc31b82910d4a05d48ac46a5866e4b92347c5e100aa19a476e826b0c12183c8929159055617b44009173101a282c75283132266009c22c93ce8c2f46143348dcd0ba344942f691728b73171c21c8aba8823567440c847d0ef610422ccc7b32dcd15f60f992cf1d25156e0058047038a))) (q (ReplayFast.packedGroup 6 0x86e60c816501520d5c3868d4f077a0d3424594250d6625ba108cb9b1a0236b452694d282cb306400e80a90e3623d43e840a9abae02a41c04159911e0eca054c0750cd229241a082d9015208441ac82b31a5e127c1e995d9103e09bc03d83d504360f5c0ac83a919ca20b42cc8d2882b3002c03d835905a20c3c102815902ca219414a43d786b2207c7488a91111e526440982fb2af90f5600583c1297e04ec10989f51d2214ec2b643d386820b64054866914920d64159860f07a60f04a5f813b2b450f4e2fb82d9042234b4691834100ea02a43348a4906b20acc24f8d2f15d2086c103854707a61dcc3d98f73105a4fac67286cf1d8232ba1e9c00b0422348c1a082d9015219a4524807506b20acc697821b0a8e183c304849f0d0a40041e995cb0cd24acc8df816b1ffe0e7444386212bf50f4e1088d2306820b640548669149201d41ac82b31a5e086c2a3868f093e09b41ea8f730ac220b44608ce519461422108c0750cd229241a082d901520d641598617042219dc58442b380ea1e9c1d98dcf07862ec4b51877b1bf255f433780e31c522aa4566830704da0cac178421180ea0b641a082111ee61664005834100ea0b6415986af04223dcc1ea807b0f661cd43ce8669149202a480094bf043608241cc85470e9a0f4c38e89d702f6091613c944504890f56005834105b202a43d9868509361cd403a868f06b219a452484512bb2140c10d90010f5e151c2c088c0842301d416c82b30d5e0d041ac879d0cd2292410894d70f8e234448886f907a601ec22895d9043617dc1cc8a230ec61bd21e9c3d3058631441418c3c87a72b6c56282838c7e0a0c77c43b380161e9c50e8680871b511ca6442d987020d0416c89fd0c490b6616c82c514920d04312838085b30d0463182d9070300746a44341a0963c6a18cc50709450b6603a83db05b2141c7b942d980ea15d4ad480511e650b2e005860900ea00543d384170de10ace4fd8b12854f119416542a3801613c446f424780a211f202cc05915b908b62c092d483f7581415940dd8a0e1b2206cc6592ab63eda001c1fb22ca000c8af911f086a2b42001d11f226e07ec8b280dd0006426c8b3866d0b5a0aac8ad88050be6036447787eb22b907ee001909b01ba016c00e8c7b04d204fc0ba8f7905a103768949167226e03748b2866d0bbe07ec8ad911f055617b4400880322ba205440687bf048e0d0489895f722bd07ee8b3866d085a015411687df0546239447491310f7623bc47387eb08b607ea06ec003213605d406e41fb8c8a457206ed1290006426c88f82ab100220340fd82a722b603749e482d881bb002c89b911f055620048ad80550bc2453c06e915f101a3a948988a0b0626452400e85a9053e589c1c084b90cfa162425642d9853e44dc8a78055223e0aac400880d0bc23a948988a0b0626452418882d907ce21f216cd137229e03748af82ab100220345058313229201542f08ea522620b6483d81ac85b3002c001909b22ce1a3c215915f2c320c9c33486590cfa17b422c93cf22b90a9e001909b223e0aac400880d03f64f242f383ef226e447c001909b003a459c14b829f2afa3cac153863722ba17b43348d48854f31ec2de82910e560e320fdd129054254fc6ea906322b5000e88f80031f9e4592001c035052e2b4c8af82ab10121f340fd800b05562014477801d22ce57dc79f915d0fd63f9c33487352c060c5c8b184e1000508b6a1887de83f758ac8ad41f58cb21c1cb2241c3859224320ccc175187d059e1d880c0811701ec03f8a68810b55f4566829e80df140c6084051876612b2006c5cd1575002e005800d00a23e04037803b0016070c00680511f0217dc11e83d71dda09bc4658807100620f43df808502d63a840988f952bbe3dfc1898199179e17fc0458bd8810b003400581c30b723822028c00d001617dc7768ad102ea3962006c00d003a08b2006c00b0bee319a005c00b053e0284287400b80a2002c042801d07b20f4c6a483d9003a0f4cb20866907b20f5400680a10532581400e8015007607d4307861307860a9c16c81fb02ce0f042af42d99e7e3c1479141fb83f61e042f68eb909ca40d2153c00d07b20f4c27e821b1c1a0aac2e98f3f100a23bc16c95e9054e1e042a3932320490b661eb83d907a614f43e285471d96137482842a785564cc43c0410b80f601fc0154085801601447508eed26ea3cfc7cc8fa70a4e40647cd400b82163e8c0858eed0ba6002c72d803b04722014477880110de04941ea83d904f63d8cb028f8d0ea202147f38089194e189c22481951f361cd47c8850b202509ee2e9803b04722024435939715a2201447787d3100220547b88793063108b61e983d91a91042e0e1823d07b20f4c11682ff038608f421f405180a20c14841805105f23f047cf81c3047a0f5c1ec83d305fe09bc7ed871706262f6c1e18bcd17ba00744758aa680a33c74155880102063b44085803b07820f0c0289375210501460e18f9f1e3a37a411e83d707a61aac17d83011f8209bc7ed810706260b6402882dd16622f345ee82a70d2206741f096348217143c742408b8cd2070c2ef85c507ae0f4c64d860080df070c2ef806f04f6042c00680411196002c4008e8f1cbe2034189808a84f7143c13d4793840e4c7c7c5939d063224142a3879314da1fc4a78482b8d36) (q (ReplayFast.packedGroup 6 0x29458880d702520f0c15d8307061e0b7c6c795d30d3a1b1c4e780d11b06129c66a84851c4d04a600580a52bae02a4037801d14263d7406b8b1102ca1bfc6c781291732084c22883c113ba4f6403d807f060e27e471389a913ea574cb0c81f7209e03442428d82825302a4037801d2bae284c0528cff1cf21c747ae8335162234ac1068165199a151c0948d83289609e4a6489cd108a21044578855123a246439f82df09be293c2828d98825302a4037801d2bae284c0528cff02f62c44695820d02ca333422d80bd0252140c71385dd1b3104a65888a47257e534c6d140d7815201bc00e95d71426029467f8165199a34ac0928135027a04ec10d8b991b1e191c3328d830ad6035c19a81291cf1035e4e980a8814b02a4037801d2bae284c0b280a515d22b6c56287a101ae049409a813d0276086c0538a8f1612191c3328209160e15ac0eb8129162a0f0c07c412984120f2c38e961b0a8e04a4a0483150bf1075e0bd80a90d56274c73c871d1249035e005801d015201bcaeb8165142602945628ae9048a035c71381d707860aec183830f16262c24ae9869d05e217fc19c9157028e038c0b890072d45075eaeb801d00de02a450980a51c4e2ba43d08165158a2b6c73c839503ca1aac14a8b130d9e17fc19c86f703ae08f425a826e852b0074054806f02ca2b1435e86c5139e02e40688505160e392c58541e5803a2b6c38e83950f420f2c562806f015252fc1ce8a8f05a605ec1048371108a2124420884b106e2154b4c83391626141458585690daa05143b781e5063e191c05c94b281af0074054806f2bae05945628ae914261bfc06b95d8848b0074054806f2bae05945628ae914261bfc03f881f01af114413685f7014e08f450f8b1305761c2c32e85070a0a0e745e18b0f1d6e158458484d10fc9029616495d701ae34b4283800b00de0074aeb82c901ae34b412282bb052a389c24880a90dfe34a43cf80a5042611441e089dd27b201ac03d807f060e14cc4fb83790232028405c892285770f0c5654295abae0b2406b8d2d048a00740378e27092202a437f86630cbe2914a5f830f0a0e0f0c0524245803a01bc7138ce50152049409a813d0276086c0538b751a4619940bd8d210f9e068e2838d2881af02a4037816501ae0f0c0d1830f026a04f407c821b9cca28120d1d5d7015201bc00e8165059232bc36786ab0d7e1b1c4e780b901a21e2c6908e270c9a22342ff8dff1a4a140c6944165a0da092c3c1826d057e253c2d940d7abae0b246728d2f0e3a32bc36781650436029c5ba817b040e0b2400e95d70152389c122831b02f6081c36782c90152051414a80b901ae19e415f8845109208f441b89110fe60c7c4d081a305aa1bca14ac1450ad20f340548e4b03ca348442493632895091633285031a421674692421b8016087caeb8caf003a02a409d83c12d6622e418385030d3a389c7bb8d25209a02e47258d2082cb0b2400e95d71a5250fc05296b30d56389c2ff8dfe814b34a46978ce5014e2dd414a817b1382511ca34406f80de0074aeb87d080df4a3c10d807500de05940548aa517de30545fd820f0f3a123cac488d910be02941229695066e0aec60d933b0946512c1688279050a0f0469942d1815201bc03a80a5182a05945fd8aa5091e09145f7820f0f3a562446c885f2d2a0cdc15d8c1b0296196caa986ff289609e414382851a660e841b5829e85773aac32d95530dfe54241e18bb10946512ca9f828704ae3be49e44245814a01bc054865b048a260425580a6848b0e445f780a918360e545f182e10d6d02960378c1502ca086c5fd8075154a2fbc3ce958911a2244424786eb015232745e89081014a1be41c885f70d5650dc30584a31836512c1ca828517c5086e054821b0f4e1dcc03a806f0cd2263c5528c1518363b04af58be305c6298c5fd848f29a62ce405a969c84371e9c3b8807500de059437580a9193a2a945f78c1518363a7c5448bfb17c6123cb1f406f8c6601ba0bfc21f25ed01be0378be3142602a2037c0a92cae2fbc32d81650dd61bfc0378c1302fe086ca3882bb18360e5412242bb8f661b2c39285d51a75091610d85f700ea2a94054965717de08340b28c1b0e3a0aec2ea82452d2a216448888e1181d091660d871d17de1e7419b96b31672303c0bd8a710d5e09144eb42bb8dd64534a3886ff0c364fd437085b7136e38540fc827905a60ccc1b7833710822bb210dc0a90f6650b20bfc075154a02a4b2b87b302ca2f44a16836517de08342fb96b1072a029c0718c1a80df01d45528c0d017a595c5f7820d17f605fc10d8bd10bba01ba10dc0a90f6650b4054850b133e30345fd81650dd651c48a6942f0d1a02a4b2b87b30cb619a40b285d50d0a086c3738c110816002c608850b181e400c258927723624a2c2208ffe8437002c285836503fa140c3998c1101f61b344ce8c0f014e2ce49a2812518d1059605481651832007416887d104360b6428384a32809086e10d82d117de0074552816518321f445fd86070c1a02a432d86ff057609e414482850dae2f8c50083951826523442488d50a0e562c60a42d98016183437f86070f5a196c26a8a010dba512c623871501c1086e10d8c1a85a323d460c42958a2634a210dc01d052a0efc10d42959832059405486ff0fa2196c306860703be1b5c69a82890575) (ReplayFast.packedGroup 6 0x167403085030426014c0da81630276141c07d84210b563a442f0cdc9061916762818423084e16a42be850701f6140c2138e910b56108c0b183370426163c3b8951f044a04ec0fb847315de133444382cf8a0e00742ce8d57059e363a059c2130b1e1dc409d850302ee28449e5814925fe3ce47a085a90b563a4c059852d26a9177616f87d9196516e610e829881cb0834072457b803a005449782870af507ee95c81fa8b6f587414c45b38f661a022d6c01d002a01fc03d82ba8b3b355c6918d911b1e18b45844599803a0054236805d057515ee4d481f68ae7014c2114571ab061a122b7c3b5061d15b636386bf139d0e0603183808a7b2cec6118bf11e1a30a229dd4f90bea20ca29ace672be616a40ff8c21048f11cc1d0406d8b020c9c61082468017002c036452780163dda276c00b09d9038600580e08a4b002c2924071801601c2260c00b09811486005886486eb002c1ba451380162042287c00b0d7113f6005869e89df002c35d431780160c5a040c00b0101074e00581d283b3002c0ec4141801605020adc00b02b502ce00580b28157002c05544df80163dea26ac00b13dd12e600590068933002c4b6448b80162a82241c00b18c911e6005875a88b3002c29044518016400a225c00b19a5112600586388883002c800443f8016377a212c00b171904260058108882f002c790440b80163da21f7c00b1e910f9e0058f8487c3002c6bc43df80163bda0e0c00b038106f600581bc87b3002c64c43d780162d521eac00b19d50f4e0058eac879f002c5ad43cd80161d1a1e5c00b1aa10ef60058b7a8743002c5a5438d801610921c0c00b1a610de60058b7680c7002c03143718016236a1b7c00b0d31014e005805286d7002c3e0435780161ee21a8c00b09dd0d3600587888683002c3bb433580161bb2199c00b0d410c7e00586868637002c2b94315801615c2178c00b0add0b7e005856c85b3002c51b42d5801620fa168c00b09710afe00588de852b002c22c411b8016046a118c00b08950446005811083fb002c0fe41f7801607da108c2c909262afa0d5c3c11171028e02e836a801b0164049801d292a01641499599003a003437580a30a0e1414384870b04ee2eac2b0903f0cba2a4c0d580cd0c0906ae283801d0cba2a4c54e921a8233000c9008f992321028e049801d00b22b32006c0590526007435580931d223cb42ea80a3043e02dc1499599003a003c40f80430ac22eac006828512ba2a2c63c400d84be03dc54e91cd245a466c67c800d217d028e00582931e5a17542d183071d220164acc801d0146003c009881f0086284494a817705e20984276828501ee2a741088b71193a2cca051c01d2d5501660058293012608c410980b5135204ec83083070d3a028c6558cdd0232589c5f5805882330a4c1838231016a024c83082850016084c049823102321994a9f80d103560d4208cc00b046226a4109801d052a046415d8f7713ee016c7464295801607cc3b2826f0a69028e005869d046226a4109801d0d8a031c38487030e16184434084ef0156197431a8187140208745a5853501461d941374291809e085a122c1f90af508760058865052108468ff8003026246420d9cd05193904ce0058133027206cc3d541e58a0e155a0ebc961176d06a6005877e82f711e4567416580162d4c566401180220592078c285052d029646787ed119a21041c681a880df01bc1ac80a48193081c10480bd803a2ba2054c6bf0d8e16f2052c0a500de075c13b80a904da093406480f1017a184c28440c9803a1bfc0648a11056a2724a4b40f1829a01bc05481d704da093405282770c1e184c32d86ff289a273c14386df07663be479693cb052601240f240bd80de02a40eb826d049608f405282770c2617dcad58503017a35846878cbf20ea356499c8842817b029403781d704ee18cc28186132b56007405486ff01e208441e7821d162634b46cd8d8507be15a40a280bd0e8222d42288a130ff22e6c0bd8d00843b01bc05481d704da092c05282770c2656ac32d86ff0672343422882b3142651345ba8c05093e34bc67282790a8e275a108c06f0152075c136824b014a09dc309865b0dfe333c68684510566284ca268b63198e334465282790a8e3f62078c0a9014a01bc0eb82770f664cec23f8503019a18cc136824b0c2617dcad5866901e232bc6678cc519921e74366840b0dfa495486491a5122a5ad445988910c4651f2078c00b014a01bc0eb82770152140c06687b3267618cc136823d0c2617dcad582111a4a366c50f8391064e03c483983170e7a3672108d587107220d4459890f0e8234844218d8483af01bc03f807b014a56ac334801d01521bfc4f08245049609a4a16868303ae16643d3847f2896034413c829513520a1415d8211057e0b4419c821c85a333945ba8d29138234ba15fcca516c6332c4e08cd084232c4c1088da4843b02a437f806f00f601fc05289e1048a09a40eb80d1285a16643d3829513520aec77c802b043a1a2408f855d14c249748d3813122a90aee005821316350a5696880a8843b002c054806f014a27841228269043a075a122c0a9014a01bc03f807b0dfe4c1413781f303f20324304860f140616f40f2cef92385075e2cc849882cb008465a412997da525206bc49109062c1a052c01d2bae01bc05481651426))))) (q (q (q (ReplayFast.packedGroup 6 0x1594272822d0a2a36e4148c5031b7908a601d8ede84030474114803b1dbe0edc148811d04521594197803b0b92101c43488c7101e21b44058201204e507414e8f1886eb2094842432f8b02363214ac56b0fc64d044444291865e0a5408e82290b9215ac01d8edf09ca0edc14e837505210ede0378f96874b15ac2b4937a86eb0a542c084a3003a005408b85810ace159409e8a29077a14646cf429585520a52197c2a9052a160408e86af0ad215946cb85051b490aa6270811c85230aa475d4089811215ac2b3954b052108a608e85cf065e40541ba905f09e2014c81882010452138476c93b520e239fc2d5851902d20f2a029c4f108ca108c6da8a770b16014a1bac32f202a04742e784db0402421481888a1009a21a44b19070865f0474197905f09b64214452880b11fa3c92197c32f085e38ec08e85cf074a41c42c083b709ca0dd21dbc5670aca08046de851520610e9608e85670aca258c2708869118e0e942a5432f807604742e785670aca510c736903120be0cbc838896309c2218c43487bb118e05242a58e3b074b06741bac16b1db10cbe2b385650b0214546b942cf836a4e0a14ec5670aca14542c08d9e85370c6c24593c309e6145c0fe429580de3e72148c5670aca557a116c93b126a173c114c4e5040108962b3856512c613842a44201892e22047f441fb82d638c20e6c4f1054d06f623483bc804b10b401281b5a65237b20d5c4e109ca3b320c6c42d1bd90616037894882ff11a41d041498ad615a4027842f082504760378fa8818751c48a68c7b19ba175458b83748167061c02c82130ac62dfc213847305a901a60288681095901660618059003a084c2818589023a06ac2c080b30276141c07d801500d2052405a80af068e424c0bf8c6919560f04a408457173e277495c818d0e0105fe09d80c300d20d1c849814b0b02303c0de85ac829308b406140698186160496a83c1027602bc05a801d002a02cc02c85070a06030c2c4811d00d226a42c08213039e2e7c0c281fb052d01a69aa85a926aa321c2254059803a00540e680c3094e016432d82130a0e140c2c08589023a01a498281492aa6052c15d80b525a90526253865b01f650b427793f5229a06143688e6b03f901a600e80c3094e01642c4942d003a00542838503018616242538059039a25a4a268069260a093c32d813b01f60c5c133860f0b7a0a5418540698b4216c41eb89fe80b304ec06185812c2a05240c18181003a005405a802b00d2016c0ba80c3094e06d409d80fb00b228ec18b830e80b305240c18181003a005405a802b00d2016c0e681f10b5a05d406184a729da06d42c0811d0276084c22980b5003a084c28180c30b1204740d58581016604ec28380fb02fe016414b417f98d228e4197822880d305240c18181003a005405a802b018606d40c281f1039a160408e813b0b1202cc07d93c700d205fc1ac84d4829307340618581023a04ec109801d094e162407d83a1068227c40fb80f702920eac2ee41cd8276030c2c081bd87822e7a0d5c33508a211bc253865b0379047609d81aa818704ec0d5811d02ea03ec06181cd023a05d4b5941cd80b22f22061c1cd023a140c00e820104ea133c09d80c30166141c787806f165642546ab4201823a04ec109807b00fe41520e6c0c30276140c28380fb003a12d4a8784cd00de25846c78d57161212446e9411d8186141c08e80fb0c3a12d4a5f411d827606ac0598e3d023a030c00e964b2bb22a8a08ec0c3016604ec2818507023a470471e8d5f1aae35646ad8d61212a12c42fe90bd0522482208ec0c30276140c0ca811d09a2133c266801b0b5628f440b8dd1165a295a08ec0b302760472061c0c30d0506f65789523099d030e0de928f0f663db4059813b0a06141c07d8213003a030c773914d099a073499d9640839b283c4b08bfe823b01bc507811c8187182499d8359018506f694787b32a3e02cc283801d02c205d40de807b0b5a4cec9838c6b0b6d06f63d9868507f201bc64e822317f5057e0378b2a8187425c07b40b38a0603ec10980b30aa216042c1815f01860f2c33086850426140c06180b30b0603ec2a8805307de0e94109850301860f2c28380fb1d2202cc2c085510b06057c0de84730402126409d8961039a0cdc16741cd8a0602cc2c081bd03f204ec29a93b8837b084c28180c30166160c07d855100a60fbc09d829d0f09030e10980b30b06140c07d8551030a160471c815f1e2e030c0db81b90535057e2b9842105e206143ec40b38a06084c059815f03e611b42b9415f8a0602cc1538589027603ec109815f03ee0f3c029814708d60f8429583ab07dd057e05985890a0603ec0c2818702be10843ec82f082bf04ec0f882130166162428180fb030a061c1f7805d02ee0cdc19a85070936057c655888707760b3a0afc0b30b12140c07d8185030e0fbc20f846b093604ec0f8821300ba05dc19b83350a0e007400a815f0b7a0f4c14a8887037a07441db82ce837b04ec0de830c82bf02cc23585890a0603ec0c2818707de017428385a30da226241f340b3839a140c28382130166058402e95f31cce16a42be81f708e6057a0e6d51f044a04ec2818213066e16740e881cd0f1e07cc19a82cf0602221a2cec1630426163c3ba813b0a0e03ec2ce805300c206d42f692f5259e16c465585e08bdb) (q (ReplayFast.packedGroup 6 0x3b1c0ed8eb5036a3b4c09c88c303bb1eec0a483a51bee3de474d41db8112014c0c241b58b8a047401d842d036a100a09cc02500d23b340c285670aca0c5c39a854d02720f0c238408983b601a408e85670aca02248138ebb033a138c2a588c710d24e5c818408983b601a408e803b03ba08a404441dd830a045c2c5811d03b6125c437886300d200941128ecd09ae3b1c0ee8ed30b8a3eb4a218df7085a078475a41dd83b6045c0c281dd004908960ed8117030a009427184dd20a6089483581dd83ba140c8e04225830a045c2c581db004a17147d695971c6210b480581e189e2399c23682a283bb1a6c2c485d5062e1c2c7a9872520b60ccc279898c83b70a4408b415189ba555a08bc5670aca367c0a88185004a132c0a88117030a00940ed85170ac21fec0ee82ed00a107762b285690336365a0edc1db0ad615946c085691b2e045cace847d03e607720edc5650ad636040a88117030a009428a851b08ce11941a8831d0aca36942b48d9705b6332c03780250d561dac0ed8561077234a419c8234833713cc0fe4151822e15945cb8069023a01bc7ce819d1d4504e6034811d03360684766411780d258540c2802500de045c2658f88822f22542a98fa50aca36346ae811700de08940c28025062e3e8208bc069030a009476c8d07098e21fc18b9015085a41fa03bc0691db2138c8384069804a089c0a8807700d215ac2b28d81148608c408b945b02721a6c0dec6c713b504e60f9856b0aca3604012869b2b8211f208bc0770aca0544034823128f633f46c68125004a1aac3b381e103b61d846d381bd004a089c34d80770aca290c2b58d81022e4ed40a88187027108c601282270d364ed408b80770ad615946c08a4302a21464118856102730de409c8a288463089c03b8565148615ac6c080250d361d243a7829b067e276a113c15100ee01a40928185004a15ac2b28fa51b02363411382310e8614c40f984cb2b3a11f2118c12500d201dc0a885651b1a089c2b58d811f4a0614012856109961042113d4a50aca33f401286ab0ece07840ed876118aa1e1c6d381bd844e2e5a0a8c5670aca367c03bc4fb030a016403480250b02140c6bd8c55024a0094355876703c2076c3b085691af636246f38d9d294a33ec4924069830a06f4034815108ca062c03780250d5601dc3b6876b0ec215a428185071ab236646cd85ff1f722b8a0a8d38100d315ac2b28d81030a11a401280692b6e148c1de4069830a11942338fa5004a159444a8779089a290c0a8862b09fe17543b9801d00d105460de8565148601bc7d28185004a07c40f4815104624c0c18b8bb31ab90a762b585670ad215946e3849b1b6506f60c28581030a53cc0de818509460a462c08184844f0e5c4924225823a00ec21682ce81133b6483880892061080626c955683f70074253410f8d2a043cb5f41c789e60d5a0d5c42d036a12da09bc4cb004904760378e5c81bf06542a6402581be00940e38225023a138426d907120a63c649bf88010f7621bc0a48e41065d037e01281c7023a173c01a8137080e21b440580de826f047478c829d1e4900960e3811d004a13840fd81aa804b080400e8015038e0a448388e31004a3b3478c80410452409c04a84eb035e06ec09b8230804b071c8388225023a00fc1149027012a37cc805802520d610347a783a510ee202c1138f188523080408e82a9007e0a7471d811d007e0a7400e836d20fe10347ac80430b9e0a4480a83a510ee202c77f8f248523089400e8015038e159c2b28dcd0fc2017444b8edb05210db6021811d007e0a7400a8025202a01740b08171063e00ac08286f285530aa41b3ce9502d637f2154c11d00820a7476c816b1c75080608e81c704023a04270952d05510a762e7829c865f409c029900a855304742e782011d163a0414ec7fd101d08b643883a4838f071c2ad81c7044a0cbc1b3836d009a08b46fb842f1d6908b6112829d0b0204742b384e5045a0aa42178e2b088e37f2154c225009a04742b382a9088e3c021b6c1c706ce0cbc1128581023a159c1b683751c3e3aec21784e51ff20e1c81084471e0d0e1e2b4856509e236ea1bac29d0ad2159472082291dbe365c44184e510e237dc763814925cd0db61b38225065e0c9c76c8e3b085e10e480a907f08da179c97f8425003a04742b386b32b7e417c5b488a51016089c7924367844a010c079817502c205c475f84b8865f08942c085651ab90aa61128581023a3ad4802901509ca08b41148ff8853b00d401f8df6852b01bc705424381e61634292805908d2128a0e3c201038e391c1008e8b007e047427282291ce608942b38581045a39ec2238e4c845b159c2b285151b7908a61218e40838f080474582251c9a0a5473d8581038e39cc7208889101608a20e3c515038e08b214ac04104023a2c08e84db06e908b61008e69044a159c2b285150fba54f413e836d1cae0e1c730831b06ce161c6844229840204740b580df1be10896100811d1276089411484e50ab6252a114c225023a24e42e48567127e01041148933080e218c4378e41126a14546c5422980820dd2112c11d1272250c154880f118e21a446b893e8403080408e89390452250c39b82248453080408e8939045224cc49f822d1296045c14a89351c8a13c44988ad1085e05ac4a3422d845224cc05085670ad2) (ReplayFast.packedGroup 6 0x44f4288922080ef04ec1e2830e80d30f1400e801500d201dc1a3830f011e0f140e289c90d52017c1d1407780862622034c01d002a01a405a814b057501a61e2800f0032054c21286a9068e0c3c5f683a280cb301c793902c80a711b40fb40278d82355a012c42b232500162ea83150b7900060028185026e000400280250baa179c385861500ea005401380530cfa19ec18a85bd00ca14a450083831ea2003c14740658002001401285d50bce1c2c30a8d410cf619f403a8015053a13dc27e4005800a3c040028027000224c4012870b0baa0194805855b062e3ad404481312009019600280011262010480a80250e160194802869b027233747fc87351ca1019600280250692218c44d8151021e3ad417e8fb080030014000901101e610e45688f00800301944a280f3087224fc2e38027004a01a4499882b10fe252c08280011e6a035408b4069823a252c09782ab1146043a032c07700ca03cc035856b026e047c090906b20b2135c034902b08ca54c41398c1c80d304c47698025047e01a2090c11f1f9e03ca08fc13700ee03cc013856b0ace15a478f8f131e3210e408e84d71d2a011c6b28a1b1ad235ac20e84651db501de03280f300d615a403b811f1e3d01de03280f300d615a403b8fdd023f13c42d2843904e6300203bc02510fe03cc09082ab15a2201c21c883d1f86169402996bd1ea9014e09b80250d3613c443f8053099a006c08f945b1d22109a032c0f300ca24fc4a28439031a252c08e893318ea138c4a1887b126a01dc49c418d86060092032c0250ad615a409b830300ca41ac76984e3031a4164278887f1b5e047c2368340831b3c7c0a888a110d20d22032c025060604dc38780f3087206340cd811d1d9a135c032419b81e610e47638f1320a6138c63a418d804e00942b5856909e221fc6b385090026008424e812b80b202da079c005004a03cc70d89471bfa04dc71882ab101221ac46b834909c638ac4158df681e70634002802501e624c449f816b129650ec400889b02a224ccafa84f110fe399c08f824703fd03ce002819b20360634002819b1e02009c016943b1002202443787e701e6138c80582431ff2390480a40f3804e03cc021812b016d066e0a48026831b00140139011128a38dc78f813700ba03cc02185d320d605ac00a802d1da600ac2718494829300b406f411d89ba55b449440df81e6005402189a9159a01642cc84a280ef5a7c4408e4080cb009449488631136043c17b8ea68017019400d8047035e06ec0844005804a0614005800501be0c5c39a842f00ee047470f85cb1c820524441822d1c0501de0138025008603cc0168077016d0526012870b0baa3de42f48e1f0c2a19a431d4089804a1a6c01385810fea0c9c3a187490a1231ec0444117832a38a2002c0050016061408b8139085a10bc71b4139803a009418b869b004e354c03b83c31c52134c22c83690cfa12b208ec00b085e38ea08bc027030a0094079858d00ee037e005842d00de3e82005c00b000b00141db408993b6066a03bc0e3062d00b604780910741002e00585c500ee0632005c185000a022443a88730f76231c442886311da3c7c00588ed004a159c2b2870b062e1cd479285cb1c8200b406f8116805b23b4201802d1e0e009c2b58565012a35746aa849d016d045e6ab80250d561dac3b084e71152245437a8d60801715ac2b3803f2b2e10042c985cb09c6110c0139031001641c2044c149074a0a5456880251e3e3de477240778f76218c476936d2b2e0d9a002c00509ae13742578089021e229444e880b10e201da044c409011210bc0a488771016045c08e95f91d29047608e8026825f04bc0124117804e045c08ec55b004a0bf47df4117804a159c2b2894b1da63a9c76683170baa1c2c1198581064e1d0c3a488931f4a35cc13283d48113047408b880110de022208bc07710e6221408b412f85fa250208ec0271bee156c7184117804a045c044c02702d6252c76682431db2390475d406985fa3f0a002c00510c621b43dd889b1016555c03b4005804a159c2b480692aae043c25f84bd000a1654202842f0112045e6fb82fd1c1d02260b593931db101a6452889d101621c40348077831a0e94012807701123de40b58e9a811305ac7694077829238ec3ea8dfc80d322744388149114a202c0348e3b0b963bfc6fe4069807e06ac44e8871114a202c03495a11e3d01a61d28027081a4e4c7ac4027830a045c2c08077023a159c2b28139025e009c0ce854b1186231c44d886904024e5c0448185202a014c82f4027822e06142c4808900d2009475a84652a6243d40e68e9b1db237dc0138ed30baa1c2c2f387af0c2a186c27b867b09f904be08e8069004a06d40978ed31db24e5c0ee8862825f047401d856b0ace15a42b2819d0a96230c46488c70f761fa44348fe90b221064004812e827301dc034811d1d9a04e40e6900b035641ac11287bb10c64e5c83841cd830a045c2c48089004a119402e8d4b264e14041c683151b621c9436441399c623c640348ecd0ba63bfc0348ecd00ee02240c288010f76226c0a495572016073482940778272138c26e905303b6402c03b906b085a37b443b880b023a3f1478c40778272138c26e905303b6402c08e8077044a21dc405941d1e3108960128149074a38c47bc8f4e827301a40128ecd09ae))) (q (ReplayFast.packedGroup 6 0x7f450083de804b4a740989174800b01bc03180c3004a183c309860900ea0054334808901fa174c155880511de00f491691410262488caf482a50e6a1e9c00286210c7900f603180c3004a19a479f950b015e00f439a905681fb466c8cf911d0b96138c2038e551c2621b48ca91890fd24f3c096869d0fed030e33480c301fa04a403790a7233e468401a899b26320472094c0fd004a01bc8cd40fd9e7e0094031806980de339a031c02500d237ea012c0630b021ecc3428129004a184c2b88633018618249408a0f01fa355a094c0630b02032e03a80b3802a1f0a031c0750166128c03140b38252184c284860f0c1201d400a8659016619f406581fd07aa13dc0a682650066155a094c60f0c1201d400a8a0113e6155a059c6590a122a6c40e930712d61e9c2b08557016613c428a96448227551428440638966018a061c11302d6030a089c07f00f601d400a802d005605ac090826b1d7e38a2088c4ff08da0912069c46901a5032e28484f306360d5c78a81fc8187030c065806f09ca044409091a0822301bc08984dd09ca022433485d31dfe20144779017022204848ea411382423112088c06f0cd2415c3f58735007a485c73a89208197030c03786690bee451488e90ff1b96048413d862719ce258489787dd2275030e0378089152e01bc13486691e7e467c0908e551c2612848ca9189067a32ec1bb918c80c701bc031816b232e44f479f84e502424882031c06f2176487c8cb86130cd22f84b5a8a0f0c4e18a490991d30c8a18cc28484f11bc2018c6fd406984d2184c307940f02d2018c034867b0cfa128c281848b019601bca3a87d702a6355a034c075298e01bc259813717c1018e0b495ab0c26183ca0782690c1201d400a86590c66018c17e8509262a01a403780c320ea032c1748a0f01a2512c088813d03b1032e309836f060a41ca061c6130c1e503c0348063025e463a034c6130c66018c307940f0cb201d400a813301861582031c6330c26044c2848075002a184c031806903e606440c3818f0c12183c32c815d01961954226862b00ce3be2065c47d09e214a2034c1f3030e18cc32c85610a3a142403490870799018e03a80150c12183c50086330cb205a430983bd00c6032c06889c904c6142437381fd0f4e1584500852d098a14ba089c63302d2184c307940f0c1201d400a8113077a018c06580d11392098c284818d185a41242788a6100de1f5c6ed4113825205a40ae86130c1e503c134811302a90636319855882ab0a7c14c837b036214840c9412982d2057403a831f0251054e79f8e2e829b128c132855882433de40ba80750e161754090816b1a82453413a8ee70cae179446e844908be3b22090c70b029a1ecc0908025088104860ba8120829b18247bc817500ea005438585d50a12054c0a6807f1bf605546eb8025088257a43b98b7f1e5a408c2b081b91fea07020aac15302ea030c3c1815482a70634839815505f6054a0c6cf790e1637ec0b88509029a05d403a85d51bae57a4655815316fe3cb450683a90782087414c8185805a2b320aac60900ea005438585d50f4e0d5c27e869b134e2dfa0a9cf790e1637ec0ba87730f0611041e18306807b184c1b785d52bd2337434581511bae489c8f2913f0b9a041c01e82391002040c16e8ad1086e0d6485e8f3f23e609a41898b3482a34864098913c804b0d64012414f9c86465a012c6590e16560c2ea95e91bae0c5c0a7830502a204dc13489a70446054c012919682a73cfc1558b35100220340a9842b14160c4c8f14153a412137489c41518e16560cb6a870b19ba1a5c2ea8dd72b5657ac83a414f853e04e60068296826f38cc07b412180ea00544f487a70186048483940c38e9e030a097c60900ea005438585d523ea3cfc26b84e323e644d434d95e9038e35ea090c70b0baa0f0c1e940c38e16030c03a80150565047e38589751d52543c287411d8b9e324a078c0f11539045e0aa84a2821f16b423041058176039207fc46b0841000600092f2819f1d2c3a281fc815f4514271922c811f1afc0de408980823882019c06f078e0a7c1e38297003a00541e3821302764f6405a89a90112038c01980fb0e6a02bc2d485b10c6a18c431b8da11ce203fc3a481b7084a07f4067802b029e13cc04740cf80c2033c02b84a9257e2ecc21e40ff9ce20f1c109813b0066073c0c0960b13ba019460740f380b64bdc12e40af803a00541e3821302764f6405a89a900661afc36385bd015e32e45cf81cf29020eac15d8f4b04b22812057c01d002a00cc35f86c70b7a02bc512892101c60f1c5d8821302764f6405a89a901f61cd43a4874306d62a4c079833705ee28bcb03843d094a0872079c01d002a00cc35f86c70b7a02bc07d80e3078e2ec42078a93042604ec9ec80b5135210948308a41138a586402b828b1bc102be07183c7006627741ac840f04dd023e09d801d01f612ac2568bc31bc102263618033a97e00ca034c0f9087601a203bc09913e101a6165860a8067242405a8033078a038c3054033877e0f14034807702760c349a981b7037e007407d8337052e038c593808f1bd602bc21d8f43103214cc00a8735032a26a4212879100662a740eb40339526005415082892a7e16f425485d90bea022407f842922562b2462080331f99023e2d8906905d615ecb134089a32e) (q (ReplayFast.packedGroup 6 0x4a030c5d50245014e02e80ae802701cc06780130036040c029804f89e239fc28c95bf00c20ef200dc0732176004c89e801b023e47c408384d109e2481c0279197141e15da08fd13d232e014c155880910d604c400d800502060c0463d811e82ab09dc00281518e1617545dd4103820648840aa917b02a10556029801b00e6001408192210e1617541818bba8207486c2708dd2803701cc00980530036033e5078be08037179c27895bf0842006c9d785a30d46453453381a880a701cc0674013a432004c91084db1ba5004e0c691f12432465c029913d00260bf48f182ab1002040c7af831302aa4722029c053232d06360a892190606137489e4151a32e01cc63a88ab022e283a039c17502d644f40398013802605ac067cc3f17c1004e009913c80e704946f0817523e2007400a812500e61754080870b024216a42f185e52bd2047c30e803307e2033c90d917b0f4a3cf45b24073a4424dd48cb4013a32e0aac404807300260632039d21d0f9a465c09290bb04ee054461f88ab00e62a648bd9207239213c443d85a6831b465c0c784dd243257d40c6418f98ea2cacafa80528027465c155880910d6004c098d30d2441004e8cb818d00ba17cc1378083002604c443f9218831b2cac5f04107831a47248f18337020e09dc8cb80050bd2174cae384e5059a48820c6c337047a09b48f1823d066e09bc8cb831305562004406810314163d7c90387e12431062e00e805082ab17a408041538a420a620a6c5a90b42048a06dc0db126d05261688122828b1c44382803c82871dc42c7413780de14e2099cd5b170a14fc6b1412f819a589a096c1a1002d04a640187bf0c06165c7ff41238c36001430a411d9c7209b208bc5e70201041600e80150b3e16a41294101859a00146a040e180de44d206fc1f304fd00ee01d80350082423a06dc4372039001e06d85cd04764bac40480070fdd02fe1e0969d2afa02d4409408b8b02209a043c7430e9207f2040c251097501560028682802f2ce400b95d716ea022c5cb80550c862e6202ad5d716ea005c017808117261b340458b970ebe01bc11a879d2696216448886fd0b8620dc45783f30cd201d45478a19091201545b1834f010d0156ac386d30bbe35fc02a92f10829022e01795d716ea1e7400b808117261b34037801d151e08341f5885910ba22bc48887db00ee2e1437e808b00d602fc5b181450e821b4c0708b8f081210c4aad88bf169d02fe045807701020d3c240801700de2e140028a2e811700bcaeb8b750f3a005c0408b930d9a01bc00e8a8f041a0fac42c891100ee2e1437e8005115e022c21986d3017d022e01780812bae2dd403b8b85000a01bc00b879d003a2a3c10683eb10b222bc04580bf96c60d3c07b8e39006d022e0408b93170a051436980e1081238f203bc06f002e575c5ba802f0f3a0074547820d07d62164488808117262e644be8b84802f005caeb8b74802f0cdc040802f12ce01bc3ce833916c62ce400e814b151e021c5cb821f170a037c5cc85f1169e005c76082e10ef64fbc11e82511c7201dc9b2885525c60e442bc838b0a42022c77c909280ef0b8400e8a8f017601bc05f82ad171e09e40c58db7129a157a00bc01d151e2e1406f8b990be22d3c0438b970f660834755802f0f3a0f6c4b3806f16da005c1f4885526ca210403b823d017e2e3c24d8a5480ef1ecc10f814b0102259c700832d129e1dec3c182d326922e541f080f700fe01ec79b868900ee00aa06fc01d151e02045c9802f00de28545c786ef092217fc10683db00de02ec40d84f5047a0e4484580a6810f007454783db010e2e641088aab0722029c466908b0af24d941258279271e2d3a043c02f003a2a3c3ce85f1169e2e1405d83db00de123cac48abf119a0e4405393650c310206aeb8b75010200bc5c28503172e575c5ba806f1e7628640808075151d00be0178b9901be2e6c4b2806f003a2a3c59c808711ea4edc9d38b75047a2d3c32780bb05620e4405381431555021e5cd808711ea2dd2043cb6301be00bc5cc801d151e124c1078575173625941ed85051726051436a8b85095a562c7e9821129962e3c1c880a70812556c0a18b4e805f00bcb61802f06c22e6a017c02f171e19645cd95a9167100be59c8075151e037c2448b750f46083c5cd806f0afe2afc2ed88cd11a6029c9b2888b25c20d94a86802f010e27845a740879df6021c45840fd83be06a2070c075151e01bc23f849b08c62e3a06fcb9b0a0e2e5a040c01d151e01bc1ed8b850a0a2e6c2818339172e2d8c24786e71d82005c55f405382624862005c00b00ea0054312400b86ba01d400a8e7d00160c62023c47d25723ed2005c00b0cf6378c3068ef10f5a01d400a81a90e0a280401e8c4708fa07cc0f58513081603da005c0750f5a037c102800b008e06ec0d783710efa020407b8e3928ea13e402940818f5a1c54340404781be011c260400b802a1b64040800b0d65037e03a80e10042006c71480df1a9656a43d6801b010207f403a8015002627d477880330d024bfc30687152b7e280407b81230156325a070c0fd0f5a01d400a8d4b010207f40a48105000a181c30693ab0e2a56f497f80f703a6038464b41058f5a03f46a5868081fb0174033835d01ed030e033805d022d02063bd86db010102be02b847c80c731cc0828afe807b) (ReplayFast.packedGroup 6 0x16240808041094e17542d580cf01b9010600881010b56175403080dc8023038c08085e30b5e1c2c0a685ab0a1e17a42f281170baa004423f84ad0cfa128c00280ed01be54fc19b80cb05ee57a414f82972afa0104077804b03d653ac09b401180222f0c03940118202178c2d7870b029a16ac28781170baa03b400880cb2bd20a5c020810700e5038e080870b01c63a42076c1010bd20482059c5e900be048a058c4a90329017e1e1805f0b46168407c843b0166099c14f82972afa589c7fd9553016102ce059830902360c32059c43b00be168c2d087bd1ff60a7c14b957d2c4e0954058c1cd027a26aa02fca8707620a7c02f85e901664b243ac87270b423a7407c83a702ce238c30e868f016204540dd40b1845e02c202fc5e901660ec496487590b4203e40b388e3045e017ca66829f016312b407a80ed0162292c6108a6900ce5b42059c72707621d4a02fc0610166099c02f818f04962a1c5fc828916d6168c102418f80be02cc1e1811584ce3b8c22e829f052e05340c7962680bf02cc133811500be0f0c22e829f052e05340e3962680bf0454059826904ce17a4131805f0786283c7378deb00c21cd422e80f916de0a7c14b814d08f6589c11b836502ce201c427801d07364afc1ee91d8822b0184059826704962a1c08a950f040b0f0c7fd41158d4a02ce030903914f2187407189912d5e0f0c3938725061e0c2408a80b3290e04f44ea40b38032017c0c983bc80c301d403080b28243048407b41d79842403c1a0406183ae081400281210892018407b4205878600cc3d380790eb10186037806083af5a8c2f48101000a00cc33d80750d660984a438f6b292a07361e18320837b093ca9f41bb8376004a0b7c1d700ea3aca017c3b1123500a66ab8c0f06b208940178d8f003a2c242488205181e01bc0148c7d039a30142644029981e06f40178205003a089402c80171b1e36442ff8d2316120834248806f0c9e05bc27a80291b26029c0e38c04844b141c0de4205837a52f460741bd805e363c6c6848d046100be60780752b5606f410285070d8200ba102c1bd06c6303a0dec1bd181e28cc0ac41bd981e56ac6918075161200140378d93040a005c486885d11aa08940de8075002e01bc60795ab1a46243442e88d5044a1f6c03a8b09181e56ac691820d000a01bc9d08d7d0c824eea112cd8d0d8220a2102cd91181e56ac6918075161201bc09d80591b1a1b043db8205180a089448941bd890a4e846be40c78ac206f485f402f9b26348c375820512260e64063802e812f025c04f847c847f07cca71423b82e214840854195a57e01ca08ec897023900b6119850d046600b410f816102a609a400e802d0466141c095953f032904ae253806f047500b6119801d008600b4095423b81ae004a119c01d178608c6037831d0025044e6e2933f0ee61b74089422d965243020acc005135e05620d8c0052bb105be16380bb040e24341cc885d03621f6ca9d415ba6ca13a41574149a58a316c1618ae0827f00146e180d882370bfc0ad829e804b05b40128297050a004438a8005094654fc7a2940e804b004400280252a7e37740b68320804b05ec03940118196175432d871500ea0054002814d229a503c008953f260a0c0c0f9850f2bd22e7c25187ff02f6298401240cb9bea0014065814d0f4e00cc03a84a32d460eb4abe8297019e5254b1385d5061a1ef4a9f41199caa4652067c29f052e05340a4940f0e4e54fcb134061ac9a01d400286690e1a1cd401987a702361d5c030881d0e4e1c942f38303027e04649c880ce827f05bc09f82750326144a08cc119167e38bc82b8b2282371e9c2ea870d0e860522086c1f702360432114c293061d040e9e88103157d08560248214844f48cc2729142844b0d1cb704223868e26aa110c0591a5103be95c897308f901064188920806b00d402090a681a703bc069410f86b2043a007c00f191108661a9856e81b3001406c4165803a0592108c00507d90636397818c81ff17ac07f4105869e0412102c06f1d85080603785fa813b0f6404e41ff845e14da0fac1f909d9056e00e815a83bf0b8419641dd80de39da0edc2490d91009601291b683af2d0c5fd4103803a15d40eb80270a86040a0ebc1d7091e358c2a08d5683b357cc71c80f683af2c542a08b0883a7512c349953e839f1e54a9f41cd9f1e129c00941c787860b94b31894d0dca1d720e2c4910c59070676a83a0837f305403787730f6a1e9c5f78e77197a0fcc7608c9c837b1ad464241bb88fe05ec9878bc280ef01bc11081d100ed061600e8184834b00740d241b9800a36820dacad1236906c605d820d0f424b8c27a88550bee4d9410c8272835f34ac2488ae883573cfc85341a9895a004a0cdd0a7087246720cac14d1075063ea8983a91fa103f600282768157096c15c403d8ef60be4198401b803a00543d686070c1a05ac38587050e2a006c33d80fd0352280418580ab0531006e01e816b00de006a01ec0050c0e00742828705027e18343d6801508fe063c32c803d03e9063e00e850709650636146838882635a2c00a8476823f1eb49d0903e81af0af406b8d83090a2c42083c47f1786591425941038066005a067c01d095a014425187b529d653b40f586b306a60d0c34082f7052e0184a128aad1f9502960528a06815f01bc901407380de)))) (q (q (ReplayFast.packedGroup 6 0x468427290a70062467c123824b029e06b402686690231092e008824a848f38bc123419b82ca0bfc88e819b0602092e8d082478ca20bcc8c6414986020bfc031c06f01f1007600e8062802b00540a440df803a037a11dc0150475042e00a810a835f00740d7410d802a0432054c0150151085600a8214848b0054674411f803a047a0a2c015028903c600e80f0848700545fb406d803a01b211bc0150a75023e00a808e810b00740424231802a1152117c0151065035e00e80d6844b005477c4217802a18aa013c01d004d082e00a8d0a82af00740ab4209802a3812103c01d1599081600a8a28840300745c14109802a04220f5c0150e71077600a8f66839b00541ea41c7802a14a20e0c015136906ee00e9494837300741a641b1803a1aca0d4c01d1c51065e00a89a8816f007405b4195803a2a920bfc01d15b105f600e8a8482f700745574129803a2af2093c01d1571039600e8ab28163007405840cb8cb22c7200ac01d002902ce44b8e3904dd01d603a801107d901d607280750166126c19340b38786049a03ac3ed006601d41e181270196021400580b301ed03961e18759197200446d040dd868e04e202ac05517f502be106806f07d6217442981970d561b2c4718c9519ea24ac6ad406380de355c6b18d6115ee3e1c6ac40558422358c002888f20ba05ec3cb817d00c616cc4a88647015e0e4402c805508fe03940bd83db017e01d40378a8d01ba2d32057c005111e41740318951274205f40bd879701ca0f6c05f807500de0f9442a9365015e5a7414c8a8d169a2e1c13c8652815f0014031888f20ba254402a817d02f61e5c23f8075014202bc1e08a8d1fd62d32057c06f1561018e0be817b0f2e015423f80e507b602fc03a806f02fe02840578a1307e601bc03140af82f605f40ca80af072a33d2057c0050cd201bc90280af2322170409487d4832b015423f821101ca05ec1ed80bf00de0f043aa417f80aa11fc10880e502f60f6c05f806f2d3a1d520bec17b00aa11fc07283db017e3c346ae806f02f6243442a884100aa11fc002888f20ba01d44a8817d01420a7c14c83a904f2532467a417d87321e5c57b8feb18e105eead58d0e82a3083c0a880591a31045e23f868281cb0d6c0028669144e39f2071c01d178606a2004c009042d01462e5888911e6045a015c005111e015423f809b00fe56ac09c806500ea005402883b3005601bc00b82010b7605ac0b081711c4a12e4071402b80ea0054002888f00aa019402883b3026e417404d807f00f604e42ae86890ef200ac0bf88608137269c0dc809b1c7205ea04dc13900ca1584037816b09e20392048c09101360a6209cc3c12d6600cc09c969c82f7001413740a380ca04dc32c817d02f60014005804301461cb20bdc01b02f904de0bd813682fb0194822416780e64ff40bd40658a0e059c03a8065000a453413a816b0a06004407093af188600a2032c0650d05059e03283f50f6601d400a8167000a19fc4d3815f0c3e02fa0b3c06507ea1ecc2838c9d02c20fe4342406582d601bc01480c50b0205ac281802900de059c39d806482cf1ecc24d85810b1605ac281802900de01d413a818f2a460afc032402592a200920acc71d03dd043e2c0801281ab077c21f40cf866e41d412580bf04da00b4a6740bfa0ea0cdc5fd8195017e03542df8c61019e16fc630820f029619a4513806f298a2afc46981b125c201ac07380b9021e05f206ac0bf02a62fec83a85f118e502fe5fd81671a1e06540a9907517f6083405d839f00de02fc97180d510b902fe0d8806b117e4b8446994c5000a19a45138159111e02fc2da419582a62fec0028669144e01d483a833700de2b9c57f80cf157e0e4440f888f0985063e002942c82fb05640be415380b2087c83a814b17f600143348a2700ea0cdc40f888f102612e40a940d58fb6039c03581b0819f033c0b780cf003a059c5e140cf9ac241d406a80ce82fb0e444e18133a1160944089c01d002a0a0a067c01d15ee016419b801702fa016410f814b003a11fc29981332a8a531c08987730eea035c2818e39066211ec26880ce82fb0164681820d0f3a01bc1f4885d10ae1fcc483817d1ac604940c7417d82fa50246ad8a3519e9063e19b96e119ea242c01440d597f611fc83a80d501f61ea419b806f003a28fc281954516062a3457d85330a9e2be43ce820915fa12c475584cd02b20f0c0e38b0115b20e4c38f82d706e649c48d6937920f9035607d87a908fe41d419b820d02ce035428195450a66153c6ac80291ac2356c0e38f8f19ea029c1b98c7081ab035406b416788fe01520adc0052ab10546103820d16e5052603f81c08287438c21c967c826f128c039405f8022017a095c3c307fa15b2090c3c306b20c2418389ad0ad902962a280a4822f00743f196b72645000e43c8002822b1dcc27983e0820f24043394101827a012207ccce7005103d600b8bef03ba03be1cc8c1a81db01bc5d940e580ca00a2071c19d1c9d029610580a481bf05246278ad7029233c206ec0bb090e03940ad8854819f07cc0f581430a59012e1fd80e080830ef409a8192802300743858011060203b42ea802d1775004608085e30e16045c008804100961ecc342404b8bd200b430e829704da04ac2d785ab0baa06f47b382f717a90106020804b005a0542025c70b0022) (q (ReplayFast.packedGroup 6 0x81409892f51c721e0c13781b31ec100de00a85810a0e04d409e8503029a019c042806f0c3a004c06b811d0261005601d80370502141c0b5821f07ea005401e83a9193a141c0a6828102ba04d409e821f1bf60a6415b808e807b0a0414f4015853e05340ae8135027a0be41d4803d27de57ac3b98783011e187400a8a630695023e10d85b8807700ec0b58c8e80834a3c0a9403b807605ac04d8041006e0a04283816b0a0601649c8808f1c7217bc13681b280830a040b58059015a023c0569391008200dc283816b0a0638e42eb82fd04da4fbc64e40ad80820c142eb4041807605ac020809b860a07b40144041850205ac02c8041011f007c561812d028501069c8803b006e05742838135027a05ac281821f00b2042471c842703e60064047804103be38e41398c9c811f564c0e382a7014e2d4201dc2810a0e04d40b5850300b2023c9da85ab0b46048c345873b099e00ec365809b015a090462c8023028502b671c81d904e63c3c60d80170052151c777409b813638e41398c18813700ec1208c59028642bc39b8b7c811f140c28384d1026a034caf5803707ea41d201bc507026a05ac2818059002e00a404784cf01a61cec9da84d12bd616ac2d1872902461b2c01b8d631ac2151c767403796b200dc2c480ff09bd023e140802900b2005c0b583af00220c149c88a2b014e564c04796510a3d023e0d08c531929022e0008bee802b105c1c08d4513e100160ba8064800300540028d0f043e1ea40378001011606bc00981fb01a219947c7952908f20482000c08f1a4a00540028d0f013634b4366806f18c60f4405c8d2b024a06bc2ff864f2dca00043558719078602b205cc211000b023c00a80bd00de02e43d9818f000a4e846908d0f090a3d1c082834f084201945d940b9802a15d405c8221002d02e66958d2f0136343c0d7849f00de026c696808f1a4a285469089a12dca243c63188412a52512ca808ce48137141c00a408f8a060052045c7b3031d005603780e3002a04dc32c95a917dd00565f7806f01c60d6405e806f1a52343c247801500d6001403980f7026e19646d0905d17661694a98808b14be33e200ac0bd1a52343c696848f1582234c97088d1106e1e6c107806f0bb6039c69080b903c602ec631808f12d24c14657823d002a0cdcab94015a60a09340de8005289a01bc04d92b9176618dc00a409ba60a09340ad809b03b20704063408f817a34a4687848f1582234c970820f00de039c05d8c630f36176c690808f1a55049669587990f3e068c696408f93b21024047411982be32a45618581002e06740a1404b809600a2061c0c3026d045699d904082230e5c0ac410782c208ea079c20d02a1034e3c1811481330264069400f8032003a078c1e903e903760c48c3080db07cc03640c380ca155205ac1f9022102c616281d48067002c02c823280170f0405a813b016200cc061800b0396061c0f240c38162016409b87ad0e2a4ff2058c35900b202c40b78072816302d4b4e81b704260d641a08059026e11b423f80d100de04ec9ec8533251e0cdc2db80c3002202c418640c3945e327a05ac0dd016a1c543d6813b07820744005805902cd02d605a835900b205ba05ac359078255840c1818700b202d409b952b039d02d6039813b06b20f04ab0818103a201641218137016a030c28440b580b204ec0c581d12ac2060412180b503062e7c109823f0b5203cc0ba824481b7083408340bf8cca59b2058d69d016a065c0fb814d2c4e0b9c1028059026d02a6008830a81274e8c0be408f863a556a043c1b1290d019e002816b02da05740b480f7010e30cc06c813f00ce1e341124087810e00140b5816d01ee17a40b4813b024a00440398135027a26ec0a6914d28ea0ef40bc81372132005c03794c70a060fd40648533276a023c04994a50d96029c0d387ed10ae02a405f80db093e080448684851b0d02a600b80c900de00141f18bee812704ec02088e30abd023e2f4800500320984531825e810f05ac0b680f70a0e141471c80d9026d02166108231077901f628a827d0b62308480783bc805f00bc361850900fa00c400880752722021465c89d3011e160478d8a6517f50216018939100fa1ea436186bf005e004403a8337068e021439380f107ce28bc5fd408580221b0c07d803106d21ea40d881a900fa55f414b808502ca1afc01780870eae0f9c29985811c7a300a043c6c70e861c8c0978236810b2ff40fe872729be064c15a834080fb03ec0b281b10f5200440188345052e55f4138812b06be59b43938140805f00cc0188297005e06c435f86c7002201d401880930c2202a43a18749010e073437382890c6e0214281855901624e2c0f3807c81633c6c07140a9812600bc0088075006202a43b894df0e4a140ca7c80930d8e1afc3088075023202c412b812b03a502a63ab87a9046500be17b86bf0d8e004403a80311c6a1c9c410802f031a07c410b80a90f621b8c52c80b0823301d40438237045e106c0584085810a55f414b835f04e100c61e0835900de00c408c814915a206642c08247035904660a481650232066c50790390b02091e03a8560833700c40088c4b05fe022411c880910d6066c9c18c448337004462580892bc9046601882ff011206c40088c4b0472202443595bf12c2235a018c14902ca0bfc88e819b0022) (ReplayFast.packedGroup 6 0x1ce6418071808201c4283812680e300dc1648066800300045df406da97a2efa034c391177e0e4c0998c5e80cb019401e90c0803b01bc00e801e80c7009c0af40618dd60192017c0e905bd00a63539315066a3c442664003800616041e187a90eae1c8ca7a8029127a00741e1806080530f0c1b483c30f5253e40148063089600ba031c38f00530f0c3ac86c70f521d5ca7c8cb9005203ec14f82870e4206a40dd83072836095c478402f8006140c160803880530f0c3ac802f053d005e00b80471855003e18f820680070ffc2e887a90052000c35f86c700c61d0c28191c1002201a40af81dd1ab2356c00784b1036901a61b581eb05e1000e1e187a90ea6030401480fb2cae140c053899d003a000a021d2f901561e0ca4c40338ce200ca01dc043039200ea033c507003d01062ba802a806b00540038013000a19ac8ce803519164e0a003cc3f0082004400380f9141e007c00389bf0b0a05da032cf0b00a9018e4909624800b00146af4061800a01da02bc00501bd01560028c1680a7001423a4051800a2eea027c0050ccd0136002950e809700140ab4047800a3c3a022c0051411010600293d2807f001461a403d800a187201cc00503f500de0028c80806719ac00a402d800a40e2015c0050465009e002831c804b172c98d9392803f00140714007850201bc00980072206429c0a7884c801f001406b4007801e005400f8007218a03740128ad300250096002941d09422b444058d3900e21f5c2c0804d00a2485a003c303000a004413b8c17002a00940098c3f000e08b2012c015002250744058025218206ac5688bb3105642f426b90bf0b020134028808e804b0054008941d101221ac4058f3f15a23eb45d9882b244a135c9158581009a014490a401f8e2600542e690912222004411c880910d63ca49b6401b800a06b2007c01b0ab6001400d80151e7e136c00f8ad1004a009c21b800f0025009e85e807d2171009601c8eb1021d007e8858ad1212210bc794804f2211006e01480050d5613843eb90bf15a210dc67c873100e2004a00ac01b218605ac00a401b97a600140358015086e10e45918013246200440389235244e136c79f919e802b467c2e991451dfe20244358014803300140164015a28a00fc9869235002248c42e28fad14d6100c86184dd086a10b49138013241e05c40f0400f8b02038a002d28f003e0a7c1c8829904f2022c0378005066e00acb4e96a30752005c06483e310aa002e4209568800b003c005800501ee00ac00a8137031601bc00c8047013500660158019000a03dc6e18015026e003c23f942d023e06fa00cc00f002a00ac09c847f2b4e018407a4015800a003c01583f50b02162c00c80150052012c0bb80f11961006628380371939003e005802b001e30cc09b87b3000a00dc08a400f800a03da005c005001603dc012800f08ca00ac6e1802700ce19d4239800b000a5134a848633103a006c490400f80562fec01380250bd2002c0028659003e00ac00788f728d600cc306803d1872006201ec06f165d00660158c9c801f0094005802701b211a40088005003e0064a26800f013e0894080830b0656088a00cc027004a17a400580050cb2007c0159487003200cc2d0883a80670514115402780aa0014076802508ca1a0a005c00b022e009400580cb27420cdc015806f01160fcc60a400b803e0a7c1e1801f0016009438a814d08d2119414c8921010a009c0368340804f002c00f82991242009c3bd829f004a126c23f8011066e00ac7a883b505fe221c29e4027803e002c14f867d004a11a432c809d03fa0a6404f837d02e60c92005c02500161eb4983400b8066002c0398011007a1e9c033856100d2009a01ed307004900ce0158025229a05340028659003e1ecc10f801d2a8a058c28181d71842410c0fb844f090639ac1918214804b007c4ac401baab616940ff93cb177900160ba80a300ca00940028045005601bc019801b2b4e022c01e8103182900f61c896df014d00ce012801702ea019400280450056038401e806f182a067c081401b80564a3c64e40058056020c02b805b105e3fc400d8683000a04dc0c58053003e0e840208298803700440ba801f00360534015808300de0e1403281370cb2014c0b588510051007e015801f00860e1405b8025801604e200fc0870236009400f80870cfa0044018803300f2018a012c07300560094319816e804b007c0438715029a207403a8a9b004a0a5cb13806700220c341bf803302c605cc0d881b880eb00c4043401f810e002c00f928f00ea00ac04580ef002d007e043801f251e0cdc015816f13d9007e0438031068e0d749478075005601649d085030362108c00f8c08810f00ac04a813901ee021c015809501ee370c037809b9766015204ac07518da513400682290cb63dac09d81ba811f10e485c40858a460d02020d6050322248201ed28f011500de10f803680570d64015403b812a02da015c02b01f900de0a58177003b05b400ac503043e016409e81350a0e057400a85810b0600dc00e80850c5e16a42d883d90cfe1ba401d80d700e500ee2d4862f0412113471c80d4803b00dc00a85810a0e05ac281805900764e8494780c3011600a471e8041079235646b0801d0f3a02ba01dc037002a16042838135027a01bc1fa803b01ae004a01dc06f0a06))) (q (ReplayFast.packedGroup 5 0x3f9caf883950e3a02c202bc03f04ee01fcaeb826f0062010400f817100ae10d405985f32bea004c27b80b505aa002c04884dd0416301201bc2a1006d000e00194328003033c000402f854200ba02bc0031c5901561508098809f0a8410e404b84060002021d44b00010106001919c807f000c88e40398006466a01ac003214d00c6001918e805b000c8d0402b80064622010c0032205005e0019186801f000c8c9400d80064652005d1990007002c015801d0006002c1838391001e003400b8a1100aa0f041da808b0f4200840508293036200b40008bfb032a12447f5402d801a000c0214021801a002c001830707860ed41e0800f005a087c2838bfb02ee3a4497f8020805b05bc07a40178016000c00b400b80de00341aa808b00aa0cdc001811b00160c34355819512a62164488800d06ba306402a83370df62fea005c00d06aa022c02a8337072200c41e183a907823abc14c885504f2002a015c003003a02a2010c11900c5005e00e830a801b00741ac800f000605541854003801a000c0168003001a01bc00b800f05ea0bdc01a847f18ea03141aa806f066e3a0a00bc2f71bd60bd419b800f005a407c02a835506ba3c2c04580651832089c0e28822801b0d64001c01d002e0c3c14f82970056000c006401f80de019a00bc01d05f6003c79f8ad100de001c062801e801f00740ba802b00320164281800f070a069400b8021009600e42838c1907ea022c417800300d62fec030803f2a7e016c13082490b3e076c423403f80aa00049f381948043017406680eb084d005e00780190056141c02c81a50a061204025858100de005a007c02b00b200640078185007e140c059826f00f6087c0258039009e00840a3804101a20b64826404f80f602fc08580970531003e015821f00b2000c00c814b0a0e53dc007804f00420b8c1ce8cab1075013e08382988097057c568404186be0a6201fc3a9053d00de01f804b009e029402b4001808201b400080370083010463f403780e631f403486af006e01c403a81c50df6245c02c885f012501d603486af07b62efc072806f01e601641ac823500ea1b3c61d4071867231f40348071006e0f6c03c907502f601642ff8b470f42070c1cc807680f30cdc63e806900b201bc03a40778d5e216442b8911120e1bd43b181ee80eb01d40be8077121901d65df8079113e01d203cc6af006e1e8442c885b122223ec03b8b4d0bfe12445e3407790ae241c5df811100eb31441708081022501a600180370f420f6c5df804b0252272c02c8359041a2d746b185ff0922071419c8c4d00d251cc58f80db10b21da4324864b12221bd435886ad2649) (q (ReplayFast.packedGroup 3 0x4c00387ca800b000400883590015000e016801519ce00e400180048017008c18782930002002c136801f00a6017c185804d04320f041d4801b004a009c2c590931422149a013c4a3006e010a012c03f005a0054015800305dd008e000801106b2007c000800b053e0ea414c804900a209b42cf80230b16009a011c30b003e00040a6804d009600bc194804e8017006400040058046166c012400180de0d6402b8031003e575c83a814b2dc23aac18880050002193c13b807f00d609bc02d823d008200fc0b8808907ee00540198c5d0806004c005886310da219c014886f0f9223bc086850b06760154222800d02fe) (ReplayFast.packedGroup 2 0x7c000803d00de011c0204001803a0004008835900160014000806f061e37ac114803f011200b4009800300561394203886310de003401a800700121bca006c01f008a00ec00b800d191a023422d9063001d002e0028001003237ac0378021006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38655 : (runProg 6 (evenMask 217) (s38655,get4 s38655 0) p38655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z6577,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4522,(R Z7518 u88 88),(R u79 Z755 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R Z5271 u20 20) u100 100),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R Z2669 u20 20),Z5966,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u76 Z184 76),Z3661,(R Z6704 u118 118),(R u76 Z184 76)⟩,⟨(R Z1046 u22 22),Z4728,Z7779,(R Z1046 u22 22)⟩,⟨Z2035,(R (R Z5478 u38 38) u102 102),Z2035,Z2035⟩,⟨(R (R Z2907 u88 88) u118 118),Z6087,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z404 u88 88),Z3832,Z6900,(R Z404 u88 88)⟩,⟨(R u90 Z1327 90),(R Z4865 u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2274 108),(R (R Z5678 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,(R Z6199 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R Z4208 u20 20),Z7169,(R u79 Z645 79)⟩,⟨Z1491,Z5145,Z1491,Z1491⟩,⟨(R u108 Z2491 108),(R (R Z5792 u38 38) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3256 127),(R Z6354 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,Z6607,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4572 u100 100),(R Z7551 u88 88),(R u79 Z792 79)⟩,⟨(R Z1812 u100 100),(R (R Z5293 u20 20) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6000,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3703,Z6742,Z247⟩,⟨Z1129,(R Z4773 u20 20),Z7822,Z1129⟩,⟨Z2076,Z5508,Z2076,Z2076⟩,⟨(R u113 Z2953 113),(R Z6114 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R Z7046 u82 82),(R u65 Z452 65)⟩,⟨Z1369,Z4893,Z1369,Z1369⟩,⟨Z2338,(R (R Z5717 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6224 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R Z4236 u20 20),(R (R Z7214 u82 82) u88 88),Z691⟩,⟨(R u90 Z1527 90),Z5166,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z6391 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3589,Z6640,(R u34 (R u1 Z45 1) 34)⟩,⟨Z935,(R (R Z4604 u38 38) u102 102),Z7622,Z935⟩,⟨Z1885,(R Z5436 u106 106),Z1885,Z1885⟩,⟨(R (R Z2777 u22 22) u38 38),Z6027,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R Z6803 u88 88),(R u79 Z328 79)⟩,⟨Z1181,Z4827,Z1181,Z1181⟩,⟨(R Z2108 u33 33),(R (R Z5610 u100 100) u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3002,Z6143,Z3002,Z3002⟩⟩,⟨⟨Z512,(R (R Z4014 u38 38) u102 102),(R Z7091 u88 88),Z512⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z5070 u20 20),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2360,Z5738,Z2360,Z2360⟩,⟨Z3201,Z6260,Z3201,Z3201⟩⟩,⟨⟨Z713,Z4357,(R (R Z7290 u82 82) u118 118),Z713⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5215 u20 20) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2542 49),(R Z5848 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z6438,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z6668 u118 118),(R u65 Z127 65)⟩,⟨Z967,(R Z4660 u106 106),Z7677,Z967⟩,⟨Z2001,(R Z5454 u100 100),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6051,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,Z3773,Z6850,Z375⟩,⟨(R u90 Z1262 90),Z4846,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u34 Z2153 34),Z5649,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3057 127),Z6168,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4150 u100 100),Z7122,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1439 76),Z5116,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z5759 u38 38) u100 100) u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z6292,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4470,(R Z7489 u88 88),(R u15 Z734 15)⟩,⟨Z1624,(R (R Z5248 u20 20) u100 100),Z1624,Z1624⟩,⟨(R u49 Z2610 49),Z5911,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,Z6490,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z6586,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4544,(R Z7533 u88 88),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z5275 u20 20) u100 100),Z1765,Z1765⟩,⟨Z2680,(R Z5974 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z201 1),Z3670,(R Z6710 u118 118),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),Z4756,Z7784,(R u86 Z1053 86)⟩,⟨Z2039,Z5486,Z2039,Z2039⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6094 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R Z6950 u88 88),(R u1 Z415 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5698,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6204 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4213 u20 20) u100 100),(R (R Z7188 u82 82) u88 88),(R u79 Z656 79)⟩,⟨Z1495,(R (R Z5150 u100 100) u106 106),Z1495,Z1495⟩,⟨(R u108 Z2497 108),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3260 127),(R Z6367 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z6616,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4580 u100 100),(R Z7556 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5297 u20 20) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6006,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3713,(R Z6752 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1141,(R Z4780 u20 20),Z7837,Z1141⟩,⟨(R Z2080 u102 102),Z5594,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2961,Z6120,Z2961,Z2961⟩⟩,⟨⟨(R Z481 u12 12),Z3881,Z7057,(R Z481 u12 12)⟩,⟨Z1381,Z4900,Z1381,Z1381⟩,⟨Z2342,(R (R Z5721 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6230 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,(R Z4244 u20 20),(R Z7235 u82 82),Z695⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5173 u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2530 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6399 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3595,(R Z6646 u118 118),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z941 u20 20),(R (R Z4610 u38 38) u102 102),Z7637,(R Z941 u20 20)⟩,⟨(R (R Z1896 u33 33) u38 38),Z5440,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2808 63),Z6032,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3749,Z6820,(R u79 Z340 79)⟩,⟨Z1202,(R Z4831 u106 106),Z1202,Z1202⟩,⟨Z2125,(R (R Z5619 u38 38) u102 102),Z2125,Z2125⟩,⟨(R Z3012 u106 106),Z6148,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4024 u106 106),Z7096,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1424 90),Z5090,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2369 u38 38),Z5747,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3215,Z6270,Z3215,Z3215⟩⟩,⟨⟨Z717,Z4364,(R Z7313 u88 88),Z717⟩,⟨Z1553,(R Z5220 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z5855,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z6446,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z6690,Z139⟩,⟨Z1006,Z4680,Z7698,Z1006⟩,⟨Z2007,Z5458,Z2007,Z2007⟩,⟨Z2859,Z6059,Z2859,Z2859⟩⟩,⟨⟨Z379,Z3795,Z6855,Z379⟩,⟨(R u90 Z1268 90),(R (R Z4850 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,(R Z5656 u106 106),Z2189,Z2189⟩,⟨Z3068,(R Z6174 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4156 u38 38) u102 102),Z7127,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1464,Z5127,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5768 u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6306,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4480 u38 38) u102 102),(R (R Z7499 u88 88) u118 118),(R u79 Z743 79)⟩,⟨Z1630,(R Z5256 u20 20),Z1630,Z1630⟩,⟨(R u113 Z2624 113),Z5943,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z6502,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z6591,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4550,(R Z7538 u88 88),(R u15 Z768 15)⟩,⟨(R Z1786 u33 33),(R (R (R Z5279 u20 20) u38 38) u102 102),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2688,Z5980,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R Z6717 u88 88),(R u65 Z225 65)⟩,⟨Z1075,Z4760,Z7793,Z1075⟩,⟨Z2049,Z5498,Z2049,Z2049⟩,⟨(R u49 Z2927 49),Z6100,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R Z6958 u88 88),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z4873 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2312,(R Z5709 u100 100),Z2312,Z2312⟩,⟨(R u108 Z3114 108),(R Z6210 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4218 u20 20) u38 38) u102 102),(R (R Z7204 u82 82) u88 88),(R u79 Z660 79)⟩,⟨Z1500,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z6374 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z6623 u118 118),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4593 u38 38) u102 102) u106 106),(R (R Z7564 u88 88) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1824,(R Z5309 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2739 113),Z6015,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3721,Z6786,(R u86 Z285 86)⟩,⟨Z1154,Z4801,Z7850,Z1154⟩,⟨Z2084,Z5600,Z2084,Z2084⟩,⟨Z2979,Z6127,Z2979,Z2979⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z3938 u38 38) u102 102),Z7071,(R (R Z485 u12 12) u26 26)⟩,⟨Z1390,(R Z5060 u20 20),Z1390,Z1390⟩,⟨Z2347,(R Z5725 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6238 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,Z4328,(R Z7259 u82 82),Z703⟩,⟨(R u86 Z1535 86),Z5188,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),(R Z5818 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),Z6415,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3604,Z6658,(R u1 Z102 1)⟩,⟨Z951,(R (R Z4620 u38 38) u102 102),Z7656,Z951⟩,⟨(R Z1918 u102 102),(R (R Z5445 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2824 63),Z6038,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,Z6826,(R u79 Z346 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4835,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z5624 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),Z6158,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4038,Z7111,(R u79 Z551 79)⟩,⟨(R u76 Z1430 76),Z5094,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2378,Z5751,Z2378,Z2378⟩,⟨(R Z3224 u118 118),Z6280,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z722,Z4426,Z7387,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z5870,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,Z6468,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3644,(R Z6695 u118 118),(R Z164 u20 20)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4700,(R Z7721 u118 118),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2015,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2015,Z2015⟩,⟨Z2878,Z6070,Z2878,Z2878⟩⟩,⟨⟨Z390,Z3816,Z6868,Z390⟩,⟨Z1287,Z4855,Z1287,Z1287⟩,⟨(R u108 Z2217 108),Z5660,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,(R (R Z6180 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4180,Z7144,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1470,Z5134,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5775 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6322,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4502,(R Z7505 u88 88),(R u79 Z747 79)⟩,⟨Z1655,(R (R Z5261 u20 20) u106 106),Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z5955,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z6522,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z6598,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z4560 u100 100),(R Z7546 u88 88),(R u79 Z788 79)⟩,⟨(R Z1791 u33 33),(R (R (R Z5283 u20 20) u38 38) u102 102),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2696 u100 100),Z5994,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3694,(R Z6734 u88 88),(R u65 Z233 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4766,Z7812,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2054 u38 38),Z5504,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2943 113),Z6106,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7031,(R u65 Z446 65)⟩,⟨Z1356,Z4882,Z1356,Z1356⟩,⟨Z2328,(R Z5713 u100 100),Z2328,Z2328⟩,⟨Z3124,(R Z6219 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z683,(R (R Z4226 u20 20) u106 106),(R (R Z7209 u82 82) u88 88),Z683⟩,⟨Z1516,(R (R Z5162 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z6380 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z6630,(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4598 u38 38) u102 102),Z7587,(R (R Z887 u20 20) u22 22)⟩,⟨(R u34 Z1834 34),Z5432,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2750 u118 118),(R Z6022 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z300,Z3735,(R Z6798 u88 88),Z300⟩,⟨(R Z1176 u88 88),Z4809,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,Z5605,Z2096,Z2096⟩,⟨(R Z2991 u26 26),Z6138,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z496 76),Z4000,(R Z7086 u88 88),(R u76 Z496 76)⟩,⟨Z1401,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1401,Z1401⟩,⟨Z2352,(R Z5732 u106 106),Z2352,Z2352⟩,⟨Z3195,Z6248,Z3195,Z3195⟩⟩,⟨⟨Z707,Z4340,(R Z7279 u82 82),Z707⟩,⟨(R u90 Z1539 90),(R Z5210 u20 20),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2538 113),(R Z5838 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6426,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z6663,(R u65 Z116 65)⟩,⟨Z962,Z4636,Z7667,Z962⟩,⟨Z1923,Z5450,Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6044,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z365,Z3764,Z6832,Z365⟩,⟨(R Z1256 u26 26),(R Z4839 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2143,(R Z5637 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6163 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4122 u20 20),Z7117,(R u76 Z593 76)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5099,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R (R Z5755 u38 38) u100 100) u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3228 u118 118),(R Z6287 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),Z4454,Z7454,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5244 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z5883,Z2594,Z2594⟩,⟨Z3395,Z6479,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3652,Z6699,(R u76 Z172 76)⟩,⟨Z1023,Z4716,Z7772,Z1023⟩,⟨Z2027,(R Z5472 u100 100),Z2027,Z2027⟩,⟨Z2885,Z6078,Z2885,Z2885⟩⟩,⟨⟨(R Z400 u88 88),Z3828,Z6880,(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R (R Z4861 u100 100) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2224 108),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6188 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,(R Z4196 u20 20),Z7157,Z618⟩,⟨Z1479,(R Z5141 u106 106),Z1479,Z1479⟩,⟨(R Z2476 u44 44),(R Z5785 u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6342 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4514 u100 100),(R (R Z7510 u88 88) u118 118),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5267 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2653,Z5960,Z2653,Z2653⟩,⟨Z3463,Z6571,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z6578,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4530,(R Z7519 u88 88),(R u79 Z757 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z5272 u20 20) u100 100),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R Z2670 u20 20),Z5967,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z190 u100 100),Z3663,Z6706,(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),(R Z4751 u20 20),(R Z7780 u118 118),(R Z1048 u22 22)⟩,⟨Z2036,(R (R Z5479 u38 38) u102 102),Z2036,Z2036⟩,⟨(R (R Z2908 u88 88) u118 118),Z6088,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z405 u88 88),Z3842,(R (R Z6903 u82 82) u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1330 90),(R Z4866 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5679 u38 38) u102 102),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3100 108),(R Z6200 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4209 u20 20),Z7171,(R u79 Z646 79)⟩,⟨Z1492,Z5146,Z1492,Z1492⟩,⟨(R u108 Z2492 108),(R (R Z5793 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3257 127),(R Z6358 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z6608,(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4574 u100 100),(R Z7553 u88 88),(R u79 Z793 79)⟩,⟨(R Z1813 u100 100),(R (R Z5294 u20 20) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),Z6002,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3704,Z6745,(R (R Z270 u22 22) u38 38)⟩,⟨Z1130,(R (R Z4774 u20 20) u100 100),Z7827,Z1130⟩,⟨(R (R Z2077 u100 100) u102 102),Z5587,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z6115 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z3876,(R Z7047 u82 82),Z455⟩,⟨Z1371,Z4896,Z1371,Z1371⟩,⟨Z2339,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R Z6226 u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,(R Z4238 u20 20),(R Z7226 u82 82),Z692⟩,⟨(R u86 Z1528 86),Z5168,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R (R Z6394 u88 88) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z6642,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z4606 u38 38) u102 102),Z7629,(R Z938 u20 20)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5437,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6028,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,(R (R Z6804 u88 88) u118 118),(R u79 Z331 79)⟩,⟨Z1190,(R Z4828 u100 100),Z1190,Z1190⟩,⟨(R Z2109 u33 33),(R Z5613 u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u90 Z3004 90),Z6144,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4016 u38 38) u102 102),(R Z7092 u88 88),(R u15 Z524 15)⟩,⟨(R u90 Z1421 90),(R Z5071 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,Z5741,Z2361,Z2361⟩,⟨Z3209,Z6262,Z3209,Z3209⟩⟩,⟨⟨Z714,Z4360,(R Z7291 u82 82),Z714⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5217 u20 20),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2543 49),(R Z5850 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6439,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z6670,(R u65 Z128 65)⟩,⟨Z969,(R Z4664 u106 106),Z7682,Z969⟩,⟨Z2002,(R (R Z5455 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6052,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z376,Z3774,Z6852,Z376⟩,⟨(R u90 Z1264 90),Z4847,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u34 Z2154 34),(R Z5653 u100 100),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3061 127),(R Z6170 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4152 u100 100),Z7124,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1440 76),(R (R Z5118 u38 38) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2401,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6294 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4474 u100 100),(R Z7494 u88 88),(R u15 Z735 15)⟩,⟨Z1627,(R (R (R Z5249 u20 20) u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2621 113),Z5931,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,Z6492,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z6587,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4545,(R Z7535 u88 88),(R u15 Z762 15)⟩,⟨Z1770,(R (R Z5276 u20 20) u100 100),Z1770,Z1770⟩,⟨Z2682,(R Z5975 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R Z6711 u118 118),(R u1 Z211 1)⟩,⟨(R u86 Z1057 86),Z4757,(R Z7785 u118 118),(R u86 Z1057 86)⟩,⟨Z2040,Z5487,Z2040,Z2040⟩,⟨Z2912,(R Z6095 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),Z3849,(R Z6953 u88 88),(R u1 Z420 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4870 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2295,Z5703,Z2295,Z2295⟩,⟨(R u108 Z3111 108),(R Z6206 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4214 u20 20) u100 100),(R Z7198 u82 82),(R u79 Z657 79)⟩,⟨Z1496,(R Z5153 u100 100),Z1496,Z1496⟩,⟨(R u108 Z2498 108),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3261 127),(R Z6368 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,Z6619,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4588 u100 100),(R Z7561 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1819 34),(R Z5303 u20 20),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2712 49),Z6007,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z275,Z3716,(R Z6755 u82 82),Z275⟩,⟨Z1142,(R Z4781 u20 20),Z7839,Z1142⟩,⟨(R Z2081 u100 100),Z5597,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2965,Z6122,Z2965,Z2965⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3882,Z7062,(R (R Z482 u12 12) u26 26)⟩,⟨Z1382,Z4901,Z1382,Z1382⟩,⟨Z2343,(R (R Z5722 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z6231 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z696,(R Z4252 u20 20),(R Z7241 u82 82),Z696⟩,⟨(R u90 Z1532 90),(R Z5176 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2531 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z6402,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R Z6647 u118 118),Z88⟩,⟨Z948,(R (R Z4612 u38 38) u102 102),Z7639,Z948⟩,⟨(R Z1897 u33 33),Z5441,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2811 63),(R Z6034 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,Z6822,(R u79 Z341 79)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4832,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2128,(R (R Z5621 u38 38) u102 102),Z2128,Z2128⟩,⟨Z3018,Z6154,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4028,Z7101,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1426 76),Z5091,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2370 u38 38),Z5748,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3216,Z6272,Z3216,Z3216⟩⟩,⟨⟨Z718,Z4365,(R Z7314 u88 88),Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5235 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5856,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3352,Z6448,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z6691,Z141⟩,⟨Z1016,Z4684,Z7702,Z1016⟩,⟨Z2009,Z5460,Z2009,Z2009⟩,⟨Z2871,Z6066,Z2871,Z2871⟩⟩,⟨⟨Z380,Z3799,Z6865,Z380⟩,⟨(R u90 Z1271 90),Z4851,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2210 u44 44),Z5657,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3071,(R Z6176 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4164 u106 106),Z7139,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1465,(R Z5128 u100 100),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5769 u100 100) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z6314,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4488 u106 106),(R Z7500 u88 88),(R u79 Z744 79)⟩,⟨Z1631,(R Z5257 u20 20),Z1631,Z1631⟩,⟨(R u113 Z2632 113),(R Z5947 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z6510,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z6594 u118 118),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4552,(R Z7539 u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1787 u33 33),(R (R (R Z5280 u20 20) u38 38) u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2691,Z5982,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z226 65),Z3689,Z6719,(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z4762,(R Z7794 u118 118),(R u86 Z1110 86)⟩,⟨Z2050,Z5499,Z2050,Z2050⟩,⟨(R u49 Z2930 49),(R Z6102 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,Z6970,(R u65 Z437 65)⟩,⟨Z1343,(R (R Z4874 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2318,(R (R Z5710 u100 100) u106 106),Z2318,Z2318⟩,⟨(R u108 Z3116 108),(R Z6211 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z669,(R (R (R Z4220 u20 20) u38 38) u102 102),(R (R Z7206 u82 82) u88 88),Z669⟩,⟨Z1503,(R (R Z5159 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6375 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R Z6624 u118 118),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z7565 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R Z5311 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6016,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3722,Z6789,(R u86 Z287 86)⟩,⟨Z1155,(R Z4803 u100 100),(R Z7851 u118 118),Z1155⟩,⟨Z2086,(R Z5601 u106 106),Z2086,Z2086⟩,⟨(R Z2987 u26 26),Z6134,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z486 76),(R Z3984 u20 20),Z7081,(R u76 Z486 76)⟩,⟨Z1392,(R Z5061 u20 20),Z1392,Z1392⟩,⟨Z2348,Z5728,Z2348,Z2348⟩,⟨Z3175,Z6242,Z3175,Z3175⟩⟩,⟨⟨Z704,(R Z4332 u100 100),(R Z7262 u82 82),Z704⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z5823,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z6416,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z6659,(R u1 Z103 1)⟩,⟨Z952,(R Z4624 u106 106),Z7657,Z952⟩,⟨(R Z1919 u102 102),Z5446,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),Z6040,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3761,(R Z6827 u118 118),Z349⟩,⟨Z1235,Z4836,Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z5628,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),Z6159,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4040,Z7112,(R u79 Z555 79)⟩,⟨(R u90 Z1431 90),(R Z5095 u106 106),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2384,Z5752,Z2384,Z2384⟩,⟨(R Z3225 u118 118),Z6282,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z723,Z4428,(R Z7404 u88 88),Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5240 u20 20) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5872,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3378,Z6470,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3645,(R Z6696 u118 118),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1020 u82 82),Z4708,Z7722,(R Z1020 u82 82)⟩,⟨Z2016,(R Z5469 u100 100),Z2016,Z2016⟩,⟨Z2882,Z6071,Z2882,Z2882⟩⟩,⟨⟨Z392,Z3817,Z6870,Z392⟩,⟨(R u90 Z1315 90),Z4857,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2218 108),Z5661,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,(R Z6182 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4186,Z7151,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1471,(R Z5138 u100 100),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5779 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6326,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4504,(R Z7506 u88 88),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),(R Z5264 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),Z5956,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z6526 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6599,(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4562 u100 100) u106 106),(R Z7548 u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,(R (R (R Z5284 u20 20) u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2697 u100 100),Z5995,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z6737,(R u65 Z237 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4767,Z7814,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2064,Z5505,Z2064,Z2064⟩,⟨(R u113 Z2946 113),Z6107,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7033,(R u65 Z447 65)⟩,⟨Z1363,(R Z4886 u106 106),Z1363,Z1363⟩,⟨Z2329,(R Z5714 u100 100),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z6220 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R (R Z4228 u20 20) u106 106),(R (R Z7211 u82 82) u88 88),Z688⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5163 u38 38) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z6386 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3582,Z6631,(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4600 u38 38) u102 102),Z7604,(R (R Z889 u22 22) u26 26)⟩,⟨Z1837,(R Z5433 u100 100),Z1837,Z1837⟩,⟨(R Z2774 u38 38),(R Z6023 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3737,(R Z6799 u88 88),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z4811,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2102,Z5606,Z2102,Z2102⟩,⟨Z2992,Z6139,Z2992,Z2992⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4006,(R Z7087 u88 88),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z5066 u20 20) u106 106),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2354,(R Z5733 u106 106),Z2354,Z2354⟩,⟨Z3196,Z6250,Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4344 u106 106),(R Z7282 u82 82),Z708⟩,⟨(R u86 Z1540 86),(R Z5211 u20 20),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2539 113),(R Z5839 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,Z6428,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z6664,(R u65 Z117 65)⟩,⟨Z964,Z4638,Z7670,Z964⟩,⟨Z1977,Z5451,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6046 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z366,Z3765,Z6835,Z366⟩,⟨(R Z1257 u26 26),(R (R Z4840 u38 38) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u34 Z2144 34),Z5638,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3050 127),(R Z6164 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4132,Z7119,(R u76 Z594 76)⟩,⟨(R u90 Z1435 90),Z5100,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2397 u106 106),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3229 u118 118),(R Z6288 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4456,Z7457,(R u15 Z730 15)⟩,⟨Z1606,(R Z5245 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z5887 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z6482,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3654,Z6700,(R u76 Z175 76)⟩,⟨Z1037,Z4718,Z7775,Z1037⟩,⟨Z2028,(R (R Z5473 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2891,Z6079,Z2891,Z2891⟩⟩,⟨⟨Z401,Z3829,(R Z6881 u118 118),Z401⟩,⟨(R u90 Z1321 90),(R Z4862 u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2229,(R (R Z5674 u38 38) u102 102),Z2229,Z2229⟩,⟨(R Z3095 u44 44),(R Z6190 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4202 u20 20),Z7159,(R u15 Z621 15)⟩,⟨Z1481,Z5142,Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R Z5786 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z6344 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4516 u100 100),(R Z7511 u88 88),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5268 u20 20) u38 38) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2655,(R Z5962 u82 82),Z2655,Z2655⟩,⟨Z3464,Z6572,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z6579,(R u1 Z5 1)⟩,⟨Z758,Z4538,(R (R Z7520 u88 88) u118 118),Z758⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5273 u20 20) u100 100),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2671 u20 20),Z5968,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z194,Z3665,Z6707,Z194⟩,⟨(R u86 Z1051 86),Z4753,Z7781,(R u86 Z1051 86)⟩,⟨Z2037,(R (R Z5480 u38 38) u102 102),Z2037,Z2037⟩,⟨(R (R Z2909 u88 88) u118 118),Z6090,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z3845,(R Z6947 u88 88),Z406⟩,⟨(R u90 Z1333 90),(R Z4867 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5693,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3105 108),(R Z6202 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4210 u20 20),(R Z7172 u118 118),(R u79 Z647 79)⟩,⟨Z1493,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1493,Z1493⟩,⟨(R u108 Z2493 108),(R (R Z5794 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3258 127),(R Z6360 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z6614,(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R Z4576 u100 100),(R Z7554 u88 88),(R u79 Z794 79)⟩,⟨(R Z1814 u100 100),(R (R Z5295 u20 20) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),Z6003,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3706,Z6747,(R (R Z271 u22 22) u38 38)⟩,⟨Z1133,(R (R (R Z4775 u20 20) u38 38) u102 102),Z7829,Z1133⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5589 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),Z6118,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z3879,(R Z7052 u82 82),Z459⟩,⟨Z1375,Z4898,Z1375,Z1375⟩,⟨Z2340,(R (R Z5719 u38 38) u102 102),Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R (R Z6227 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,(R Z4240 u20 20),(R Z7229 u82 82),Z693⟩,⟨Z1529,Z5170,Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R (R Z6395 u88 88) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z6643,(R u65 Z63 65)⟩,⟨(R Z939 u20 20),(R (R Z4608 u38 38) u102 102),Z7631,(R Z939 u20 20)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5438,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6030,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,(R Z6805 u88 88),(R u79 Z334 79)⟩,⟨Z1191,(R (R Z4829 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2121,(R (R Z5617 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u90 Z3006 90),Z6146,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4018,(R (R Z7093 u88 88) u118 118),(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),(R Z5072 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2364,Z5742,Z2364,Z2364⟩,⟨Z3210,Z6266,Z3210,Z3210⟩⟩,⟨⟨Z715,Z4361,(R (R Z7292 u82 82) u118 118),Z715⟩,⟨(R u90 Z1545 90),(R Z5218 u20 20),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5852 u106 106),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3325,Z6440,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z6671,(R u65 Z129 65)⟩,⟨Z1004,Z4676,Z7684,Z1004⟩,⟨Z2004,Z5456,Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z6054,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z3793,Z6853,Z377⟩,⟨(R u90 Z1265 90),Z4848,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u34 Z2156 34),(R (R Z5654 u38 38) u102 102),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3062 127),(R Z6171 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4153 u38 38) u102 102),Z7125,(R u76 Z602 76)⟩,⟨Z1447,(R Z5120 u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5761 u100 100) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6298,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4476 u100 100),(R Z7495 u88 88),(R u15 Z741 15)⟩,⟨Z1628,(R (R Z5251 u20 20) u106 106),Z1628,Z1628⟩,⟨(R u113 Z2622 113),Z5938,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,Z6498,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3498,Z6588,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z766 15),Z4546,(R Z7536 u88 88),(R u15 Z766 15)⟩,⟨Z1782,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1782,Z1782⟩,⟨Z2684,Z5978,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R Z6712 u118 118),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),(R Z4758 u100 100),Z7786,(R u86 Z1058 86)⟩,⟨Z2047,(R Z5491 u106 106),Z2047,Z2047⟩,⟨(R u49 Z2920 49),(R Z6096 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3854,(R Z6955 u88 88),(R u1 Z423 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4871 u38 38) u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2300,Z5704,Z2300,Z2300⟩,⟨Z3112,(R Z6207 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4216 u20 20) u100 100),(R (R Z7202 u82 82) u88 88),(R u79 Z658 79)⟩,⟨Z1497,(R Z5156 u100 100),Z1497,Z1497⟩,⟨(R u108 Z2499 108),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3263 127),(R Z6370 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z6620,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4590 u38 38) u102 102),(R (R Z7562 u88 88) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1821 34),(R Z5307 u20 20),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2719 49),Z6008,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3718,(R Z6757 u82 82),(R u86 Z276 86)⟩,⟨Z1150,(R Z4783 u20 20),Z7841,Z1150⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5598 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2968,Z6124,Z2968,Z2968⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3885,Z7067,(R (R Z483 u12 12) u26 26)⟩,⟨Z1388,Z4902,Z1388,Z1388⟩,⟨Z2344,(R (R Z5723 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6232 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,Z4318,(R Z7242 u82 82),Z697⟩,⟨(R u90 Z1533 90),Z5178,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2532 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z6406,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,Z6649,(R u1 Z91 1)⟩,⟨Z949,(R (R Z4613 u38 38) u102 102),Z7653,Z949⟩,⟨Z1911,Z5442,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6035 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,Z6823,(R u79 Z343 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4833,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z5622 u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6155,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4034,Z7106,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1427,(R Z5092 u100 100),Z1427,Z1427⟩,⟨(R Z2372 u38 38),Z5749,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3219,Z6278,Z3219,Z3219⟩⟩,⟨⟨Z719,Z4368,(R Z7316 u88 88),Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5236 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z5857,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,Z6458,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3641,Z6692,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4692,Z7712,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2010,Z5462,Z2010,Z2010⟩,⟨Z2872,Z6067,Z2872,Z2872⟩⟩,⟨⟨Z383,Z3810,Z6866,Z383⟩,⟨Z1277,(R Z4852 u106 106),Z1277,Z1277⟩,⟨(R Z2212 u44 44),Z5658,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3073,(R (R Z6178 u82 82) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4172,Z7141,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1468,(R (R Z5129 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5772 u100 100) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z6316,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4498,(R Z7503 u88 88),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),(R (R Z5258 u20 20) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),Z5951,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z6518,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z6595 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z7543 u88 88),(R u79 Z786 79)⟩,⟨(R Z1788 u33 33),(R (R (R Z5281 u20 20) u38 38) u102 102),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2694 u100 100),Z5984,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,Z6722,(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4764,Z7795,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2051 u38 38),Z5501,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6103 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z6979,(R u65 Z440 65)⟩,⟨Z1345,(R (R Z4875 u38 38) u102 102),Z1345,Z1345⟩,⟨Z2326,(R Z5711 u100 100),Z2326,Z2326⟩,⟨(R u108 Z3117 108),(R Z6212 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z671,(R Z4222 u20 20),(R (R Z7207 u82 82) u88 88),Z671⟩,⟨Z1504,(R (R Z5160 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z6378 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3572,Z6626,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4596 u38 38) u102 102) u106 106),(R (R Z7566 u88 88) u118 118),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u34 Z1830 34),(R Z5312 u20 20),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2744 113),Z6018,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3724,(R Z6794 u88 88),(R u86 Z290 86)⟩,⟨Z1167,(R (R Z4804 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2089,Z5602,Z2089,Z2089⟩,⟨(R Z2989 u26 26),Z6135,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3992,(R Z7083 u88 88),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1393,(R Z5062 u20 20),Z1393,Z1393⟩,⟨Z2349,Z5730,Z2349,Z2349⟩,⟨Z3177,Z6244,Z3177,Z3177⟩⟩,⟨⟨Z705,(R (R Z4334 u38 38) u102 102),(R Z7272 u82 82),Z705⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5190,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2536 113),Z5824,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z6423,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z6660,(R u1 Z104 1)⟩,⟨Z960,Z4628,(R Z7658 u118 118),Z960⟩,⟨(R Z1920 u102 102),(R Z5447 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),Z6042,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3762,Z6828,Z353⟩,⟨Z1247,Z4837,Z1247,Z1247⟩,⟨Z2135,(R Z5634 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6160,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4042,Z7114,(R u79 Z556 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5096,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2390,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2390,Z2390⟩,⟨Z3226,Z6283,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4434 u38 38) u102 102),(R Z7410 u88 88),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5241 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z5879,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z6472,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3647,Z6697,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1021 u88 88),Z4710,Z7727,(R Z1021 u88 88)⟩,⟨Z2024,(R Z5470 u100 100),Z2024,Z2024⟩,⟨Z2883,Z6072,Z2883,Z2883⟩⟩,⟨⟨Z394,Z3823,Z6873,Z394⟩,⟨(R u90 Z1317 90),Z4858,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2219 108),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),(R Z6184 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4188,Z7154,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1473,(R (R Z5139 u38 38) u102 102),Z1473,Z1473⟩,⟨Z2454,(R Z5783 u100 100),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z6334,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R Z7508 u88 88),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),(R Z5265 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2645,Z5958,Z2645,Z2645⟩,⟨Z3458,Z6530,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z6600,(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4564 u100 100) u106 106),(R Z7549 u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1809,(R (R Z5285 u20 20) u106 106),Z1809,Z1809⟩,⟨(R Z2698 u100 100),Z5996,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z6739,(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4769 u20 20),Z7819,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2065,Z5506,Z2065,Z2065⟩,⟨(R u113 Z2947 113),Z6108,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R (R Z7039 u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1366,Z4890,Z1366,Z1366⟩,⟨Z2330,(R Z5715 u100 100),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z6222 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R Z4230 u20 20),(R (R Z7212 u82 82) u88 88),Z689⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5164 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z5806 u38 38) u102 102),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3271 63),(R Z6387 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z6632,(R u1 Z43 1)⟩,⟨Z917,(R (R Z4601 u38 38) u102 102),Z7611,Z917⟩,⟨(R Z1843 u44 44),(R (R Z5434 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2775 u22 22),(R Z6024 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3738,(R Z6800 u88 88),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z4812,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2104 u33 33),Z5607,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u90 Z2995 90),Z6140,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4008,(R Z7088 u88 88),(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5068 u20 20),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2355,(R Z5734 u106 106),Z2355,Z2355⟩,⟨Z3197,Z6252,Z3197,Z3197⟩⟩,⟨⟨Z711,Z4348,(R Z7287 u82 82),Z711⟩,⟨(R u86 Z1541 86),(R (R Z5212 u20 20) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2540 113),(R Z5843 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z6434,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z6666 u118 118),(R u65 Z118 65)⟩,⟨Z965,Z4640,Z7674,Z965⟩,⟨Z1978,Z5452,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6047 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z369,Z3769,Z6836,Z369⟩,⟨(R Z1259 u26 26),Z4841,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u34 Z2145 34),Z5639,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3051 127),Z6166,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4142,Z7120,(R u108 (R u76 Z595 76) 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5101,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2398 u102 102),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),Z6290,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4460,Z7475,(R u15 Z731 15)⟩,⟨Z1617,(R Z5246 u20 20),Z1617,Z1617⟩,⟨(R u49 Z2597 49),Z5903,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z6483,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3656,(R Z6702 u118 118),(R u76 Z178 76)⟩,⟨(R Z1044 u22 22),Z4720,Z7776,(R Z1044 u22 22)⟩,⟨Z2029,(R (R (R Z5474 u38 38) u102 102) u106 106),Z2029,Z2029⟩,⟨Z2902,Z6080,Z2902,Z2902⟩⟩,⟨⟨(R Z402 u88 88),Z3830,Z6882,(R Z402 u88 88)⟩,⟨(R u90 Z1324 90),(R Z4863 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2230,(R (R Z5676 u38 38) u102 102),Z2230,Z2230⟩,⟨(R Z3096 u44 44),(R Z6192 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4204 u20 20),Z7162,(R u15 Z622 15)⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨Z2478,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z6346,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4518 u38 38) u102 102),(R Z7515 u88 88),(R u79 Z753 79)⟩,⟨(R u34 Z1727 34),(R (R Z5269 u20 20) u100 100),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨Z2658,(R Z5963 u82 82),Z2658,Z2658⟩,⟨Z3465,Z6575,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z6580,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4540,(R Z7532 u88 88),(R u15 Z760 15)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z5274 u20 20) u100 100),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2678,Z5970,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3668,Z6708,(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),Z4755,Z7783,(R u86 Z1052 86)⟩,⟨Z2038,Z5484,Z2038,Z2038⟩,⟨(R Z2910 u88 88),Z6092,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R Z6948 u88 88),(R u1 Z414 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z4868 u38 38) u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5694,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3108,(R Z6203 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),(R Z4212 u20 20),(R (R Z7174 u82 82) u88 88),(R u79 Z648 79)⟩,⟨Z1494,(R Z5149 u100 100),Z1494,Z1494⟩,⟨Z2494,(R (R Z5795 u38 38) u102 102),Z2494,Z2494⟩,⟨(R u127 Z3259 127),(R Z6366 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z6615,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4578 u100 100),(R (R Z7555 u88 88) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z5296 u20 20) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6004,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3710,(R (R Z6750 u82 82) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1136,(R (R Z4777 u20 20) u106 106),Z7831,Z1136⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5591 u106 106),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),Z6119,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3880,(R Z7054 u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1376,Z4899,Z1376,Z1376⟩,⟨Z2341,(R (R Z5720 u38 38) u102 102),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z6228 u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,(R Z4242 u20 20),(R Z7234 u82 82),Z694⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨(R u113 Z2529 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z6398 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z6644,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z4609 u38 38) u102 102),(R Z7632 u118 118),(R Z940 u20 20)⟩,⟨(R (R Z1894 u33 33) u38 38),Z5439,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2806,Z6031,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3746,Z6817,(R u79 Z335 79)⟩,⟨Z1192,Z4830,Z1192,Z1192⟩,⟨Z2122,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2122,Z2122⟩,⟨(R u90 Z3009 90),Z6147,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4020,(R Z7094 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5089,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2367,Z5743,Z2367,Z2367⟩,⟨Z3213,Z6268,Z3213,Z3213⟩⟩,⟨⟨Z716,Z4362,(R Z7308 u88 88),Z716⟩,⟨(R u86 Z1546 86),(R Z5219 u20 20),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2545 49),Z5853,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z6442 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z6672,(R u65 Z130 65)⟩,⟨Z1005,Z4678,(R Z7685 u118 118),Z1005⟩,⟨Z2006,(R Z5457 u106 106),Z2006,Z2006⟩,⟨Z2855,Z6058,Z2855,Z2855⟩⟩,⟨⟨Z378,Z3794,(R Z6854 u118 118),Z378⟩,⟨(R u90 Z1267 90),(R Z4849 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2159 u44 44),Z5655,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6172 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4154 u38 38) u102 102),(R Z7126 u118 118),(R u76 Z603 76)⟩,⟨Z1452,Z5123,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5762 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6302,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4478 u38 38) u102 102),(R Z7498 u88 88),(R u79 Z742 79)⟩,⟨Z1629,(R Z5255 u20 20),Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z5939,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,Z6500,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z6590,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4548,(R (R Z7537 u88 88) u118 118),(R u15 Z767 15)⟩,⟨Z1783,(R (R (R (R Z5278 u20 20) u38 38) u102 102) u106 106),Z1783,Z1783⟩,⟨Z2686,Z5979,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z6714 u82 82),(R u65 Z221 65)⟩,⟨(R u86 Z1059 86),(R (R Z4759 u38 38) u102 102),Z7791,(R u86 Z1059 86)⟩,⟨Z2048,Z5497,Z2048,Z2048⟩,⟨(R u49 Z2921 49),Z6098,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R Z6956 u88 88),(R u1 Z426 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z4872 u38 38) u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2303,(R (R (R Z5708 u38 38) u100 100) u102 102),Z2303,Z2303⟩,⟨(R u108 Z3113 108),(R Z6208 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4217 u20 20) u38 38) u102 102),(R (R Z7203 u82 82) u88 88),(R u79 Z659 79)⟩,⟨Z1499,(R (R Z5157 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2504,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2504,Z2504⟩,⟨Z3264,(R Z6372 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R Z6622 u118 118),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4592 u38 38) u102 102),(R Z7563 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1822 34),(R Z5308 u20 20),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2738 113),Z6014,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3719,(R Z6761 u82 82),(R u86 Z281 86)⟩,⟨Z1153,Z4800,(R Z7849 u118 118),Z1153⟩,⟨Z2083,(R (R Z5599 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2977,Z6126,Z2977,Z2977⟩⟩,⟨⟨(R Z484 u26 26),Z3886,(R Z7068 u88 88),(R Z484 u26 26)⟩,⟨Z1389,Z4903,Z1389,Z1389⟩,⟨Z2345,(R (R Z5724 u38 38) u102 102),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6234,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z702,Z4320,(R Z7258 u82 82),Z702⟩,⟨(R u86 Z1534 86),Z5179,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2533 113),(R Z5817 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),Z6414,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,Z6652,(R u1 Z92 1)⟩,⟨Z950,(R (R Z4616 u38 38) u102 102),Z7654,Z950⟩,⟨Z1912,Z5443,Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R Z6036 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,Z6825,(R u79 Z344 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4834,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2131 u106 106),(R (R Z5623 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6156,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4036,Z7107,(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),(R (R Z5093 u38 38) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2377,Z5750,Z2377,Z2377⟩,⟨Z3222,Z6279,Z3222,Z3222⟩⟩,⟨⟨Z720,Z4424,Z7331,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5237 u20 20) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5869,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3359,Z6460,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3642,(R Z6694 u118 118),(R Z163 u12 12)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4696,Z7715,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2013,Z5463,Z2013,Z2013⟩,⟨Z2875,Z6068,Z2875,Z2875⟩⟩,⟨⟨Z386,Z3813,(R Z6867 u118 118),Z386⟩,⟨Z1280,Z4853,Z1280,Z1280⟩,⟨(R Z2214 u44 44),Z5659,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3075,(R (R Z6179 u82 82) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u76 Z608 76),Z4176,Z7142,(R u76 Z608 76)⟩,⟨Z1469,Z5130,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5773 u100 100) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6318,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4500,(R Z7504 u88 88),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5259 u20 20) u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),Z5954,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z6519,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z6596 u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z7545 u88 88),(R u79 Z787 79)⟩,⟨(R Z1789 u33 33),(R (R (R Z5282 u20 20) u38 38) u102 102),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2695,Z5986,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z6728,(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4765,Z7802,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2052 u38 38),Z5503,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6104 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7006,(R u65 Z441 65)⟩,⟨Z1355,Z4881,Z1355,Z1355⟩,⟨Z2327,(R Z5712 u100 100),Z2327,Z2327⟩,⟨Z3119,(R Z6218 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z677,(R Z4224 u20 20),(R (R Z7208 u82 82) u88 88),Z677⟩,⟨Z1510,(R (R Z5161 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z6379 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z6628,(R u1 Z40 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4597 u38 38) u102 102),Z7577,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u34 Z1831 34),Z5431,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2745 113),Z6019,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3733,(R Z6797 u88 88),(R Z295 u102 102)⟩,⟨Z1168,(R Z4806 u106 106),Z1168,Z1168⟩,⟨Z2095,Z5604,Z2095,Z2095⟩,⟨(R Z2990 u26 26),Z6136,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z3998,(R Z7084 u88 88),(R u90 Z491 90)⟩,⟨Z1394,(R (R Z5063 u20 20) u100 100),Z1394,Z1394⟩,⟨Z2351,Z5731,Z2351,Z2351⟩,⟨Z3194,Z6246,Z3194,Z3194⟩⟩,⟨⟨Z706,(R (R Z4336 u38 38) u102 102),(R Z7274 u82 82),Z706⟩,⟨(R u90 Z1538 90),(R Z5209 u20 20),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z6424,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z6662,(R u65 Z115 65)⟩,⟨Z961,Z4634,Z7659,Z961⟩,⟨(R Z1922 u102 102),Z5448,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),Z6043,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z356,Z3763,Z6830,Z356⟩,⟨Z1248,Z4838,Z1248,Z1248⟩,⟨(R u34 Z2141 34),(R Z5635 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3045 127),(R Z6162 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4044,Z7115,(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z5098,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3227 u118 118),(R Z6286 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4436 u38 38) u102 102),Z7422,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5243 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z5882,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3392,Z6478,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3651,Z6698,(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4712,Z7770,(R (R Z1022 u82 82) u88 88)⟩,⟨Z2025,(R Z5471 u100 100),Z2025,Z2025⟩,⟨Z2884,Z6075,Z2884,Z2884⟩⟩,⟨⟨Z397,Z3826,Z6878,Z397⟩,⟨(R u90 Z1318 90),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2223 108),(R Z5671 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,(R Z6186 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z612 76),(R Z4194 u20 20),Z7155,(R u76 Z612 76)⟩,⟨Z1478,Z5140,Z1478,Z1478⟩,⟨(R Z2475 u44 44),(R Z5784 u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),Z6338,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4512,(R Z7509 u88 88),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5266 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z5959,Z2647,Z2647⟩,⟨Z3460,Z6570,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z6603,(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4568 u100 100),(R (R Z7550 u88 88) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1810,(R (R Z5292 u20 20) u106 106),Z1810,Z1810⟩,⟨(R Z2699 u100 100),Z5999,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,Z6741,(R u65 Z239 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4772 u20 20),Z7820,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2066,Z5507,Z2066,Z2066⟩,⟨(R u113 Z2952 113),Z6110,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R Z7042 u82 82),(R u65 Z450 65)⟩,⟨Z1367,Z4892,Z1367,Z1367⟩,⟨Z2331,(R Z5716 u100 100),Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z6223 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R Z4232 u20 20),(R (R (R Z7213 u82 82) u88 88) u118 118),Z690⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5165 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z6390 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3587,Z6639,(R u34 (R u1 Z44 1) 34)⟩,⟨Z934,(R (R Z4602 u38 38) u102 102),Z7617,Z934⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z6026,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R Z6802 u88 88),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z4826,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2105 u33 33),(R (R (R Z5608 u38 38) u100 100) u102 102),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u90 Z2998 90),Z6142,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4012 u100 100),(R Z7089 u88 88),(R u90 Z502 90)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5069 u20 20),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2358,(R Z5735 u106 106),Z2358,Z2358⟩,⟨Z3200,Z6258,Z3200,Z3200⟩⟩,⟨⟨Z712,Z4356,(R Z7289 u82 82),Z712⟩,⟨Z1542,(R (R (R Z5213 u20 20) u38 38) u102 102),Z1542,Z1542⟩,⟨Z2541,(R Z5844 u106 106),Z2541,Z2541⟩,⟨Z3320,Z6435,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z6667 u118 118),(R u65 Z126 65)⟩,⟨Z966,(R Z4652 u106 106),Z7675,Z966⟩,⟨Z1989,Z5453,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6050,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,Z3771,Z6849,Z372⟩,⟨(R Z1260 u26 26),Z4845,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2146,Z5647,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6167,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4146,Z7121,(R u76 Z599 76)⟩,⟨(R u76 Z1437 76),Z5115,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z6291,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4468,Z7485,(R u15 Z732 15)⟩,⟨Z1623,(R Z5247 u20 20),Z1623,Z1623⟩,⟨(R u49 Z2598 49),Z5907,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6486 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3660,(R Z6703 u118 118),(R u76 Z181 76)⟩,⟨(R Z1045 u22 22),Z4724,Z7778,(R Z1045 u22 22)⟩,⟨Z2030,(R (R Z5477 u38 38) u102 102),Z2030,Z2030⟩,⟨(R Z2906 u118 118),Z6086,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3831,(R Z6887 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1326 90),(R Z4864 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2241,(R (R Z5677 u38 38) u102 102),Z2241,Z2241⟩,⟨(R Z3097 u44 44),(R Z6198 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4206 u20 20),Z7167,(R u15 Z634 15)⟩,⟨Z1490,Z5144,Z1490,Z1490⟩,⟨(R Z2479 u44 44),(R (R Z5790 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),(R Z6350 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4520 u38 38) u102 102),(R Z7516 u88 88),(R u79 Z754 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R (R Z5270 u20 20) u100 100) u106 106),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2664,(R Z5964 u82 82),Z2664,Z2664⟩,⟨Z3467,Z6576,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38655 ok38655)
