import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666003643397701648) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 8855419057754612645974) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906676901) (lf 7231889378995314442276) (lf 15906676901) (lf 15906676901)) (lf 3473719)) (node (node (lf 900799099506311300) (lf 810733698323677212) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2039991) (lf 666607512983797768) (lf 2039991) (lf 2039991)) (node (lf 16175194287) (lf 9003074050948594499626) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 810733704834072708) (lf 1080963973643681832) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 110514274869385) (lf 9002920909869565952008) (lf 110514274869385) (lf 110514274869385)) (lf 66528440393833) (lf 113260637044780)) (node (node (lf 2214830105) (lf 819750795330633774) (lf 2214830105) (lf 2214830105)) (node (lf 16577650899) (lf 1098987168514752524) (lf 16577650899) (lf 16577650899)) (lf 3178761) (lf 927820693310210064))) (node (node (node (lf 1597575) (lf 131948911853592) (lf 1597575) (lf 1597575)) (node (lf 1974417) (lf 93464864047116) (lf 1974417) (lf 1974417)) (node (lf 1108016365720617126) (lf 7453367401470543560740) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293509)) (node (node (lf 1946296333) (lf 7896026204447548293148) (lf 1946296333) (lf 1946296333)) (node (lf 1126002723126591642) (lf 6567707497755597504520) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852679219) (lf 1098986069003108412) (lf 7852679219) (lf 7852679219)) (lf 3359103)) (node (node (lf 13745439023113) (lf 1080977167783411752) (lf 13745439023113) (lf 13745439023113)) (node (lf 614469) (lf 1098959680723648524) (lf 614469) (lf 614469)) (lf 16980599019) (lf 109964250480692)) (node (node (lf 88255274378863047984037892) (lf 1116991671688134708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16846119123) (lf 7453223277486374420500) (lf 16846119123) (lf 16846119123)) (lf 3375385) (lf 810727101253877776))) (node (node (node (lf 4630814725) (lf 102260219002904) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 81370840555540) (lf 1482805) (lf 1482805)) (node (lf 15906726059) (lf 9002812839971183280166) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 13892706443) (lf 9150666010240467468316) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 8707601867903835865096) (lf 516143) (lf 516143)) (node (lf 68727597867061) (lf 1062957271447568452) (lf 68727597867061) (lf 68727597867061)) (lf 89620666875928)) (node (node (lf 12550627467) (lf 109962840096812) (lf 12550627467) (lf 12550627467)) (node (lf 131405532684431) (lf 945847186716147724) (lf 131405532684431) (lf 131405532684431)) (lf 14020102025499227553852) (lf 13423370324)) (node (node (lf 8486322024707295297670) (lf 1080973874214862906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 876647) (lf 801722104512135188) (lf 876647) (lf 876647)) (lf 3178789) (lf 963849490866208784))) (node (node (node (lf 13355786375) (lf 1135024762163740696) (lf 13355786375) (lf 13355786375)) (node (lf 16443154597) (lf 107759119622212) (lf 16443154597) (lf 16443154597)) (node (lf 1135039063399416036) (lf 1062940778773151782) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309929)) (node (node (lf 14161191059) (lf 927837185984806952) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 7748434226463977652232) (lf 1630279) (lf 1630279)) (lf 1135041812513980596) (lf 1116999920441557020)) (node (node (lf 10537361557) (lf 13422460972) (lf 10537361557) (lf 10537361557)) (node (lf 1089990970954113218) (lf 1098976173398310924) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2056439) (lf 981902379597906006)) (node (node (lf 1053937981793255562) (lf 1135026966287581274) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1990851) (lf 7748542319452104507412) (lf 1990851) (lf 1990851)) (lf 3457325) (lf 837748701165731856)))) (node (node (node (node (lf 90119) (lf 85764859985944) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 9298276023513268551766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1099008066820014244) (lf 9002776810074652622884) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391803)) (node (node (lf 1138699) (lf 963856087935975452) (lf 1138699) (lf 1138699)) (node (lf 33539064487979) (lf 801715503818178568) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911023) (lf 1062947375842558002) (lf 16040911023) (lf 16040911023)) (lf 3449251)) (node (node (lf 810733704834072708) (lf 102260219002920) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663051) (lf 9003074032256896827400) (lf 1663051) (lf 1663051)) (lf 1693423836756623464) (lf 136350381572140)) (node (node (lf 319523) (lf 1080959575597416494) (lf 319523) (lf 319523)) (node (lf 16577650839) (lf 1098989367538040844) (lf 16577650839) (lf 16577650839)) (lf 3244301) (lf 1080943082922508304))) (node (node (node (lf 1335443) (lf 13422133272) (lf 1335443) (lf 1335443)) (node (lf 32439284424723) (lf 107758515421196) (lf 32439284424723) (lf 32439284424723)) (node (lf 13282196226605860044900) (lf 9002893903664964468772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260743)) (node (node (lf 1171471) (lf 981894680399265820) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 7453151213295266594824) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443662547) (lf 115455700910140) (lf 16443662547) (lf 16443662547)) (lf 3506559)) (node (node (lf 1261025489527685128) (lf 136347495596072) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5033730061) (lf 90163980304396) (lf 5033730061) (lf 5033730061)) (lf 16846315707) (lf 981884785264377910)) (node (node (lf 125356406513826) (lf 9150548929844295155764) (lf 125356406513826) (lf 125356406513826)) (node (lf 138003407855771) (lf 9002749779680795328532) (lf 138003407855771) (lf 138003407855771)) (lf 3490073) (lf 927820693310341136))) (node (node (node (lf 11074183301) (lf 136352864600088) (lf 11074183301) (lf 11074183301)) (node (lf 29140480991253) (lf 909817291058266148) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846250155) (lf 1062940778772791334) (lf 16846250155) (lf 16846250155)) (lf 3359067)) (node (node (lf 1187857) (lf 98959536521256) (lf 1187857) (lf 1187857)) (node (lf 680003) (lf 747672308961034248) (lf 680003) (lf 680003)) (node (lf 112434676557187077582258228) (lf 1098987168515031110) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 102265520603160)) (node (node (lf 1286173) (lf 109963242799148) (lf 1286173) (lf 1286173)) (node (lf 130855776862350) (lf 801734195516096524) (lf 130855776862350) (lf 130855776862350)) (lf 16980599021) (lf 131954818703472)) (node (node (lf 57727112224777) (lf 981897981886939214) (lf 57727112224777) (lf 57727112224777)) (node (lf 1892581) (lf 909808493555843092) (lf 1892581) (lf 1892581)) (lf 3309861) (lf 783705505637187600))) (node (node (node (lf 13355901063) (lf 85764860084252) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 909835982755938374) (lf 65424633258023) (lf 65424633258023)) (node (lf 138554371817700) (lf 9002812842170206535722) (lf 138554371817700) (lf 138554371817700)) (lf 3285391)) (node (node (lf 14161240211) (lf 837768490630152232) (lf 14161240211) (lf 14161240211)) (node (lf 12027736550504384708614) (lf 74773770502152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986667575) (lf 95668450738216)) (node (node (lf 778273) (lf 138551887888428) (lf 778273) (lf 778273)) (node (lf 64327135158341) (lf 115454224334860) (lf 64327135158341) (lf 64327135158341)) (lf 8658067577) (lf 1117012567442522202)) (node (node (lf 24741897609229) (lf 963883575726997582) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315726437) (lf 1062930883168501780) (lf 7315726437) (lf 7315726437)) (lf 3408175) (lf 1080973871396290576)))) (node (node (node (node (lf 1106053) (lf 1116978477548142616) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 74773166522376) (lf 11745419407) (lf 11745419407)) (node (lf 7047274567) (lf 8707664933691781955620) (lf 7047274567) (lf 7047274567)) (lf 3178813)) (node (node (lf 5033517067) (lf 1134992876326191132) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550600218) (lf 909801896485683208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129856946281) (lf 9002902918560800620594) (lf 62129856946281) (lf 62129856946281)) (lf 3219847)) (node (node (lf 5838675991) (lf 113263120072744) (lf 5838675991) (lf 5838675991)) (node (lf 58829174300683) (lf 801722100888010764) (lf 58829174300683) (lf 58829174300683)) (lf 2040055) (lf 837765199141748782)) (node (node (lf 1368227) (lf 981894682009878580) (lf 1368227) (lf 1368227)) (node (lf 16711868617) (lf 129749620686860) (lf 16711868617) (lf 16711868617)) (lf 3440913) (lf 702640709660016656))) (node (node (node (lf 872488965) (lf 136347495268376) (lf 872488965) (lf 872488965)) (node (lf 102816619602099) (lf 6980100108) (lf 102816619602099) (lf 102816619602099)) (node (lf 7315742795) (lf 9002956954059747770404) (lf 7315742795) (lf 7315742795)) (lf 3293521)) (node (node (lf 5301723147) (lf 7896134290838605381660) (lf 5301723147) (lf 5301723147)) (node (lf 68723570810925) (lf 9002677715489687502856) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846315731) (lf 8707755023276515573828) (lf 16846315731) (lf 16846315731)) (lf 89619861700624)) (node (node (lf 6107144219) (lf 1135024762163740712) (lf 6107144219) (lf 6107144219)) (node (lf 892941) (lf 945846087204503564) (lf 892941) (lf 892941)) (lf 9298289549712696230074) (lf 927848738104918074)) (node (node (lf 30239321546759) (lf 9298239976024551850036) (lf 30239321546759) (lf 30239321546759)) (node (lf 1794205) (lf 7231871355800711905300) (lf 1794205) (lf 1794205)) (lf 3473693) (lf 1080943082922639376))) (node (node (node (lf 1006706695) (lf 117653516222488) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299813) (lf 1098968476817285156) (lf 64325524299813) (lf 64325524299813)) (node (lf 68726792478765) (lf 882796793409601574) (lf 68726792478765) (lf 68726792478765)) (lf 3514795)) (node (node (lf 9731956873) (lf 113254932512808) (lf 9731956873) (lf 9731956873)) (node (lf 1728707) (lf 6567806576947399835656) (lf 1728707) (lf 1728707)) (node (lf 139104933028083) (lf 1098989367538286666) (lf 139104933028083) (lf 139104933028083)) (lf 138549404860440)) (node (node (lf 33537319477269) (lf 981883680853491756) (lf 33537319477269) (lf 33537319477269)) (node (lf 925713) (lf 945849385739436044) (lf 925713) (lf 925713)) (lf 1056879) (lf 113262784577614)) (node (node (lf 32438613270539) (lf 131954818023508) (lf 32438613270539) (lf 32438613270539)) (node (lf 1876131) (lf 1098959680723976212) (lf 1876131) (lf 1876131)) (lf 3309863) (lf 7896017190651223769104))) (node (node (node (lf 22541666164743) (lf 109961632088092) (lf 22541666164743) (lf 22541666164743)) (node (lf 12282388647) (lf 1098987168514957382) (lf 12282388647) (lf 12282388647)) (node (lf 7584211047) (lf 1098971775351881770) (lf 7584211047) (lf 7584211047)) (lf 3457393)) (node (node (lf 46731190542357) (lf 963869282075574312) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023060679) (lf 7748515291257270468616) (lf 127008023060679) (lf 127008023060679)) (lf 16712130743) (lf 119857706909736)) (node (node (lf 188431) (lf 1080981565829988396) (lf 188431) (lf 188431)) (node (lf 1531287650685304900) (lf 891820483057057804) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3187075) (lf 1135039058432458864)) (node (node (lf 59926403964941) (lf 9150666037728258162766) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852630117) (lf 6567788577942053109796) (lf 7852630117) (lf 7852630117)) (lf 3162419) (lf 9150512881256066826256)))) (node (node (node (node (lf 1597573) (lf 13422100504) (lf 1597573) (lf 1597573)) (node (lf 1071952929991475342) (lf 1062924286098661384) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040911015) (lf 90166933291044) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 13624369291) (lf 810733700471226396) (lf 13624369291) (lf 13624369291)) (node (lf 102816283967642) (lf 1098953083653816328) (lf 102816283967642) (lf 102816283967642)) (node (lf 16175194349) (lf 9003074055346641010738) (lf 16175194349) (lf 16175194349)) (lf 3441021)) (node (node (lf 12282159239) (lf 136352864600104) (lf 12282159239) (lf 12282159239)) (node (lf 981897982089117834) (lf 909808493555515404) (lf 981897982089117834) (lf 981897982089117834)) (lf 8389615707) (lf 1116988376039227438)) (node (node (lf 29140078370853) (lf 8855364995867386429492) (lf 29140078370853) (lf 29140078370853)) (node (lf 12765696389844703002698) (lf 6272631656766815633428) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195157) (lf 8855139796094808195088))) (node (node (node (lf 1409392645) (lf 1080962874132037656) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273753084066) (lf 882786897200971796) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7181262891) (lf 765703200144965670) (lf 7181262891) (lf 7181262891)) (lf 3293523)) (node (node (lf 9731956871) (lf 8043744272225569259548) (lf 9731956871) (lf 9731956871)) (node (lf 95509714816837451367415836) (lf 738665109706276872) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2007157) (lf 8707773037675025088580) (lf 2007157) (lf 2007157)) (lf 79170474631184)) (node (node (lf 12550643867) (lf 1117024657037197352) (lf 12550643867) (lf 12550643867)) (node (lf 5302181903) (lf 765703198936973324) (lf 5302181903) (lf 5302181903)) (lf 68727329366077) (lf 1116999922454822970)) (node (node (lf 819750800901554310) (lf 1080963973643927606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 778331) (lf 9002758786880050085908) (lf 778331) (lf 778331)) (lf 3408159) (lf 819734300642869264))) (node (node (node (lf 4765048839) (lf 138546787287064) (lf 4765048839) (lf 4765048839)) (node (lf 12148170901) (lf 129749620613180) (lf 12148170901) (lf 12148170901)) (node (lf 8389500973) (lf 8707755006783841157158) (lf 8389500973) (lf 8389500973)) (lf 3309923)) (node (node (lf 5570453523) (lf 131948911886376) (lf 5570453523) (lf 5570453523)) (node (lf 125357748953282) (lf 8707628889501600137224) (lf 125357748953282) (lf 125357748953282)) (lf 1135043461982863588) (lf 810737553593761820)) (node (node (lf 10478020867438799962132) (lf 109963377033260) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 102158438020456222141603906) (lf 97860561813516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1007711) (lf 136352529055828)) (node (node (lf 102816082649227) (lf 1117010368754810966) (lf 102816082649227) (lf 102816082649227)) (node (lf 1892515) (lf 9002893894868871446548) (lf 1892515) (lf 1892515)) (lf 3244331) (lf 9297969740255699828752))) (node (node (node (lf 110510650499207) (lf 981870486713860124) (lf 110510650499207) (lf 110510650499207)) (node (lf 16577388711) (lf 1062964968028889170) (lf 16577388711) (lf 16577388711)) (node (lf 110620845065368920025317422) (lf 882798992432857130) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3228021)) (node (node (lf 83418980840614172431630340) (lf 1135006070465789992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8486430125394151096454) (lf 9002902895471056437256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577781943) (lf 95668450738220)) (node (node (lf 1269911) (lf 1135039055815114796) (lf 1269911) (lf 1269911)) (node (lf 12617996332616565440534) (lf 1062957271447273484) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3285391) (lf 79167521751056)) (node (node (lf 59927477723149) (lf 1135024762163740756) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852564517) (lf 7453232293481722200100) (lf 7852564517) (lf 7852564517)) (lf 3309875) (lf 1134986279256752144))))) (node (node (node (node (node (lf 90117) (lf 9298239956233342550032) (lf 90117) (lf 90117)) (node (lf 11142112669538808283150) (lf 9150566962934502342742) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443547845) (lf 7748398213060121411620) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 109960357789828) (lf 109961632120860) (lf 109960357789828) (lf 109960357789828)) (node (lf 2039989) (lf 738665108095467528) (lf 2039989) (lf 2039989)) (node (lf 16040943823) (lf 882803388063383602) (lf 16040943823) (lf 16040943823)) (lf 3375481)) (node (node (lf 85771907383428) (lf 1135007169977434152) (lf 85771907383428) (lf 85771907383428)) (node (lf 13490512009) (lf 9002956938666584981512) (lf 13490512009) (lf 13490512009)) (lf 13872528070710259515496) (lf 117658683621420)) (node (node (lf 2214830097) (lf 109962840408110) (lf 2214830097) (lf 2214830097)) (node (lf 14430134423) (lf 945866977925742604) (lf 14430134423) (lf 14430134423)) (lf 3211529) (lf 79170474541072))) (node (node (node (lf 1204363) (lf 136347495235608) (lf 1204363) (lf 1204363)) (node (lf 16107552912) (lf 97862910623756) (lf 16107552912) (lf 16107552912)) (node (lf 66527500754985) (lf 7748515306650433257508) (lf 66527500754985) (lf 66527500754985)) (lf 3342661)) (node (node (lf 3020038157) (lf 900822190524940316) (lf 3020038157) (lf 3020038157)) (node (lf 33539064504365) (lf 666607515668217864) (lf 33539064504365) (lf 33539064504365)) (node (lf 7718199347) (lf 1062958370958917692) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 18143619751945) (lf 1117005965339246632) (lf 18143619751945) (lf 18143619751945)) (node (lf 893003) (lf 747687700647411724) (lf 893003) (lf 893003)) (lf 16980599003) (lf 1135006073083625524)) (node (node (lf 88255274414891845003001860) (lf 1135006070466052148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16846119115) (lf 7748371182666264117268) (lf 16846119115) (lf 16846119115)) (lf 3408153) (lf 819734300642836496))) (node (node (node (lf 10000343173) (lf 13422460952) (lf 10000343173) (lf 10000343173)) (node (lf 33538661834789) (lf 1062930883168428052) (lf 33538661834789) (lf 33538661834789)) (node (lf 16040943819) (lf 882796790993616934) (lf 16040943819) (lf 16040943819)) (lf 3408215)) (node (node (lf 13892706439) (lf 9298239962830412316700) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 9002749773083725561864) (lf 565315) (lf 565315)) (node (lf 66528306045013) (lf 1098986069003403332) (lf 66528306045013) (lf 66528306045013)) (lf 10939105304)) (node (node (lf 14698111115) (lf 95663149137964) (lf 14698111115) (lf 14698111115)) (node (lf 130855776895174) (lf 91266444738572) (lf 130855776895174) (lf 130855776895174)) (lf 14020102025498824900668) (lf 117661167542358)) (node (node (lf 22542605918217) (lf 1135017069743407162) (lf 22542605918217) (lf 22542605918217)) (node (lf 942183) (lf 9002812830075578630164) (lf 942183) (lf 942183)) (lf 3195173) (lf 981863889644126224))) (node (node (node (lf 11208351879) (lf 1080983764853276696) (lf 11208351879) (lf 11208351879)) (node (lf 16443154581) (lf 1062957271447273535) (lf 16443154581) (lf 16443154581)) (node (lf 1135039063399416036) (lf 1098969576328986662) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178861)) (node (node (lf 12013723795) (lf 95663149137960) (lf 12013723795) (lf 12013723795)) (node (lf 12027736550504854511682) (lf 8707664918298619166728) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1135043461982748852) (lf 1134996726765027356)) (node (node (lf 10537353364) (lf 119860189937708) (lf 10537353364) (lf 10537353364)) (node (lf 981902380672499858) (lf 107756703416332) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056431) (lf 1117010368419266646)) (node (node (lf 1053944578863022218) (lf 1117024662405972080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1990819) (lf 8707773011286746021908) (lf 1990819) (lf 1990819)) (lf 3506477) (lf 927851484065415184)))) (node (node (node (node (lf 155655) (lf 109961631989784) (lf 155655) (lf 155655)) (node (lf 11745452199) (lf 74773166129160) (lf 11745452199) (lf 11745452199)) (node (lf 1892455) (lf 801730897652367396) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 2885787659) (lf 981870486713892892) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487963) (lf 74770817318920) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040714415) (lf 1098976173398392882) (lf 16040714415) (lf 16040714415)) (lf 3506553)) (node (node (lf 98966516703364) (lf 1080966172666970152) (lf 98966516703364) (lf 98966516703364)) (node (lf 6107553867) (lf 738671705165299724) (lf 6107553867) (lf 6107553867)) (lf 1693423836756607080) (lf 138549404860460)) (node (node (lf 352291) (lf 1116988373153251374) (lf 352291) (lf 352291)) (node (lf 1108003719927611542) (lf 115455700910092) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293453) (lf 1116971880478343184))) (node (node (node (lf 1597587) (lf 113254932512792) (lf 1597587) (lf 1597587)) (node (lf 63225878470707) (lf 108858027065356) (lf 63225878470707) (lf 63225878470707)) (node (lf 13282160193960349040680) (lf 8707755005684329529380) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293511)) (node (node (lf 1140973575) (lf 1080973872201596956) (lf 1140973575) (lf 1140973575)) (node (lf 68723570860077) (lf 7748299118475156291592) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443662515) (lf 129749620686908) (lf 16443662515) (lf 16443662515)) (lf 3539327)) (node (node (lf 1261025489527668744) (lf 138546787287080) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7315480589) (lf 882795691481792524) (lf 7315480589) (lf 7315480589)) (lf 16846250203) (lf 1080963977066709046)) (node (node (lf 125355399856260) (lf 8855419039062914973748) (lf 125355399856260) (lf 125355399856260)) (node (lf 138003407790235) (lf 6272640663966070390804) (lf 138003407790235) (lf 138003407790235)) (lf 3375389) (lf 79170474672144))) (node (node (node (lf 13221666949) (lf 138551887888408) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412517) (lf 945846088077295652) (lf 64324987412517) (lf 64324987412517)) (node (lf 15772246187) (lf 1098969576328626214) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 1140973577) (lf 100059182366760) (lf 1140973577) (lf 1140973577)) (node (lf 1614019) (lf 7231871349203642138632) (lf 1614019) (lf 1614019)) (node (lf 112434528969722038816768052) (lf 8707809069770579001418) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13423370264)) (node (node (lf 15944730714125) (lf 927840484519739436) (lf 15944730714125) (lf 15944730714125)) (node (lf 925775) (lf 93462515236876) (lf 925775) (lf 925775)) (lf 16980549869) (lf 136352865214584)) (node (node (lf 1333088032240467976) (lf 1080977173689270350) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1925349) (lf 945837291111677972) (lf 1925349) (lf 1925349)) (lf 3326245) (lf 900818891184701456))) (node (node (node (lf 13356032135) (lf 810733698323644444) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503578662) (lf 945864779774967878) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 138554573168868) (lf 882798990016872490) (lf 138554573168868) (lf 138554573168868)) (lf 3375473)) (node (node (lf 14161436819) (lf 109963242799144) (lf 14161436819) (lf 14161436819)) (node (lf 118211393167559) (lf 1062924286098374664) (lf 118211393167559) (lf 118211393167559)) (lf 16712130803) (lf 100066497314856)) (node (node (lf 221207) (lf 131948912214060) (lf 221207) (lf 221207)) (node (lf 46734814781461) (lf 6979813388) (lf 46734814781461) (lf 46734814781461)) (lf 8658067569) (lf 1135026963804553306)) (node (node (lf 59926403964965) (lf 1080977167783460942) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852597349) (lf 1098959680724336660) (lf 7852597349) (lf 7852597349)) (lf 3440943) (lf 1117002668415320080)))) (node (node (node (node (lf 1138821) (lf 1134992876326060056) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 882780300131205128) (lf 16040452263) (lf 16040452263)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535)) (lf 3244349)) (node (node (lf 11476787339) (lf 900815593455075356) (lf 11476787339) (lf 11476787339)) (node (lf 102816351084699) (lf 945830694041518088) (lf 102816351084699) (lf 102816351084699)) (node (lf 70926084186217) (lf 8707773027779420438578) (lf 70926084186217) (lf 70926084186217)) (lf 3375485)) (node (node (lf 5838921751) (lf 13422460968) (lf 5838921751) (lf 5838921751)) (node (lf 129207314800843) (lf 81367887151116) (lf 129207314800843) (lf 129207314800843)) (lf 2040053) (lf 109964250431534)) (node (node (lf 1400995) (lf 1080973873812209716) (lf 1400995) (lf 1400995)) (node (lf 2040009) (lf 134148204068876) (lf 2040009) (lf 2040009)) (lf 3457297) (lf 6641530507245635469328))) (node (node (node (lf 1409359877) (lf 95663149137944) (lf 1409359877) (lf 1409359877)) (node (lf 102816485367955) (lf 129749620613132) (lf 102816485367955) (lf 102816485367955)) (node (lf 7315742763) (lf 1062939679261524004) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 5301723143) (lf 963856087936303132) (lf 5301723143) (lf 5301723143)) (node (lf 68723570810909) (lf 6125057697579801018376) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846315699) (lf 9002902928456405270596) (lf 16846315699) (lf 16846315699)) (lf 783715955024183312)) (node (node (lf 6107389979) (lf 1080983764853276712) (lf 6107389979) (lf 6107389979)) (node (lf 7315431437) (lf 90166933094412) (lf 7315431437) (lf 7315431437)) (lf 2072701) (lf 107214866645050)) (node (node (lf 56628540153895) (lf 9298276004821570879540) (lf 56628540153895) (lf 56628540153895)) (node (lf 16980336797) (lf 7748380189865518874644) (lf 16980336797) (lf 16980336797)) (lf 3490077) (lf 1116971880478474256))) (node (node (node (lf 2617319431) (lf 119852807913496) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299797) (lf 91266445205542) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389533805) (lf 8707745999584586399782) (lf 8389533805) (lf 8389533805)) (lf 3162467)) (node (node (lf 9731948680) (lf 5637505064) (lf 9731948680) (lf 9731948680)) (node (lf 1613893) (lf 765686707470549000) (lf 1613893) (lf 1613893)) (node (lf 139104664576181) (lf 9003074068540780544074) (lf 139104664576181) (lf 139104664576181)) (lf 89620666974236)) (node (node (lf 33537050976269) (lf 1080962874132037676) (lf 33537050976269) (lf 33537050976269)) (node (lf 184725470298128) (lf 93465468026892) (lf 184725470298128) (lf 184725470298128)) (lf 1056863) (lf 1117005970372755534)) (node (node (lf 58827831877675) (lf 136352864600148) (lf 58827831877675) (lf 58827831877675)) (node (lf 1925351) (lf 7453367392674450538516) (lf 1925351) (lf 1925351)) (lf 3326247) (lf 8043591143241168617488))) (node (node (node (lf 22541666230281) (lf 927827290380107804) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388631) (lf 111057654505546) (lf 12282388631) (lf 12282388631)) (node (lf 7584211023) (lf 7305793452179133595690) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 46732801155093) (lf 981883680853491752) (lf 46732801155093) (lf 46732801155093)) (node (lf 118210990497927) (lf 882780300735184904) (lf 118210990497927) (lf 118210990497927)) (lf 16577880279) (lf 131952334995496)) (node (node (lf 778263) (lf 1117010363385823276) (lf 778263) (lf 778263)) (node (lf 1531270608053633044) (lf 909834881834975244) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139) (lf 1135043456478969976)) (node (node (lf 33538124849165) (lf 981902372551442516) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315693637) (lf 747687702123823140) (lf 7315693637) (lf 7315693637)) (lf 3195187) (lf 963849490866536464)))) (node (node (node (node (lf 1138823) (lf 113254932480024) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 1098953083654496264) (lf 1433745) (lf 1433745)) (node (lf 16577781959) (lf 1062939679261163556) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 13624500363) (lf 8855247889082935050268) (lf 13624500363) (lf 13624500363)) (node (lf 137451504287914) (lf 6051198663690790535176) (lf 137451504287914) (lf 137451504287914)) (node (lf 16175186156) (lf 909834881834975292) (lf 16175186156) (lf 16175186156)) (lf 3473789)) (node (node (lf 14429642887) (lf 138551887888424) (lf 14429642887) (lf 14429642887)) (node (lf 1053955576127045770) (lf 945837291111350284) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8389615675) (lf 1116999921649516590)) (node (node (lf 24741763391493) (lf 9150512901047276126260) (lf 24741763391493) (lf 24741763391493)) (node (lf 12765696389844703002650) (lf 6567779561946705330196) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277077) (lf 9150287701274697891856))) (node (node (node (lf 2483134469) (lf 1116991671687872536) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 891794096455729172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040960235) (lf 765703203097755686) (lf 16040960235) (lf 16040960235)) (lf 3342675)) (node (node (lf 11745239183) (lf 8855401011470265925660) (lf 11745239183) (lf 11745239183)) (node (lf 11658900734476825231388) (lf 7231862342004387381256) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 68727597867123) (lf 9002920942854914785348) (lf 68727597867123) (lf 68727597867123)) (lf 107212048072720)) (node (node (lf 14698127515) (lf 1135039055815114792) (lf 14698127515) (lf 14698127515)) (node (lf 131405532717255) (lf 801731996492808204) (lf 131405532717255) (lf 131405532717255)) (lf 14020102025499227619436) (lf 1135009371618508858)) (node (node (lf 1035927981531652258) (lf 8855401025763917086774) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 778327) (lf 765693304540315668) (lf 778327) (lf 778327)) (lf 3440927) (lf 109960826814480))) (node (node (node (lf 9597689991) (lf 981902372551442456) (lf 9597689991) (lf 9597689991)) (node (lf 16443154611) (lf 891820484734795844) (lf 16443154611) (lf 16443154611)) (node (lf 110016824881924623630630956) (lf 7748542329347709157414) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342691)) (node (node (lf 10134659219) (lf 136347495268392) (lf 10134659219) (lf 10134659219)) (node (lf 109964384813188) (lf 9002776794681489833992) (lf 109964384813188) (lf 109964384813188)) (lf 9298276040563618513076) (lf 819744752848519196)) (node (node (lf 10478020867438799962124) (lf 1080963973643681836) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 102158438002440724053245970) (lf 882803388063301644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 974959) (lf 138549404860500)) (node (node (lf 129204361715851) (lf 1135024767264325718) (lf 129204361715851) (lf 129204361715851)) (node (lf 1990891) (lf 7748524305053594992660) (lf 1990891) (lf 1990891)) (lf 3260715) (lf 900819990696345616))) (node (node (node (lf 110510650499205) (lf 1080949679992406044) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577388695) (lf 129749620686943) (lf 16577388695) (lf 16577388695)) (node (lf 16175194347) (lf 8707746001783609655338) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 83418980840616371454885892) (lf 109963377033256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8486466154191170060422) (lf 7748542312855034740744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577650871) (lf 98966985670700)) (node (node (lf 1269903) (lf 1135043453861691436) (lf 1269903) (lf 1269903)) (node (lf 12618104422856248672278) (lf 1098986069003108364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293443) (lf 79167790186512)) (node (node (lf 11068532865973856059428) (lf 1080983764853276756) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6778560549) (lf 8707610890496253411364) (lf 6778560549) (lf 6778560549)) (lf 3326259) (lf 8043744265628499492880))))) (node (node (node (node (node (lf 155653) (lf 9298275985030361579536) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 9298140915524447191126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443547813) (lf 765702103586127908) (lf 16443547813) (lf 16443547813)) (lf 3522871)) (node (node (lf 109960827576454) (lf 927827290380140572) (lf 109960827576454) (lf 109960827576454)) (node (lf 16644489396) (lf 747672307484426248) (lf 16644489396) (lf 16644489396)) (node (lf 16040943791) (lf 909824986230259762) (lf 16040943791) (lf 16040943791)) (lf 3408249)) (node (node (lf 98966516703378) (lf 109963645501480) (lf 98966516703378) (lf 98966516703378)) (node (lf 13490495625) (lf 1062924286098735112) (lf 13490495625) (lf 13490495625)) (lf 13872528070710259515496) (lf 119857706909740)) (node (node (lf 2214797329) (lf 927837186387722286) (lf 2214797329) (lf 2214797329)) (node (lf 16577650887) (lf 111057654333452) (lf 16577650887) (lf 16577650887)) (lf 3293449) (lf 963849490866044944))) (node (node (node (lf 1335435) (lf 138546786926616) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 6375833612) (lf 1466419) (lf 1466419)) (node (lf 66527500738601) (lf 882795693897973796) (lf 66527500738601) (lf 66527500738601)) (lf 3162439)) (node (node (lf 3020136461) (lf 927851484870721564) (lf 3020136461) (lf 3020136461)) (node (lf 33539064504349) (lf 7231790284410349322248) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577896691) (lf 1062960569982206012) (lf 16577896691) (lf 16577896691)) (lf 3408255)) (node (node (lf 1261025489527685140) (lf 1135020364117164072) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 614413) (lf 765702099425329164) (lf 614413) (lf 614413)) (lf 16980598971) (lf 837769597188259894)) (node (node (lf 88255274414894044026257412) (lf 8043744285419708792884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698504347) (lf 738671709728833556) (lf 14698504347) (lf 14698504347)) (lf 3424537) (lf 837748699420753936))) (node (node (node (lf 11074084997) (lf 119860189937688) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834773) (lf 882795693293994020) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040943787) (lf 945847186716327974) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 13892968591) (lf 9298275991627431346204) (lf 13892968591) (lf 13892968591)) (node (lf 581699) (lf 6272640657369000624136) (lf 581699) (lf 581699)) (node (lf 66528305913909) (lf 9003074065242245660740) (lf 66528305913909) (lf 66528305913909)) (lf 13086588952)) (node (node (lf 14698373275) (lf 819754091852234796) (lf 14698373275) (lf 14698373275)) (node (lf 113813011087502) (lf 1062940778772611084) (lf 113813011087502) (lf 113813011087502)) (lf 139105067245805) (lf 119860190535770)) (node (node (lf 57727112241189) (lf 1080966172667183162) (lf 57727112241189) (lf 57727112241189)) (node (lf 942187) (lf 882786895388966932) (lf 942187) (lf 942187)) (lf 3227941) (lf 1116971880478507024))) (node (node (node (lf 13355835527) (lf 1117024657037197336) (lf 13355835527) (lf 13355835527)) (node (lf 1098977826827436180) (lf 1062957271447494724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 131957302051044) (lf 801734196187250730) (lf 131957302051044) (lf 131957302051044)) (lf 3244397)) (node (node (lf 14161207443) (lf 1080959575597105192) (lf 14161207443) (lf 14161207443)) (node (lf 12027664488512300269574) (lf 9002812823478508863496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8121147479) (lf 10939105320)) (node (node (lf 270363) (lf 131954818023468) (lf 270363) (lf 270363)) (node (lf 1089988771729391762) (lf 108856349261836) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023663) (lf 1135024764781297750)) (node (node (lf 8633913991695749628042) (lf 1135039060915486832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929278100447367282850) (lf 9002920916466635718676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522861) (lf 109960827142160)))) (node (node (node (node (lf 155659) (lf 85767544340504) (lf 155659) (lf 155659)) (node (lf 11745452175) (lf 666607518017028104) (lf 11745452175) (lf 11745452175)) (node (lf 7449944167) (lf 7231925407792333471780) (lf 7449944167) (lf 7449944167)) (lf 3473723)) (node (node (lf 5033271307) (lf 1080949679992438812) (lf 5033271307) (lf 5033271307)) (node (lf 67624059232307) (lf 882780298318807048) (lf 67624059232307) (lf 67624059232307)) (node (lf 8855513644349823500462) (lf 8707746006181656166450) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539321)) (node (node (lf 1237015) (lf 1116994970222805032) (lf 1237015) (lf 1237015)) (node (lf 7181295691) (lf 747678904554258444) (lf 7181295691) (lf 7181295691)) (lf 16712130805) (lf 810743601377476654)) (node (node (lf 417827) (lf 1135002771931168814) (lf 417827) (lf 417827)) (node (lf 1761481) (lf 1062964968028782604) (lf 1761481) (lf 1761481)) (lf 3375377) (lf 1134986279256260624))) (node (node (node (lf 7158066364012550996100) (lf 5637505048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 111057050353676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925227) (lf 909817291662245924) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 3154255887) (lf 1117002669220626460) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 666607518621007880) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577880275) (lf 134148204068924) (lf 16577880275) (lf 16577880275)) (lf 95668450910254)) (node (node (lf 1269787) (lf 1080981565829988392) (lf 1269787) (lf 1269787)) (node (lf 892997) (lf 891802890870751244) (lf 892997) (lf 892997)) (lf 16846250171) (lf 1116992774085738550)) (node (node (lf 1026919682161262724) (lf 9150566944242804670516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1126020317460381850) (lf 6567788569145960087572) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391773) (lf 963849490866176016))) (node (node (node (lf 13221798021) (lf 113255335444504) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412501) (lf 1062939679261188132) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224444023324234301610) (lf 7453367402570055188518) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139)) (node (node (lf 1140957193) (lf 102258474057768) (lf 1140957193) (lf 1140957193)) (node (lf 1630403) (lf 8707610875103090622472) (lf 1630403) (lf 1630403)) (node (lf 112434676543674628493180980) (lf 9002956974950468698186) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 136350381572120)) (node (node (lf 33537051025421) (lf 98961684070444) (lf 33537051025421) (lf 33537051025421)) (node (lf 647185) (lf 882798990016725004) (lf 647185) (lf 647185)) (lf 139105000128748) (lf 138551888207996)) (node (node (lf 1400875) (lf 117661166649428) (lf 1400875) (lf 1400875)) (node (lf 1990885) (lf 81370840268820) (lf 1990885) (lf 1990885)) (lf 3162407) (lf 7600869285471334072336))) (node (node (node (lf 1122313) (lf 819740897712603164) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 108858631249990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1957999) (lf 93465468174378) (lf 1957999) (lf 1957999)) (lf 3408241)) (node (node (lf 1220629) (lf 927840484519739432) (lf 1220629) (lf 1220629)) (node (lf 127007486189767) (lf 1098953083654209544) (lf 127007486189767) (lf 127007486189767)) (lf 16712130791) (lf 102265520603176)) (node (node (lf 221199) (lf 136347495596076) (lf 221199) (lf 221199)) (node (lf 64327135158293) (lf 129749620326412) (lf 64327135158293) (lf 64327135158293)) (lf 8658034801) (lf 1135026965952036954)) (node (node (lf 33538124898317) (lf 8043744299713359953998) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047258181) (lf 9003074038853966594068) (lf 7047258181) (lf 7047258181)) (lf 3457327) (lf 1135017066924834832)))) (node (node (node (node (lf 1204357) (lf 2953117720) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 891787499385962504) (lf 16040452239) (lf 16040452239)) (node (lf 6912794663) (lf 882795691481989156) (lf 6912794663) (lf 6912794663)) (lf 3277117)) (node (node (lf 13624270987) (lf 783712102706954268) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109995) (lf 74773770108936) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584194665) (lf 9002920932959310135346) (lf 7584194665) (lf 7584194665)) (lf 3391869)) (node (node (lf 12282159251) (lf 119860189937704) (lf 12282159251) (lf 12282159251)) (node (lf 120410416439435) (lf 882786895388639244) (lf 120410416439435) (lf 120410416439435)) (lf 2056315) (lf 95668451049518)) (node (node (lf 1466531) (lf 1117002670831239220) (lf 1466531) (lf 1466531)) (node (lf 16644751560) (lf 1099008059235991564) (lf 16644751560) (lf 16644751560)) (lf 3490065) (lf 900805697044971536))) (node (node (node (lf 2483101701) (lf 109963242799128) (lf 2483101701) (lf 2483101701)) (node (lf 133603213615283) (lf 134148203995148) (lf 133603213615283) (lf 133603213615283)) (node (lf 7449960523) (lf 1098968476817358884) (lf 7449960523) (lf 7449960523)) (lf 3195219)) (node (node (lf 5301985295) (lf 1080949679992766492) (lf 5301985295) (lf 5301985295)) (node (lf 68723570745373) (lf 6272631650169745866760) (lf 68723570745373) (lf 68723570745373)) (node (lf 16309182643) (lf 7748542345840383574084) (lf 16309182643) (lf 16309182643)) (lf 837759150552727568)) (node (node (lf 10537361555) (lf 1117012562409111592) (lf 10537361555) (lf 10537361555)) (node (lf 1695823) (lf 1062939679260966924) (lf 1695823) (lf 1695823)) (lf 68727732084845) (lf 1080966176089964602)) (node (node (lf 88859811084653856798556166) (lf 109963377279030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2072733) (lf 747678908983590932) (lf 2072733) (lf 2072733)) (lf 3522845) (lf 1134986279256391696))) (node (node (node (lf 4764803079) (lf 131948912214040) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 882803389875388466) (lf 64324987297813) (lf 64324987297813)) (node (lf 68727060930605) (lf 9002893904764476096550) (lf 68727060930605) (lf 68727060930605)) (lf 3195235)) (node (node (lf 3422724115) (lf 117653515894824) (lf 3422724115) (lf 3422724115)) (node (lf 11953940565910645915652) (lf 7231889363602151653384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104933028069) (lf 1098993765584797778) (lf 139104933028069) (lf 139104933028069)) (lf 89620667007004)) (node (node (lf 85835946946058649289785356) (lf 1116991671687872556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728595) (lf 1062942977795899404) (lf 1728595) (lf 1728595)) (lf 1007735) (lf 1135020368882270286)) (node (node (lf 90068884478223274941366282) (lf 138551887888468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1990887) (lf 882786897804951572) (lf 1990887) (lf 1990887)) (lf 3424553) (lf 8855247882485865283600))) (node (node (node (lf 9740061023700435124228) (lf 85767544438812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16577388723) (lf 1062960569982378058) (lf 16577388723) (lf 16577388723)) (node (lf 7584210991) (lf 7453367404769078444074) (lf 7584210991) (lf 7584210991)) (lf 3539313)) (node (node (lf 46732801187861) (lf 1080962874132037672) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023109831) (lf 8707745983091911983112) (lf 127008023109831) (lf 127008023109831)) (lf 16577880247) (lf 136350381572136)) (node (node (lf 516111) (lf 1080983764853276716) (lf 516111) (lf 516111)) (node (lf 1531287650685304852) (lf 945863679390810124) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3219847) (lf 1135043458626453624)) (node (node (lf 59927477723173) (lf 1080981565829988436) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315693605) (lf 7231871364596804927524) (lf 7315693605) (lf 7315693605)) (lf 3227955) (lf 1080943082922999824)))) (node (node (node (node (lf 1204359) (lf 5637472280) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 81370235961356) (lf 1974447) (lf 1974447)) (node (lf 16577781927) (lf 1098968476816998436) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 909820593553129611) (lf 9150395794262824747036) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 137451504287898) (lf 6124985639985762959368) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990771) (lf 107759119401020) (lf 1990771) (lf 1990771)) (lf 3506557)) (node (node (lf 14429905047) (lf 113255335444520) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173196812426) (lf 81370839941132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8255135803) (lf 1135002774548742190)) (node (node (lf 55528357437477) (lf 963869282075836468) (lf 55528357437477) (lf 55528357437477)) (node (lf 12765696389844702937114) (lf 738671706776043540) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293461) (lf 9297861653864642740240))) (node (node (node (lf 2483200005) (lf 100061195714584) (lf 2483200005) (lf 2483200005)) (node (lf 8929061900174174208146) (lf 909808494965243924) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16846266603) (lf 8707628905994274553894) (lf 16846266603) (lf 16846266603)) (lf 3375445)) (node (node (lf 13892722831) (lf 9150548916650155622428) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 7453223270889304653832) (lf 516155) (lf 516155)) (node (lf 68727597867109) (lf 945863680867319876) (lf 68727597867109) (lf 68727597867109)) (lf 1116999919636250640)) (node (node (lf 12550627475) (lf 1135043453861691432) (lf 12550627475) (lf 12550627475)) (node (lf 113813078204559) (lf 91263491948556) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792889672658419772) (lf 1135014320964337722)) (node (node (lf 1035923583015338118) (lf 9298122883533751631926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 778319) (lf 8707628896098669903892) (lf 778319) (lf 778319)) (lf 3490079) (lf 927820693310373904))) (node (node (node (lf 10134560903) (lf 1080981565829988376) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 909834883244310596) (lf 134702322573461) (lf 134702322573461)) (node (lf 139104396091627) (lf 909818391173873702) (lf 139104396091627) (lf 139104396091627)) (lf 3178857)) (node (node (lf 10403094675) (lf 138546786959400) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 801715504489578504) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1135043461982863540) (lf 837759151358033948)) (node (node (lf 10478020865789331144716) (lf 109963645501484) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 102158438020455122562727954) (lf 97863514603532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 974943) (lf 138551552344148)) (node (node (lf 837765199679471754) (lf 1080983770759037018) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1925315) (lf 8707754996888236507156) (lf 1925315) (lf 1925315)) (lf 3375405) (lf 819734302656217104))) (node (node (node (lf 79174032212100) (lf 1116978477548240924) (lf 79174032212100) (lf 79174032212100)) (node (lf 1107986125593821334) (lf 134148204068959) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16175194343) (lf 1062942977796407338) (lf 16175194343) (lf 16175194343)) (lf 3309941)) (node (node (lf 99516339626131) (lf 927841584031383592) (lf 99516339626131) (lf 99516339626131)) (node (lf 8486466157489704943750) (lf 909801898499457032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150697582724241866934) (lf 100066497314860)) (node (node (lf 1237135) (lf 810743596075876398) (lf 1237135) (lf 1237135)) (node (lf 12618104422856248573974) (lf 108858631045132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326211) (lf 810727101253746704)) (node (node (lf 11068532865973856010252) (lf 1117024657037197396) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16443613413) (lf 9002758795676143108132) (lf 16443613413) (lf 16443613413)) (lf 3359031) (lf 8855401004873196158992))))) (node (node (node (node (node (lf 286725) (lf 85764591550488) (lf 286725) (lf 286725)) (node (lf 11142328850567594852366) (lf 9298239994716249522262) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15369543845) (lf 8707628904894762926116) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 109960827576452) (lf 85767544471580) (lf 109960827576452) (lf 109960827576452)) (node (lf 1531963) (lf 765686706262343688) (lf 1531963) (lf 1531963)) (node (lf 16040911055) (lf 97863514685490) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 98966046916740) (lf 927843783054671912) (lf 98966046916740) (lf 98966046916740)) (node (lf 110514207752328) (lf 1098953083654569992) (lf 110514207752328) (lf 110514207752328)) (lf 1693423836756623476) (lf 131952334995500)) (node (node (lf 303139) (lf 963865983540953134) (lf 303139) (lf 303139)) (node (lf 14430036119) (lf 1062960569982205964) (lf 14430036119) (lf 14430036119)) (lf 3326217) (lf 981863889643962384))) (node (node (node (lf 1597579) (lf 98959536521240) (lf 1597579) (lf 1597579)) (node (lf 32439284441139) (lf 107756703440908) (lf 32439284441139) (lf 32439284441139)) (node (lf 66528037642281) (lf 8707745998485074772004) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 80999653353768227677749252) (lf 109961632448540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 68723570860085) (lf 7305577260705321746440) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846332147) (lf 1098989367538040892) (lf 16846332147) (lf 16846332147)) (lf 3441023)) (node (node (lf 1261021641035644936) (lf 131948912214056) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7315480645) (lf 801730896981164044) (lf 7315480645) (lf 7315480645)) (lf 16846315739) (lf 109964250497078)) (node (node (lf 98967120789636) (lf 8855401024664405458996) (lf 98967120789636) (lf 98967120789636)) (node (lf 16846119067) (lf 8707601874500905631764) (lf 16846119067) (lf 16846119067)) (lf 3473689) (lf 109960826781712))) (node (node (node (lf 13221568645) (lf 131954818023448) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299827) (lf 891802892548751396) (lf 64325524299827) (lf 64325524299827)) (node (lf 16846250187) (lf 91266444918822) (lf 16846250187) (lf 16846250187)) (lf 3490135)) (node (node (lf 7600842263877932630150) (lf 95660598984744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 614467) (lf 6567788562548890320904) (lf 614467) (lf 614467)) (node (lf 68727329169461) (lf 1062958370959196230) (lf 68727329169461) (lf 68727329169461)) (lf 95668450738200)) (node (node (lf 8043618171440365453450) (lf 837768490630152236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 130855776895118) (lf 1098969576328445964) (lf 130855776895118) (lf 130855776895118)) (lf 16980599029) (lf 119860190797914)) (node (node (lf 57727112241161) (lf 963883583377424462) (lf 57727112241161) (lf 57727112241161)) (node (lf 106994141370981130044981282) (lf 891794094777925652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709) (lf 1134986279256424464))) (node (node (node (lf 11208417415) (lf 1135039055815114776) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1098986069003329604) (lf 1499191) (lf 1499191)) (node (lf 138554573168874) (lf 8707664936990316838954) (lf 138554573168874) (lf 138554573168874)) (lf 3211631)) (node (node (lf 12013756563) (lf 1116988373152940072) (lf 12013756563) (lf 12013756563)) (node (lf 12027736546106338197510) (lf 882780298319200264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121147447) (lf 4496654376)) (node (node (lf 270359) (lf 136352864600108) (lf 270359) (lf 270359)) (node (lf 1089990970752647314) (lf 111055640952844) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16779231470) (lf 1135024766928781398)) (node (node (lf 33538124898341) (lf 1135043458961997944) (lf 33538124898341) (lf 33538124898341)) (node (lf 1876069) (lf 945837292588253204) (lf 1876069) (lf 1876069)) (lf 3359023) (lf 981894679593959440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992307736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 747672311309844488) (lf 16040452267) (lf 16040452267)) (node (lf 7986815079) (lf 801730900605157412) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 2885804043) (lf 1116978477548273692) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550665754) (lf 891787497707765768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1974385) (lf 9002893911361545863218) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 3691192343) (lf 1135009369000722472) (lf 3691192343) (lf 3691192343)) (node (lf 6107521035) (lf 765693303332175884) (lf 6107521035) (lf 6107521035)) (lf 16712130805) (lf 819750800632234030)) (node (node (lf 1351843) (lf 9150422829054728552500) (lf 1351843) (lf 1351843)) (node (lf 2040023) (lf 1098993765584617484) (lf 2040023) (lf 2040023)) (lf 3408145) (lf 702640709391581200))) (node (node (node (lf 1089541) (lf 131948911886360) (lf 1089541) (lf 1089541)) (node (lf 92487031319405306755432466) (lf 115455096930316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7449976939) (lf 8707773020082839044132) (lf 7449976939) (lf 7449976939)) (lf 3178833)) (node (node (lf 5301739535) (lf 1135017067730141212) (lf 5301739535) (lf 5301739535)) (node (lf 33538661785629) (lf 8707529810309797806088) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577880243) (lf 1099008059235991612) (lf 16577880243) (lf 16577880243)) (lf 734172510832263184)) (node (node (lf 3959660571) (lf 1117010363385823272) (lf 3959660571) (lf 3959660571)) (node (lf 565261) (lf 909817289648668684) (lf 565261) (lf 565261)) (lf 16846119099) (lf 1135007172595253302)) (node (node (lf 30239724216359) (lf 9150666023434607001652) (lf 30239724216359) (lf 30239724216359)) (node (lf 2072795) (lf 747678906030800916) (lf 2072795) (lf 2072795)) (lf 3440925) (lf 981863889644093456))) (node (node (node (lf 882795696851320965) (lf 963883575726948376) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538661720085) (lf 1062939679261450276) (lf 33538661720085) (lf 33538661720085)) (node (lf 1941613) (lf 7748515307749944885286) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 10035172900632860393480) (lf 13422133288) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1663171) (lf 9002758780282980319240) (lf 1663171) (lf 1663171)) (node (lf 112434676557187076642734132) (lf 1062960569982451786) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 136352529055768)) (node (node (lf 18143888187405) (lf 963869282075574316) (lf 18143888187405) (lf 18143888187405)) (node (lf 7583948817) (lf 909820588183601164) (lf 7583948817) (lf 7583948817)) (lf 1056891) (lf 138551888470140)) (node (node (lf 32438747504683) (lf 119860189937748) (lf 32438747504683) (lf 32438747504683)) (node (lf 1876163) (lf 1062930883168141332) (lf 1876163) (lf 1876163)) (lf 3211559) (lf 810727103401459728))) (node (node (node (lf 13745036271623) (lf 837755296490520604) (lf 13745036271623) (lf 13745036271623)) (node (lf 11437512784544503480342) (lf 1062958370959122502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7584211051) (lf 1062942977796046890) (lf 7584211051) (lf 7584211051)) (lf 3441009)) (node (node (lf 29139004497941) (lf 98961684070440) (lf 29139004497941) (lf 29139004497941)) (node (lf 113812943986823) (lf 7453367386077380771848) (lf 113812943986823) (lf 113812943986823)) (lf 16712130775) (lf 13423370280)) (node (node (lf 516123) (lf 138546787287084) (lf 516123) (lf 516123)) (node (lf 64327135043605) (lf 134148203708428) (lf 64327135043605) (lf 64327135043605)) (lf 3162371) (lf 1117024662070427760)) (node (node (lf 59927477723179) (lf 9150548944137946316878) (lf 59927477723179) (lf 59927477723179)) (node (lf 7047258149) (lf 6272640672762163413028) (lf 7047258149) (lf 7047258149)) (lf 3522863) (lf 927820693713305616)))) (node (node (node (node (lf 1335429) (lf 98959536488472) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 74773770788872) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040911047) (lf 909817289648865316) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 11476885643) (lf 900818891990007836) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109979) (lf 1062924286097981448) (lf 138001260109979) (lf 138001260109979)) (node (lf 13577380161132323242088) (lf 1098976173398753330) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479)) (node (node (lf 14429642899) (lf 131954818023464) (lf 14429642899) (lf 14429642899)) (node (lf 1053962173398212802) (lf 891794094777597964) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8389615723) (lf 1080959579020197934)) (node (node (lf 1351717) (lf 1135017069340753972) (lf 1351717) (lf 1351717)) (node (lf 1794139) (lf 6125057704176870785044) (lf 1794139) (lf 1794139)) (lf 3178773) (lf 702640712344371216))) (node (node (node (lf 4630585349) (lf 98961684070424) (lf 4630585349) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 738671709124853780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449960491) (lf 9003074047650059616292) (lf 7449960491) (lf 7449960491)) (lf 3277139)) (node (node (lf 9731956875) (lf 1116978477548601372) (lf 9731956875) (lf 9731956875)) (node (lf 11658900734477227950124) (lf 6567779555349635563528) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9224480056519836713138) (lf 909834883848290372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 109964250185744)) (node (node (lf 10537361547) (lf 1135026961187029032) (lf 10537361547) (lf 10537361547)) (node (lf 5302214727) (lf 1098968476816801804) (lf 5302214727) (lf 5302214727)) (lf 70926889558077) (lf 1116994973108994106)) (node (node (lf 88859811120682653817520134) (lf 1135017069474971702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16913219740) (lf 8707610881700160389140) (lf 16913219740) (lf 16913219740)) (lf 3359007) (lf 810727101253910544))) (node (node (node (lf 2617368583) (lf 136347495596056) (lf 2617368583) (lf 2617368583)) (node (lf 12148170917) (lf 107758515421244) (lf 12148170917) (lf 12148170917)) (node (lf 7584194605) (lf 891803992664358950) (lf 7584194605) (lf 7584194605)) (lf 3260771)) (node (node (lf 5570207763) (lf 119852807585832) (lf 5570207763) (lf 5570207763)) (node (lf 125907571875973) (lf 765686710423339016) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104664461493) (lf 1099008059235991656) (lf 139104664461493) (lf 139104664461493)) (lf 783715955829489692)) (node (node (lf 10477894764999764770828) (lf 1135006070465789996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033618231379) (lf 1098971775351734284) (lf 50033618231379) (lf 50033618231379)) (lf 1007727) (lf 131948912214051)) (node (node (lf 90068884532266470469812234) (lf 981902379933450326) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892547) (lf 8707745989688981749780) (lf 1892547) (lf 1892547)) (lf 3162411) (lf 9150395787665754980368))) (node (node (node (lf 9740061028098951421956) (lf 963856087935942684) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12282290327) (lf 115455701016658) (lf 12282290327) (lf 12282290327)) (node (lf 7449731119) (lf 7748515309948968140842) (lf 7449731119) (lf 7449731119)) (lf 3178869)) (node (node (lf 83417800140907063963435012) (lf 1116991671687872552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7896134315035445444742) (lf 9002893888271801679880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577781975) (lf 138549404860456)) (node (node (lf 86441664369572614215221262) (lf 1117024657037197356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1761367) (lf 107759119400972) (lf 1761367) (lf 1761367)) (lf 3260675) (lf 702640708586242064)) (node (node (lf 59926403915789) (lf 1117010363385823316) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852564549) (lf 7305658340891777351716) (lf 7852564549) (lf 7852564549)) (lf 3277107) (lf 1116971880478834704)))) (node (node (node (node (lf 1335431) (lf 117653515862040) (lf 1335431) (lf 1335431)) (node (lf 16174669969) (lf 90166329114636) (lf 16174669969) (lf 16174669969)) (node (lf 15503777959) (lf 7305793448880598712356) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 24740957921293) (lf 900819991501651996) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451504222362) (lf 6272559592575707807752) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852679251) (lf 1062957271447273532) (lf 7852679251) (lf 7852679251)) (lf 3539325)) (node (node (lf 963870385950048390) (lf 981897974504865832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8634058124478159274122) (lf 1062930883167813644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980599027) (lf 837768497676632116)) (node (node (lf 88253503491431971867082756) (lf 1080962874132299828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698569931) (lf 7231862348601457147924) (lf 14698569931) (lf 14698569931)) (lf 3326229) (lf 79167790317584))) (node (node (node (lf 4630683653) (lf 109963645501464) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 945837291984273428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906726091) (lf 801731997163995174) (lf 15906726091) (lf 15906726091)) (lf 3391829)) (node (node (lf 11745222795) (lf 9298122869240100470812) (lf 11745222795) (lf 11745222795)) (node (lf 516151) (lf 738665112659066888) (lf 516151) (lf 516151)) (node (lf 68727597867093) (lf 8707809066472044118084) (lf 68727597867093) (lf 68727597867093)) (lf 1134996725959720976)) (node (node (lf 14698111123) (lf 810743593928343596) (lf 14698111123) (lf 14698111123)) (node (lf 131405532717199) (lf 882796790993436684) (lf 131405532717199) (lf 131405532717199)) (lf 14020102025499227619388) (lf 113263121031246)) (node (node (lf 1035927981061849222) (lf 927851486883987514) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 942181) (lf 801722101559345172) (lf 942181) (lf 942181)) (lf 3522847) (lf 79170474704912))) (node (node (node (lf 11208302727) (lf 1117010363385823256) (lf 11208302727) (lf 11208302727)) (node (lf 12148056213) (lf 945863680263340100) (lf 12148056213) (lf 12148056213)) (node (lf 139104396091621) (lf 9002956955159259398182) (lf 139104396091621) (lf 139104396091621)) (lf 3211625)) (node (node (lf 12013707411) (lf 109962840096808) (lf 12013707411) (lf 12013707411)) (node (lf 125357547602052) (lf 7231925392399170682888) (lf 125357547602052) (lf 125357547602052)) (lf 1117027414004498612) (lf 1080953531236483100)) (node (node (lf 10478020867438799912972) (lf 113263120072748) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 102158438020456222074355730) (lf 1062947375842476044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 115457138689183988937637950) (lf 981902377450422358)) (node (node (lf 1053944579064422562) (lf 1117012567778066522) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1925283) (lf 9002902902068126203924) (lf 1925283) (lf 1925283)) (lf 3391789) (lf 900822189719633936))) (node (node (node (lf 900799099506311300) (lf 1134992876326158364) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499317) (lf 1099008059235991647) (lf 1499317) (lf 1499317)) (node (lf 16175194319) (lf 1098971775352242218) (lf 16175194319) (lf 16175194319)) (lf 3342709)) (node (node (lf 99516339626117) (lf 100061195714600) (lf 99516339626117) (lf 99516339626117)) (node (lf 13490512069) (lf 8707773004689676255240) (lf 13490512069) (lf 13490512069)) (lf 2039929) (lf 102265520603180)) (node (node (lf 10335993998) (lf 9150395804158429397038) (lf 10335993998) (lf 10335993998)) (node (lf 14430134471) (lf 1062958370958917644) (lf 14430134471) (lf 14430134471)) (lf 3350935) (lf 109960826650640)) (node (node (lf 1433647) (lf 1135039055815114836) (lf 1433647) (lf 1433647)) (node (lf 15906676933) (lf 765702100633337892) (lf 15906676933) (lf 15906676933)) (lf 3424567) (lf 9298122862643030704144))))))
set_option maxRecDepth 524288 in
private def p21577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb04101426b857e09aa102c2c10409068e0c381a2834b061c0d2422f831a08ba1adc2c906b50b9616282e485cf0b14173435985920d621afc2c906bd0e761dc839c87330ee41cc45bb8c3216ea302c6190c0917be30c85ee8bcb18642f241778ca205da2d9c6510b65185e328864c8b2b19442ca45a98ca216a2007c617001d172e30b85ca8b0f185c2c345fb8c2e17ea2bdc64f0af518c632786308b17193c2c546398c9e18e2338c6730ce117b633985ec8bc319cc2f046458d12191233dc6970d29192e34b864a8c7f1a5c31f46098d2e18222efc6970bbd195e35186568afb1a8c2be46498d461922320c6a30c81181e35186068bfb1a8c2fe46698cd219ea30ac6690c29184e34086128b131a042c444798d2211e2329c68f0ca515be347856e8c671a3c319455f8d56157a333c6a50abd196e354855e8cb31a9c2af46578d42157a23cc66708f10f1e32b83c68cab19541e346538ca60f1a2dfc65b078d16f632c83c682ef16f40bb45bb8b7e05da2dbc5bb02ed15f62db8176801f15f4007457b8af6003a2bbc577001d15ce2b9800e8adf15bc0074d17830e0fc468b4d8d80961892147c2bd051d0a4615e829087370ee41cd437b87760dea1bcc3bb06f10df61dd837c86bb0b241ae4d7b832635ea6bbc2cb1aed0b7616582dc9abf064c6af4d5b85a2356a696c2cf1a5934261fa8d0899f7065467d4d1f858a347a0d3c049034d06a60c781a883bb064c0ee41e1832607820efc19303bd0b6616582d8863f0b3c18f4319859e0c6218bc2cf062d339e0ca8ce686c30b441b041bf832206fa0ddc191037507060c881c083c7064c0f14237832a08da11dc19504750d8e1688362837306440dc42fb859a0bea11fc195047d08e60ca8238847b065411e41e58326079217ec2cd05f90be616682f885ef0b3417b431b859e0c6a18ec2cf06390d9e168836699c70b3c6714d75859a35d2244c193091134960ca8d249b17012c2fa4d8981aa08b469a80fa8b4b1a242d241558306027c271816d02a906f620f81bc8b7316e40bb4d87807e0b526c2c0fb1a820b522eac6890ba9191e32886468bff1a242ff4d838272058a6c0c4cb05aa35fe310867c9afb03546b04c5f82a62d125d9cbb318bd35ee106809303c135e62ce867c9aef0ffc16f4d7580d6107c17e42d585860b52627c019079e06aa1b2c2d106c92ece6ba8bb306de313a6bac36d06d22ec26b9c36f06da32f26b8c143016e05fa6b7c12f077635b41ab86490c961a8c34b85ab0c8605640b3837a8b6b18642da4d6d826614741ab839a9ad7149414d42dd808e0b726b4c47d08f60f92343c6890d0d359e5748a9502a62ab26b2c32706662e2269fc4071a7d358e2f8861a9ac30b0c01f80f91a820b521b2c4b506c9317e5dc8c5f06d631521b2c0eb06c9357e167844b07c935765648a9d02a62a126adc0e106cd356600c802100f9355e02181031aab007403e4d53883a10642b3422d831a08b26a8c2d101c20d926a7c5250539353616883649a9710040d546618cc2161632785849a93010c0414cb399660cdc65d4d478a4a0a7a244c44b0136078a242c489090a0f926a2c18b0116075a6a1c3ed05a91886327862099eb33d407c459d8c9e16726a0c6230b3f185c2cf4d3f809a06aa69ec3d307aa14c2674c41f19d134ee05e83468cdb1a5434b866c9a73082c56d4d3787ea10cc0c5808b1a1207542eb85c09a6b17c42cb4d339a56159a2f8c68f0be134c605e80d29a5f34bc1fc83f5198934be61383f1185109b615f826c837b06440358213037934b609d81370631179e35185e68b5b1a5c2d64d2b8a42147c1f24d29832206f2674c19119d1174e06285d29a4f14bc2b34d25896a03ac11d4d23849a0dbc06a80fa9a430fbc0d14d1f882a01641744d1d8386346e0d08d1980ea170c2c1c6910b05345e12881f5034934560a483971a2714cc1db4d118a4a159a687c6410d461682686c1c900e9342e0e481a09a13061c01d81f70349341e0c3825103ce0692332c6810cc934161e883cb03c1340e1288d018a72133267fc41119fb125421545798af219ec2664cfb896614bc11e4cf986da035c07d4cf787f209540d24cf58b8e166e334859a99e70444272810b82521424082c5a90ca21a2a043c10b002a0412042c08700220212677c2cf19dd33c606d810099df112c04d831a99db14b414d4ce5878210aa06dc0dd01b605fa2e6ccef0b99174e245834685b70b2c16d425d832a0974672457f8afe174a2e8c5d10c57193c315462585960b7a2b8c5710c49001e0038005048e33b2677c68f0cb917d616585f48baf1a3c2eb46378af218da32fc41105cd15d62ba865e99db0a24250822e8bef15e42fb46278aea189a0d3c18f04be069a2f9c2cb05b9173e2e786910be533ae34885ce8beb100c16f45d9831e069a0d5c18f0355119e2338b328b271a3c2e6446b8bea1a042ec41ad831e06b2233c40716ed046e3398592822f045c08d802c823311ac1e58466822b046408a802c99d301ac0df417582ea05b428d82910a82181c351869299cf096406f823a89c7027c06744dd89c60f3426e4ce581be12ac11d4ce3826e04ec18e4ce18666326a66fc16102fd06860c381a099bb2d64594824b16dd336e031806702fd336666c8cdb006200d45854cdb99b22a6c01d8a8099b300cc01c803d1505) (q (ReplayFast.packedGroup 6 0x394e1988c37161239460e489129c9b33ac2b94467848209c411d430f9c8a0c3c66b8c351726119c723c24f1959119e06b802f1a1217242ce80fb02a632b2187c3cb07ce0f24017801300220c3c6198b051722061c12a8467198f18ec2cf85cb19f202943284467893e035c017801300220d6c1ae8377072e0bec18e8cc7199e01540468e46861f127c06b83cb07ce0f241988467152a09547268e471ca20d741cb831d061e2e12728c2551c9f061c31d86330b9619dc32884590999393606b805516fa0bec1bb835b0c76167c2e580f900e2068a723c255030e127c06b82c90ade003c33b863b1c8d392e24f80d7030e07dc12a86511c9317042e386330cd2391e1ad84cb06ee13fc1ca4e4597d20cc458e4cf599ea3422721c4d70a99390604c809b053d368627d8da09c7f01040d2461387f209440d282b90c26171271ec03b006a2a320d9c0d9048608bc0d981a48bef00f414480d503ae176c2eb85f70b8208bc1df81a49c7708bc30c82ad099906ce2f885c0836306240d881b30d4d380e06c84a306b9196e701865a9c730ff42704e37801a08ba71ac43f08d138ce28984de9c63144c26e4e2f845e17ec2df46118be2184202bc189011e015c0074e2d87960f6c26c4e2b8ade165a680c36d093e3402714c3cd07b611a2713c36f05a938962e085c90b8615c42c285750cbf104402a865e9c4301547104e2380ea19842154e21866e0b9a001c2890005387e208842a8b7b18ac2de4e1d87a611a270dc011035538662ff85b69c2f0ff426c83db08c138561e483d308c9384e08881351c2304140924e0f87fa152c26c4e0d873e0d826bec36f1af9136e1ed84da9c17004400e81068cbf197c03a834f08553826225809b03c9381e6df842a9c0b10cc32946298c6e18a2701c3bd016a05da700c6270ae537fe6d681a485c710441714dfd80c20bea6fdc6030b5204926fcc4a909b111ae07584b5047d0016332845a8007000c00281d708d608ba2f7c475040a157e2f7855e9bef077c0ee83cb002606aa6a2c289086635122c4c5890b8937d6208805505d137ce1bf8d509be3128c06c835a9bdf0c1416e4ded8942132a6f5c05f037137a615e851b0cad370e2598dc29bcf146c2a04de5816e02e4016428f825e146c1474de389f209f26f0c4e9022609ba6dbc2b5039e36da6efc11109ca0dea6e7c5ff0c1536be1fd82d48d3f0ab434f4da3821e139c1374da1823a0e2a09ac4e50a0d03a609a816281cb03a4072817e9b2304e40bf4d8f818611fc6e74d6d82720a7a2c8c1e1090616424d9c48b018a0d2241dc113107526be0258106935b11040f049a987fa136a0dbc053036d26860b58290933714642a04995825216a4301498f9b46057a03fc04300fd25fe06f823692ab09b4302c6050abd23de0e78d8e907713a413647d78b6a056a34fc12f0a361a7c0ad45a58b4a16da2c6c1111b410de647b87d70442163447b87d7135e0d2c4cd83b5017a26cc1bc89550556263c10d813902fe0a14139829d0532158c2968d3b013607821bcc58d135e0ed44d984530ad623dc3eb834b133602f44ca83b513660ec44d685190a821a6432289a1071a20ec4d48357022236441bc830905c20d1247bc351135e26541c6883b135206140888955014608744bf88f7015a35b46d780ce9bbb036c0834ddb80861aa40164dd98236033a69bc0431a0f1aa403e489d808e0b6a2c8c44b068d163e5758c490386306a2c6c58d044226bc44e89550b1e0ebc4d689a1014a0d2c098899b1a6220ec036818101e204ac69b81568b1f255411089af13660ad422a8119014a2db22c6c89d0fae16342c789b28b1b0d444d78183043a25544bf88f7058202b41d78d6d135a138c1dc8131132a16342be838d1a0d163e1a889af043a25fc0568955056a027c47b81831ada138c2c8858f107616942d6812902d6056a6ebc043020d37560a2829c9ba70f2c1ed84de9ba310140d44d058bb206a40098d049b9f0bbc1a44dcd81e2055a6d6cdad05a9372e25784fc9b6b04bc6da4dc9826a04dc0164db5855a36d26e3c40309bd13ce27985669b8b14a414e8dc3895e159a6e0c477040d36fe2ba85c29b7b14b414f4dbb856a2db26dcc563053d36de0978db58a360a426d9c44103bd36c60e782909b5f04a42d285909b5b172c3114dab8a3a0c2c1ce4da98a5e0eb26d3c0f102493696089837c9b4716bc2d281249b4316b42dc469f8a8216d62da869e9b3f017c69445b38b66180a683cd07107536761ff82d89b3704440944d99880206a26cbc17b01a536560988d938a320e726c8c3b1135a268428c83570a820e6430b869c9b1f146c2a081750d26179c1034d8181e205626b6c0731075350e240849a9a6f16b42d14d238d52020a690c4770411347631b861e873714641cd4d07822226a2681c67b0ccd33de08881248d57024c04d83468d53016c02e817e8d4f15ec2de46a582ee196a351c47f06911a861fb8d808d2f11fc24d4695808a1762084c011003a0422348c0351a391a3e1fc8d0289c7060c2714689877235b2340c0371a850b7e16782de8ce707dc69b465f858a197a328c03d19ed193e1fc8d068c9b061c6904619807e348a0cfc187033d081e160820683af062c0eb41d583160752171c2c505c50ba616282e884df0afc13741b7831206da0dac1890369082616082088407) (ReplayFast.packedGroup 6 0x2c5e220846295f30fbc01d81a495530fec71f4aa78d0e196254fc2610351293602c841505cd16de32285b68af315e430f495587923872059c3ff1b1902c605880b30add1a9e06f810681f303e433fcd790999197e05a8dc08c9f035c24f86a68c6f01146a54613887e0c5a2c2c52f028a0a7a280cd35045d132e0728d4c88cf01640da445189ce25521e1c1e915b10c3e187824b049a2a6a187caa104aa2ada0a5c3db03c501be023804b00de2ac40a58331155d052e026804700962a6c00582d9005e004c17f8aa7155a10440a58a9f154607cc1fc8251034a170c2ba844103c626b42348465050e082c299848f0c2635740e2842a8297012c02382ff154e2ab4208849f009a2a6c1fc8187005e0b240a586530b82193c551414b808e012c017804d15362ab417f8aa70822004c008842d08722aa418d831d07460cd44d98aa30c9e17042b882e700b20e7454e406f808e0134017801300de052c18783c3064a2af21e1c36d093e035c21f831d072e0d7431d859f15720d6e129815319f10c3e1fc8255030e0db40058047009600bc009830f0ca207a41ad83c31ace33e21e3c44108c90f0e24f800b008e167433e84cd0a6611a42208ad686b7061c187865103d207cc12a83f903460db424f82c9038a0d6c67c85970b3a19f426684cb0a66108c234842d0ca50d6e6ae8ad3041626b2187c3f904aa0db424f80d71a29052e03780d700160b64023804d005e0054009801105922b0c0c38b0707de0bfc57c841102960c3c2e085c30aea0d6c1e183c70856123c23243c795b607145678d3913590f0e57c835b011615bc02c8acf064a2c0418d831d13660e8c1cecd531a510d6e21f832516010c3e1f781a5034209240e28ae5159e09c423383d5037d0b5e21f831a829707cc576406f808e01340178013002201bc0a58abf15820fac280414b86da127c06b825507f2052c5828d151a11052e1fc825506da127c06b814b1a2a09540c386510c9a07a40e28ad9159a0b4e10581e107a634a20a7c44b0639052e1fc825506da127c06b82c91a1233d422885c90b8e0d6c1ae859d0cd2044467c84cd029e052c29a81290b421924195839c80df011c1988b0880af0fa467f8dbf0341002e023804d009600bc009801105a6100c1ff82d700ae002c1b6806f16120cc454c406f8022004c017800b06da0c3c0378b9506da0f9c59b81c9079601dc0d085c30aea0f241e383c319f90f1e0e48077034217042b885c90b0a170c2ba865f17020bec1bb863301ae0d7c1cb831d06462e2203bc1f516dd01be0088013005e002c1b6806f066230da037c011002600bc005836d061e0f9c0e48331078e06842e485850b16033403b8075001201ba1e3c1f3195d01be078806f014d0c3e1e583c919ae30d45c98b071c8e00441e38d090b8218cc2c9818701ae00bc00982c9061e318c029856f0116023463f8cd1063a0e5c31b81ff036a0f0c20a835f19920ddc17d463780260782187c011061d0f1e0e18c63061f34a40ff820b0ce631fa005ce4500160c3655783311501002e1e583e707920c34192833117da2e9c5f1849f03920c3c18e831b0b8217241cb83350ae218cc2c2817517ba0bec1bb835f019a002c03a433d8c0a09ba187c1c90cfd0c361e583e707922c7c5858b21039218dc2e085c90b8615c42c28575061a197c58b430d85f20bec1c3832316320c741d2833d02fd015e1e583c9005e004c008830f00ae0f1c1868b1f16162c8424f86370b8215c43198a4d06462c62526c31d06360e5c19a835902ea0ddc17d8b168c6f345c589430d87960f9c1e482c906622fb45d3849f030e072431b8bdd00aa0c342c085c100ea028c0d0430d882215c43298175061a0cd418d8be28c6f072424f82fb06ee19fc19285c117c618cc31b831c8cff06840f98bce8c6f0e5c1ac43c7955e2a6c5588a81093e0f1c68485c70cd21a3c55143c784a22a8a02bc3cb07ce0f240178015002600447298057078e2b0454185019a022ae21e3c49f01ae0b240c382550a022a5c228835b06ba0ddc1cb82fb063a2a3c548841108620f1c334859b099a344c67c445184aa061c31d86370c66172c33b864d0ca21334265842308a20f1a280c255030e331c725849f01ae0d741cb831d064a2bfa02bc49f01ae0f341f383c90cfe394402b8255039239240d1405787960f9c1e4833100ad05d6208805505cd015e24f80d70592293c5268c11049a395c116822f1c4219f426684cb0ad2146c27f85011caa18ec2cf8cf901f2054c0a7814b0242150434c869d0bfe05dc0ba805704dd388624f80d70c5618e41ad835d06ee0e5c17d831d185730ac61784111c41395e24f85f90be218e433b84cb09fe3952728c3c91ca2244c0e383311cba2fea680c2531a02054c33e859d19f1395624f80d706b60ddc1ca467f893e035c72a8e570cfe07240d18d158b8217242e386330b3a19a41ae8cf91a2a1332689c1491a2519fe72b8b350cfe39640e38b231cbb09c40df467f8cfe34045944e59966a127c72b80d70b3e15fc67c81491cb208fc5948d010cee18cc1ae8397076e396e292854c9cb3099c1388b23036f104c0db4e5784aa094c5944e559caa093412a8b269cab127c06b82c91226071c0e48b23164e2cd40df8d29031a099c105822d164a17c42fd84330cee16fc21184ca9ca7394c54c8e51166d))) (q (ReplayFast.packedGroup 6 0x2b5e56b81c515893d1e24f84cc988f311c5748ab9038a2b22623cc471832071c5f94c47838607246234ec598462e7c1b68c28913f00a40ca810304c9224e45388931d8a227a0b3c5630a9a059c2698d689e8b245c22b88ce9dd7246448b891310e2206477588fa9e87084c13f81ba9e83245c1a58910987730ec0e381c917dd30ee60281c3187516ce438881911f624642d989129e7f2a1c0f58a829a3307ac59c4c7d83d231f21e1ca9707862b020d1c053006a34640d14f21832a3c8262cc05500a6316225ac25b0a9903ae25a80ea9e7b00f45524f3b87ea068a79cc33718b93cde1f98d2e8813135c2044dab857a36aa775c56d1dd53cd62b1854d02ce134c7024edd8ac6034c6cb80b71e060a7a32fc0fd1db9183630685ed0cbd3cce5b581f718313cc65b68c6f03d2306a797c0e506c512de2b18565096d3cb61378f23040937360c08dcc9ce339c424b45b384da06042d98dcc9e5719c424b4ee79ad63b9c6a74f2982fa034a2a0c82901e225820acc51b025e05642a04f279d2208fa721c1111c8604d2792c0dd02053c8e2f68600932b26541364f219d2200b2075c0eb06cd33262508cc89e3f04e473a829c9d23038c7484f1d87b20f7c2464f13859a3c4a78dc3ff060d3c6620b82fc9e2f0ca45eb4d5d8ac635742a64f15895608ea789c2cf1dca3c4605e83449a3700d468d4f0f806a34640cf49bb89ca139c4dd4f0d888a0792785c3c91e1516d626285b510b13c2e1e5848c9dcb0f5c7724f0988860c6a783c0110026031a782c06505f13c0e22281e09e03089c41d4eff812e05fa777ceef0b413bf6079837586ae0dd277dc44503bd3bae0788eea9df303c44c74ef7822213947694eeb8302158c7754e1189ca044470885089deb15a40c080f11de712fc7744ef181e223ba25bc4d3096d3bbe098857c9ddb0f541ed848c9b570ef46d5851d1dbd3bae77484b90a99169608785a49dd3043c2738eb08c23184415c4dd5846a3752725c29b1c960a72773c14103c13b961ee848c99fb063467e4ee38876118a770c5630a990dd66ef83750c7e190a76fc64b0ccd3b760b080ff1bca05fa76dc43b08c93b6601a8d19182138162438e049daf15a425f85069cd332947348c9e9dab036c0814ed381e613147584ed184c215322e7c5cf045d1b1636186c507c904ae079812a9d9f03cc213856d025713140954ecd9cf2209c765c82d01ea2022764c0c702fd3b1e26284c112553b160d78bb29d87024c0f04ec19a9a0eb275fc0f310e916d625f84c1106d05662da81589d7b131c1bc4ebb898e2fb275cc4c1097e23ba681cd0313353ade30485b89d2f029474b4eb5897e119a2a1c569097e150a759c0a5056a03c40ae4eb19c22141a0aec45902ba16d42a14eaf8142220a756c023003a031a228c10f08a13aae08e827c9d53044c1bd489b9d563aa444d4eab81de03c44cf4ea981e622d26b7c0f11add39e67548e7911013aa607780f112993a2e02a8df519ff33fc03a415f82be3a2a753c0ef02493a9615f84e90c0a3782751c35706f53a8609682251a9d3a7e68781289d3b05e413e426d821e09b274dc4e506f93a6608781249d2f03bc0ae466180aa198470f4e9581b6047a749c29302fd169609785a502493a46073817e8217139c087810a9c8704140944afd960a2bf41958a948faf00d460880551a31119e09481050a0d001600285c4882b1054233450b999e2e441948cc0861f03941b3416582621f5c4cd415f832e0c3c558824915c905760ae816502bd059e2b18e428257142c34585a9024f04ac0b381269d1f092c5af4e8d984e2cd41948c2e9cd7206407788708ceb39ac613832f166917962f286749cff0514150406b80d634a2033c0671cfd17362e6842a9d170c3c5614e89898204d2743c069070e0bea742c0130036020a352c4e7021e1a9202ec05f00ba09f2741cde102263862740c4dd081139fe13b81be9cfb17fc6f04abb80662aea73dc0df04751986330807492df25344b784c112d9263e0c0898e9cf303cc4434e7789ce142273ac25902c539ce09c829c954f2a9c2844e718d0e19ba737cb67064e2d8a736ce6d18420cac5954e6d86660c9c5974e6b865a0cc45954e6986522db2715ce2b01f5399e26384c512f539966628cd306522e52731c0e30475398646c84591275397e0ff8c7e9cb317c41174e57894203541174e5582a62232116c0d50459394e00d81e09c97025c0f04cfd859233f20d9c4a3036517de12285f69a030fc46804d1587de34521adc03906b535160f78d449b5704cc6d54e3d83e2392a608c035182106de0e381b68d03010471e428f855a0a3a328c2c30d01061e0c386509ca302f43514e4b811610cc0ea4e4987ee0b52723c39f0639352603083031a913916255825b09bd09b6273826c9c7f105c17c4e3380ca05fa710c413036938766e1823c9c0b120c1f24dc1895613626bcc099074a0c72116c4a10459359e09a8d618c821a0a54fc405153d357620282611c6518ae31585c89a73381c0d14d35808a06aa68ac1c90345342e01f82d50c3617c406a822d1b463582684c2590d4d33fe2c3862c8317062c1f48e0499fb03642518e2e99eb008c009810299a301242ec469180a61a4257cc1f304a22be2664c0d9045d331e4b5897106ae25d263fc41300a6071c0da4c1187de342a5c0c5a10251) (q (ReplayFast.packedGroup 6 0x15c431882e306a6296c06680a314260c0c75783b112c53dc624a8a609a3b0114030830301053466009807c8c5718ac1714a7f95f2295a53ec255170d299e1978a6694e30e7c1bf836094cf299c50f8401065a28ca533ca1b065e0c8451683e7008228d41e68a2f144a0e7c1288d5b029e287451081e706de346251ac369146929461978a30946b0b5468e835987720eec24f83589437286c7b98a669437286c53f82d894373de450d8a7d05fe3dd4538862d00aa161c69f8a51146a07240668f709ef710fc7234f79808e189453fc3ff14fe0cc451a42e3877a0eec1714f77808a020a7bac3bb060a0bfc50d8df514e13dce1978a349ee300c403a46ab88fe1aac4d6445b8a720fc422d4f6f89a213547024cf3830a01cc679414f8136053a757c0a31d5d20d641a80730f953db64b489490982259a7b5cdc30471202e4388073101520fe4828073107d3af625f8ebc9ed312c425685669ecf129c25285669a43146429d4d0f816a3482276c0f1024a343c1bd44eb89da13ac1f24f6589ca142274dc1111d353d8e012831c9ec30fdc30c84a10cfd3d5620d85669ea334f42b34f459d8e3d127a4c4070be53d161bc8929098e24f279fc1910431157e1de82c108ee157c1044cd599aa330a79bc3c907a6118a798cc0503de30620b2c183056a027c0b24f1380960b6a775c447062d3b7621e84629c5f158c24d4d01807234026eac3fb1ea134562278f36988b14bc6ea4b87806a3452035c41f00d52c160c68e2e8bdf0b042f744b5885a078a16fc015003a020a05dc221017504b657e8f30817704b424582df0176311477584d709a63c4c702412d9dd6135c16f80bb05ba04b458283af1d0e086c25a89bb15fa2e1a16fc0bb00f63b7479f83011e223bac26b82de9e7f04b458284091dd63b74243848b1e26120c26983e5004a02ec1818f111e3b0ebc18e4eeb825a3b8276ec0bb060a04b41d78e419d0e067e0cf8b8695fb390457e4e8788860c5a63ecc3318fa2e425c3cb87064a0cbc65c4b8796f20c845c34e4183f207bc0fa8b2495fb2bf459481eb16952bf60fb8afc988b005c00f8082936b071466a4893983216ce5b581e918d904b62a580bb0c6e10ec05d8e411d0a0ebc18e83b518b2086c02f853304820a0c13f89ad08ca03441e483e7079a3c2c775830f1e220994743822502fe04b42d98893188a39544da8c03176625640d78940936b25844da89831dba06bc6b745b3919e21c405285b29e1f121c6fe8f1098b3011c6bb4c4598b23112775c0431da93b961ff82dc80bf017c7a64e418a9602ec068821b04fe0ed47204edd9aba3462622cc6118863114768c32f1651300e6548ed1180607b45988369166d3b460f981e716a20da45ab4e41817601ec6a58f13060601e421d8edb068a11941e68e411daa0992720c5631e4239047934e559382054c5d84dff86da2dd26d6c321165d35be59181ed17dd35760f981e7167207145a94ca99aba3d82622c04105aa187c3348f47195207146224cd599aa0dac5f54d5d83ce07cc5a64c17982e2ca268cc0411bfd2e8e1b4836f174607145f34cc7976207146b98cc298632e8c6188ba897470da41b78ba298b331845d98c5906d20dbc5e54c5998b23b12630ccad1896071460e4c439886305462cc1c519392ec65cf8bb1038a2f5256ccb47166e07145c949c1967e2cac0e28b768177088405d49bf937e0d2c4e048a5914a0d2c455465f86160d5c5f04419883206ea2c0c2311ad502ee7b18b050cbe3d8c05d821b096a36b47a285811a6226ee4af834b12c916060d1858115b230ea32fc28304fe26ec7b180bb0cbe3baa615c1f316a916060fb8580960b158c76844b58ac612d257ec1f103f22ffa56cc1f11eb112d62228efb096a3b9a4ddcf631b5a2b320d1c1a31e7d16060e18d18834707c40fb8ab4833f0c8c198832d16e502ee6d68f63048203242b18393076a0e341d780d31a6202dc05c80bb1dda15347818f091e323b746ae83610972096c131827f033e311c56681a3160a2bf20d1c49503463d6c6638f48833f067c2c0845710d217de46588db102a234c0c080f10ada3ba22c0c93910f623644858927125a26ec4108933055235ba0cfccd91dca17dc62c80750b06170c2c08b91186607cc0cf45f795b22abc57f8ac115c62a5c1e1808d087217da2c0cc5900ea16042c185710b8619346154b0586622d0a0d1c1c90346071c5cb8e5516452b365668c611866070c5824acd9e1e2b040e28acc9e1f07247aa4ee59e62312460d8aeb00a63c3a32fcf291b2e034c698816301763b9478e865e9db73c2c76d4f63843610ec6988f0b08c93d8660081ed16552ce60f981e71671227e00b889e9ebf0a240d94c0983ce2a1a601cc0918020da46014c17982a0ca460b4b439666070c5a14f5b9eb62a0c7aec1ed1569068e61d81a303da3d627adca8503d22b5a542ca85038a2a527accb33038e2c8a0d1cc3b033a068c0e481e916853d5e05d80d29e870b3416583069b5b10647a14aa995520fec0208dac985b0fdc61a4bf9985a071c5fc4f5597f6071c6194f5387de335a7a8c3f307da30ca7a7c3ef07ea0fec6604f4d883234a27a5c419042634a2350c0370d413d261918afa95c3127c2508ae095573d245528aab06d22ac27a4cf4906de0dac5814f4995ee0db45784c3186d630c20d1c1c30345) (ReplayFast.packedGroup 6 0x1fc1dd863b140e18bc314463b80020ff431ac001097215740b481730aa60eec31c885d08a629ec213881e8be718940cf44a981ea021c233ca43066228721adc1450a5e0a7219fc07f00020cfc1dc83bb0726280c1d883af077622f442f84b90aa628247598972867f01fc00083bb0a26276203fc3b9067e01fc1c6838f13bd0d061fe849a80ff01fc1c6833f017a000425c855d077205a40b98553108a1f9c233807312290cfe000833f1ece0ec41c6838f1c1e126c00086310c5218bc31d89e2867f0e3c2b2807f02fa0d041c5800109520cfc1d7835b09b10bd61e883e309b101fe17a800107620e341c786310be618d403f874506920e141af4745800218c423f8e170e8918ee00084b90aba05a40b985530c751d1600084b90aba05a40b985530c5218ee31788ab108e18e60788eb08c5329941978a3280ff0d1c03f835b08fe3b8c3144635875e0bd22f9c2f5075e0bd41d88001071a0e3c25c8553115a21244f38eb312cd161e1fe84b79ece13621afc3a30acd0bd617a8001096e0d7c1a38345090611fc16682eb0b0e100c2f9801707c9161e1c783b90b0e27721afc38d06bd161e31a884486bf000425b82f50c620ee41c78745108a0d7c2c3833b0c6a126c4ee46358772277c00084b90aba15640b481730aa63ac428380f10d0a22a433d83b513c218bc29d458787720004422838f13be12e42ae816902e6154c1a4847f0a0e1a2c2d481290b0e01b406942f5890e0bd41a4452782c2040a25bc4b7071a154c0b981690772157400083db09720e3c42289df1d6203b407888a919c6058a25bc001095212ac25c855d0ab20ee40b481730aa60d1c1a2847f05d6149c4ee838f092a21144ef85071da61a144c8867b096e14ec4f04527879a149a318c40305b10d7e16783fd06bd18be1968f7086b700041fe840306b518a653a832114c9130e1a887ee86b70d6c2618a5c827f04fc01645cb9ec60f922c3c9dd06a21f9a295c1451b51149e16c852680ff0d6c1918a5c8003000403f8a31064a29ca293c35b14c1130e1918a6486b70cbc1908a2c86b30e142b343538a4e14ac1f242e588fe0d1a171c0bd069100367b48360800301fc0068a1b0c5e0b8c1cf8353077a0eec5368a7706b60c1453083f706d228d41ac800105c90d6e53b835314da0ef41dd8307142e172c02a835905cb18a4172435385fe0c0c50b8a6114ee00dc1fb8a3485c718bc1718a1b077a0ee41dd89ed06b60e4c50184bf098a28144d2835314020d443fd80bd01760d241818d3086a70b8c1dd83b9143618bc1ad8393140612fc50284c3077a27b4184807f001a123c23f863105fe161c530832f06a518c61dd83b9077a27b43518095063a111c21f854c8c5f0b8c1dc83bb13ae0b8c1cf800d05b201fc50d83bb14ee29841b489cc8c57026418e42e380fe294417145cb9b1a29dc1b68a40880f18a468f42e380fe00341c682d914c101fe171832d080e01fa2c3c3b90776126c50044af86fe0e7c72383db06c112b6105806a880f101c00682ff05b1101e1718a1b065a00341988a291b1a37bc69f84ac86b70ee41dd89f2860327b41c689c885c70c04171835a86bf10fc1f242e3801a286c1af86251a7e36740598def005e0bfc256840706da0b8a256ca1d141628ac50f862b14f90b8e6ce82ff001a18940098def016634fc1718a1a880f0eec5068a37147607240668e8a85c7101c256832505c618b42e584af147e3dec51e435f801a286c3128013005e012c023804d1b3a0bfc1af8359080e0b8c31685870b9612b42578a1d141a033402a8d0c895f29f40c38a0b03e62842256ca1f14960c947bd8a48880f28ac53583251ef629a21afc63b0c6a172c31382e306be28ec53e8a4686bf0b6417f8a1486b70c040068d3f05b237bc52784071466033450c430186020cbc1808a3314360fac006832f06420d4e516843f08ca11a42998549144a0d6c1a9835f093b12642b3435f893a12b42578a2f14460da41238359099a18e433e435b88fa159c20d835b0692025478e435b875e0c5a1a9c2cf1abe0f945108025031e06547238a1f144628bc02081e71ebd0c065328a29001a0ee41dd83530c5e15c431982e314b60b341808a45031e0c9452e843f08ca11a424c85490ace106c1ad83e486a700341a980cd142618dc1808a4486a70ef41a9848f064a119421f8a5c86030034180832514ba10fc7b9846486b712746e18f6914aa297c06c835e860329fc50d400d801a286c180835a8b170074081440787760c1417f8a1914de00d40e48e8a86030c0424a8a39060212541ff8a33080e293c17f8a6f05c618b42e5858a86030ffc2038a6706020cc450f8a5704a22892180c3bd149e28cc2c585c10b9215c431882e306a629bc06683011431299e51c83cb06620c8c51682db0026002c7238a2e94730ffc519832514ea28e416d4a57860a282c01a81c91e7617042b882e305fe28aa51cc3ff0796004c0058e4714f1162e57c8a5886b7003451883ff066229ea006ca1b14ce0034532807f866228a2006c3cd080229845228a29064a297452b8af90b8217242b8859d05c6296c5388a5f06b628e400680c9019a284c030830300fd00362008a4514c2295c57c85c10c6617242ce858b03e600ec1dc83bb093e0d7c1ad800d01b228e40538a55029209640434f73891e0ef41dc85c10b92)))) (q (q (ReplayFast.packedGroup 6 0x56c2d585b10c9215f408d85e10226138c41e8d9310a60d7c27c81fb1a52065c0e5c1c9168505ce19f816d905a086c0e5885702e60734086880d1066073c42082210b0a2154429856d08ea05b41028859056a11544cd881d0d36109c79542058442215423a81cb10ae15b40b981cd0b0214946b5883d044a096c40e81af09ce1534213826b089e3cac300416d844221540b98833039e21040e58857021a203441b82af02da20740cc84270a4a143c6cc8c1882db04344068837055e088442a81cb10ae13742da816d1039072e141821b103a20dc0e58859105a0664086880d055e05cc0e68833039e21046a38d6b027a0a0411d883d07aa0f340d781bb03522fca0e5c82d039608120fdc0a508b207f20e5c81d106e0664140883d03f60d640d781ca83f711542b58837021a20341598173039a379c4cd88410b0a214a0e5c6990d2617542f381cb1a1e01b4698884c82e7086c0b9828103f5143e2a68dd1183107ee42b822110aa20b40b9881d106611d42b68427021a203413f8837055e066422b81fb0bca125a0b9c173040b088442a41738bba216441e81730a1e081427488510722210a287c283106e089411388410a4a353c6b5809704363c0c4d685670a1e1532102c81d107a08141acc21b1065081623a81af06b208120b9c8570bba21642b6883d09ce086c419881d08ea06bc2138f2d040a05cc2f585e70bde1a1c33585150a0a125c25c844f0a991776416822110aa1154086880d056a15ac41e881d043620cc0d78475040a17a42f385df0cd607ec24b8199084e20dc1418856868306ec0dc83d31ca504361a0821d02190d0642a810d04360cfe1a8878282e332bc0f88c7082db109c656410d905a0ed442c8459103a20cc1a0883704fe0a0c41e8857035e139c2b4816d108204e40b8810d0c0217b410181cd1cea0a620b8c4e7035e05c4056826f0f061804110867110aa11d419f416d8556146c0e7863502da05c41488dcf04dd0d061da885908b2207441982b103320d04420851b039e07ec2ee8607052204cc1d88852868320740cc83b510b20ac422c81391092306c08c849912aa08846e28783069a213442183930d56363c1a08857053239742608c609093069c0b1484583ba14b60498efe821b04e4135826f044a043414e82991b2214b46bd46358556073c28d82030bd617a42ff8609134209ba1accf2304d50176424805d0c6a0ed4110828506b201ec03c885b0aa60b3c422485b831e065417a826486b3058c08c8061072a0d640cf484f855604b21accd2d19c6120c223835905c521260308635076a0e3c1c9822102c621246968ce307a6120c6fe82e2909304640cf47fb9e1e0d1a278ceb911f104de3fd8b95065a2dea030c30511390176140805d076a09fc10d8635044204da02ec07900c20e542788da101d6017209bc163026e04e40bc80e902322124427856509e20c0c18282e30aad213e13e8f4b1ea2367a424c139023208f41ed83cd19c637bc0cf46358c6a034413f853e89e313c427d8394908b0b2c230819e903f0c941978c208ff70cbc1988cc48fdf0cbc1988cc08fcf2d041b48b468ec310fc18e46358c6a01e41c6816101a21d7e74a817e8c770f7c1e884688c6b05840218d228c5f2cd40f38b548c53047c0bf43f387e60fb41fb8cd68b130fb461640a7807606942c480a68abb115c22c89fe88c30f741e784608ab3064c79f45578632067a2a9cdc902c506d672681b48a7f036c6eb44a98c6e034a204c04d1e910d7600d8d1881af035c1b68301893e0d720b4c53d0aae125a0a1c64b0c8501fe777812480030ef4000807f07720eec180400180fe000425c855d077a05a40b9855307760ec42548143071e271a0a1c3af076200041dd855302e605a41de855d097201fc2548631081213641ed8469028512a61c68393116227a4427863913dd102600083fd02871024314413f828604fa233c09506351026198832d1451101617f8630867f109c24b407f867e01fc00084b90aba15641dc8553077627cc1d789f9080a27d4229853b139a1a641c986870a0e27da202c00108fe0eec03f833f077227cc1d789cd1ece0d0623f83410726136219fc07f07720e344e7838f071a01fc00084b90aba15642a983b1075e229c4e989d50a0e1a1433d853f056a258203fc3b9077601fc31783b5067e0ebc45c433f867e18bc1da807f00020ee41dd83af0a961d843af8f350952269219fc62f08ce0ebc3178001080a100c1fe8409067e01fc2ae83b902d205cc2a983bb134a3b4c42d44678c5e0cfc27f807f00020ee41dd83af1ece152c26f826310b603c4233462f877618bc03f83b9140a0ec445f833f000212e42ae816902e6154c31c88608c5f000419f84ff0c5e136425284a700fe12e42ae85590aa60eec31d83b10c6a159c23f88bb08a614ec34c86870a0d1d1634c86871dad18d6000833f09fe18bc26c84a5094e159c23f862f1dc60cfc03f86348c77000419f84ff0c5e13641ed807f07720eec31d86310c4a004c02382ff063a34c41a187fb08fe0d44500463b80fe000419f84ff0c5e136425284a70c7611fc2b3463b87720eec0008a011c2e18ea317c07f00020ee41dd840307fa1a5c31783b1140a280431dc4530c5118be00083fd0d2e0cfc03f83bb0c5e22fc45d845314f6109c43b462f80020ff434b8403067e) (q (ReplayFast.packedGroup 6 0x1c7414187191dea1c52103c1950326213436b83e307a21c346b582990e3a05ec159826b059a13840ca818f040e3072166c01719e10b2e6258c1d03862bb2135c6d70e1a0acc0ca8029031e005c363810101de09ac5ce4027828a009a150c195032635aa10fc48b1e1108267b28d611d3506b628685668103071c5d9402b95c22b942518b02804f06540c9852f054100866cb81628033009c1c980190e420a0c01340198042009c00c839306a21ada00cc2cd059e3c441208027005600641c783930e861b2c39f8741020e0204079865f0e8d02061208021091e0f8401583cf00320ebc08386cb0e821d3c270846101e6114c75d40218786020401083dd0d7a009c16687270d6e394410f873f0e2602d423b81af041217ac2ff8de1071e1d0a040c3c30e9100860648d591e861af439383dd05961af400c8021019202041eb81bf004e0f8401583cf0a2620743898283035e08ec0d68721159e2acc1258ac6859701b47a186bb00421af41eb81bf059a1d2437786cb0e4e087c0388713035e0b2c62b81c9189e2fda165c6bd0e4e1d2410f8713035e0b34728873f059e0b2c79c83ed05d10b2e16582cf066e3132174c1af004e13fc20884290cba343c2b885eb1cfa0ba235dc6bb0d95197e1ab865e8d7b0a0401346bb8d6e01cc377458d89d21af2295c54b08d10f0e1c980268347068c1e143dd804e0e4c377407f877203c403f42d186ae05ae1bd816b0735009e013858d07c200ac1e782cb00320b3416782d10d761f5c41c875109b20f7429583b10e7a1cc425f8cb306421ccc1b5810317c90f7635d83e1079e1d4426c858d059e0f7438d832f17120b3c168836917051c6e16582cf05a232d465d84bf0eda0d5c38d874e87bb1d4435d87d707c20f3c26c88390b1a0f74165832106461ce425f846919891d4e19787548ea31aec1f082cb059e0b443a88753065e067c5c18e0f0eab0da45c4475385960b3c0cf82cf05961d441688cb5076a1aec1f0802b0032383c65d836d02062f4a3a8c3b50d760f8401582cb00320b3c1688321064a067c5ba8e0f16f60db40818b148e8b07d40d947398eda0c2c3aa4733859e0b441908ccc8a871d142a146bb8e721d7435d80270e6614941e783dd0ea211942a647518e721d7416582cf0a96067a39cc2cf059614cc39c819e8e9739946b28cbb06562dea39cc3cf07ba11a2013c02710811a260c28ee882871af40a186888cb70ef432d471b871a1d9a013c3af004d1b862728edf0d11009e40e8027050e00ac1da8147079e0f7416582cf033e11941f08021004e0f5c41c82210932031c335817f04f60e2427e46bb90721d441a682210d751b3e59c8d6e8d7b0d5c754465f859a0b3c1688be1066e2f6a2c6c76f10721d4c3ac82cf05a21c6c3a5838d0ec616341d8876906160d5c1978b828b1b1dbc3ac874b071a1d8c36788390ea600ac00c82cf05a21b8408180f10b1a0ebc32f87688b1b1d2c36786e103021af416782d10eea0edc2958739055a04bc2c6471b90ae1da41d788408b1b1dbc41c8753043e1c6c05a82c1077a1d641c686cf0ec616346c048578ede20e43a9875905960b3c168830b196a1d2c1ab88568d7b1dbc41c8753069a1af242bc38d0ec51dbe3b782cd059e215c788834b0ea5215e3b783510d79214e1578e9690830f3c1ee82cb059e210232dc4770cb521461948ca6909b04e414c48498ac21532420c469033d20f615588f690730b341678670906f09ac103482d84f206fa0e5c1cb1eb1207610e87d7879e0f7423282cb059e067a3d4ca8b18122a0a349c56d084e33ca338c47f068512c625883608cdb19b412882068cdb19b45d48247173519b61228253182519ae2a485668c6b10ec21e85668c030d441a587a88bdf226c40780f5107117b67368e8c89b70f2c26d45e989d2044474f8da48bcf3d3c6ea8c2707d230922f2c09902fd178627784fb0509177e0f081dd053b112414e45dd86622cfa2eac7ef17221fbc1968b768b770bf41e9831e8b6b02f405b831a8b63128411741d7851238dc0eb45af82223a7c74d45ab88fe3c62005c2db00160b6224bc66d092d160646787bb00e620a22a8c4fb1d55143e75787ba8897111c1d1831c86bf026c22581e086b33da41b3434787463baa19fc40309c10c4e2b8817486130e7c1b3426b8496094412a8bbe840f081c124824f1915081e5e88243178508161208f448407043c70c826c83f70f2c1ed84e0839b07243eb41739b8608fa0b6c2111a51056e15f810f0b75043608688570726210a086c173021a0ebc429410d821a2034098800102da1e0c086880d105a027c0c18351108621541c6821d10a2207441982c1015a07340ad82af106e09fc41e81af1d0507360b6878302e60d4442a821d106602b41608843071a2144272881d069a213423f8001105a043440681830b5e16ac2d886870bce15f408d811309c620f40e68203040e15440fd41cd839a073c42085251a2209d414d41fb838e14220b9c16d0f06210c0b9834d109905ce41688590ad205cc42a847f043a05b43c1810d101a027c0c1838d03f60d1c0bd849b089e1aac34f81651082214c295852f06ca0a820fdc85902e6215410e8001021a20340fd812f026221044298315062607842c241fb86120e344288d8f08fe05b43c18833015a0b0440e810d101a20b415a809f0306) (ReplayFast.packedGroup 6 0xf3e00c8dc88787006427543bb80323dba174c0191e41059e00c8166859f006470242cd80323792150c01909090a3e00c8dda84df00646b4426b803234ca134c0191a55045600c8114822f006408b402d803200b2115c01907c900a60148017020d081e19583331899080e06a84a11609074e61d8ad71569057615a815c83a30fec2c441b3857e1a920acc2ad02b10576052815c8337072476c419387763a920a6cc8d019f0cc45ad4027819e0ed401340cf829a064c06783d107be088436a846503a1064e0a680cf031e0644369819b188d05360ca8193004e35ac14781950326009c6b580cf0dba00940c783d107be053411086d508ca2bf40e78268829b033c35781950326009c6b586dd004a064413f819b0db61b0413586d2819f033c0a68019004e0f8c1e883df07b208840d983af0e02172c05e822a829b009c0a68195032635ac012818f0322074c0528203051e1b3c0d7827f0e49080e0c782cc83a700940e782a903a506ce1a58706829b06540c980271ad6063c1e883df019e088423286ed0dca0aa409640cf819e06540c980271ad60094358814d0d69033e06480cf0366080c372814d0049080e0cd82a08367033c0ca8193004e35ac0c786ff013e2ca40ca8193004e35ac103414d839e06ca067c027032a064c6b5828f0306009405680c9032a064c0138d6b0582007c0c8801704fe0a0c03e82030e4a1bb439b86c909ce06bc039810f04de283c301859502ee053406742038192007c00b807d050609fc0c18025032a064409782a904061cb437a86cd04d706bc039826b05122b1a101c27f0dfa032400f801700fa080c14482cf0dca09ae0128191032606bc0398ac484070f8c1e883df07b21b1401280ad058200041014207840e1bb2134c18f032630ac60341b383260aa40528b4a83472fcc61c81e91679000e25180030365009e0128195005206440c9801707ba0f3c01386e50e1606bc2b58269109a0a6c36a851503460b3c37d82b301de04045d7426987ba009c385856b004a0f3c37281af032a064437f851b034609ac37d8227187d068e01286e5035e11d4160819105061c24361842709ce368c5298604804f0f3c1ee83d107be068c1108463004a063c0c88193004e11540e883c3035e0f5a013c027079e0f441ef81a30442118c012818f0322064c37b873b035e073c61c8c3d03ea2fba013c3cf07ba0f441ef81a30442118c012818f0322064c01386f7035e0f8401283cf03460f441ef822108c60f7401386f7035e064c0c781910d9d009e0ca819305361454426802704ce009423a818f032215ac22a826905d20f5e5fd81e7187909a601282c1032a064452c8c49191206bc1348d030de10f3e01283dd08ea0f441ef81a30442118c0ca818f0322064c1e78027109a10a439486db0dd61cbc37e82b50ad611546248c1b038a0f5a1e7c3d107be068c110846308c21bf41e781d088c300941ee8475058206540c8855108c21b9438586ff0e0615ac28d83bb05021c2427286590d0e109c7b241d3831e06440c98c3903a62ffa230c3d107be068c110846303a209fc13543dd87a20f7c0d1822108c600940c781930de61dc438383dd035e1cac214884f0e6910a60ca819103260a6c14c85611d390f760ca818f0322064c1ee8735109a1b7c15a83e198722fcc0f58c4887bb00940c88193039e0aac61c43d7892e266a1e7c72f05561c92174c02507860ad40d786da859f0f8c1e883df07b21b120d1c1a30dee1afc385874d004a02b41c683930eca1b443ad8773022201cc0c281290b42169c320811b1bbe138c1ab86e307621daa0d1c1a303360a8437281a3031e064c31d812c834700940c7819103260f0c0d182cf056a0ac436786d9035e09fc36d42cf83461b5415986fb05060ba20d1c3c3004a0b040ca801f0322064c00b884d0c7609ac1d8827f050601f40d182ab0d621c1437e86c30e1202b41dc8133035e01cc0c282cf0405068e35a86ff0d9201cc0d143c3832a064c37282b505561bb442686d285d3063c17a889e859f0a2456242cd840e2ca2150c18f0322311a147c28f05421bfc15786dc85430a8c15286d4851f1bec38f82a90db109ae13586fb0e3e0aac391426b84d60a9c15886fe84d71c2c151873a8347063c0c981a28337007c00b807c804b066c10e80248453072c5428a82804b08a41ef83d108ca009418d80170be508ae1ef83d108ca034c030819e845303142458558828713a40a142078322081c59e81c516d5081e0c8819303d230e40e9c1c518d907460c9818f025906c60778073024d066e0cd86f8833b09b46e7828e83371ba40cd83c305060ba4386419b8d8e0f0c00f818f002e066c1358221059a1aca0cdc3c3003e06440c98017033630e40e18ad3054201f20cdc19b033a1ab4103871107860b3c38781d303a20f3c0e283d7045608a40d843d7832a321a1e7c6c70786007c0c8801705421acc03e807315910b3e37c827f0e1a1ba40cc828107860a8416743c3840e1c441e186d705521be21e1c3c3076a1c721e1c2070e220aac37c42e98dd206641038711032a063c140870f044e302a167c6e90d66007c0c780170d8e0b3603e807315710a8637487190326088438b826b0df2109c2d9426b8dd21c640c78717084e3062103c1950326213436b820705320a6c363819102f2158413e870f0542))) (q (ReplayFast.packedGroup 6 0xb3c69d49d79d2208f24e7c4571cc125ce4b985cc939b395462149c9966a054c5d349c7938e054c5d883211741271e59783211381196e0c0865a936b07cc5c849a99e6632aa4d2c81f033d259e18d819e8ee70f6c3b9491593362ecc48a89668faf1f5c09649a189361a5c784499b98623b124ccc4131a7125ce55488a889870d2c2614967998e2eca4a2cb951d1e2cd2096cafd025924565d189b491ef088408c48bf96260c945e4466d80f603446ee43dd8cda0f72390c32f0e4122a63ae88a90b9922f637881629173326c1928b629163122c78c48a9938207141928cb6914f053c2e9489f830a16ba44ec17902c5120e1a282e3090635e2226c5650899218611e8eed1c39217e01f8d8485e30c0c6d0426985e209a2369c8cf12ce109c4b246d18da21b4c195833317a5118e1fe86350a8a118a3a6c443062d0c2672383db06110ea61d4874c90b73a4478a485988860c72366ceed1ecd110e22186cc90af109c4a9405f80be0b8a223c443088e1b121b1c39f06c5213e0c08ef6908323d41a588ec8f9b21041a8834b0f9921063ea834d133120e6224844503591f5e3eb835e8f2701043c94207840e2cfa416c0bb0cd5207e784881d8896159a3fdce090faf26cc6774793807600f458a4775829e0d6c7044773879a118a3b8c8d30edf237440a88db11963bd4434419d91fe24ac43a819d12111db669e8d528ed700546aa42498492093c1218bc08493321c1248bcc8ed322044ab82ad128d154e12785528d8715a477943d1804e0f42276c18109d9173e11086c28b1300fc2e74529807e1622271c36f09c508d629482348ecf01046d7423f896608fa3b2c39f07960c7401183cd06cd01fe0c0807e836b06240da4639830218e23a9c3210ea5196e160865a89db04442764167804e059a3b1c5d300d51d766268325167d1d6e1a688ec8537006c6944235846a0a6a3acc02705991d561ec81468ea31d445488327152d1d46199832915fd1d3e04b81e48e9b03941ac44f389e6159a381c1bb0e0606e23a4c09906311d1e66d8d288de304ec3784743835e25123a0c06b060d1cfe0c08da68e7b0cc456646f18ace04e4378473b865a0cc45b1473989f2108239bc00503491cd66a981ba8e6715440358da08e6307240e18c5c8e5f0fac356472d83d22b4a04ec179013a0452395c02301321c721e7c3cf0ebd1ca627c866a8e4f311c0e5cf5b187607b40e5423f852e039c11f413d853e04f4302829a8e4b14bc7604723822a00b40bf80e704f916ce364817e8abf07142d940b5816a157a2e6c81f0b9a2caa390c32117091c7e1328d83047d0f866cb83e08e3b1aa4314471b83962a4227bc6ab135a006c17e43e19a620f82178c4f705e1173640f8dac836f104c2e681b68e330fbc35645b19ac616c22d5c5ab09351c5e1918b848e2b0d7c0cf471383d607dc5a9470f87de00d438746ad838e1ab2317cbf9157904b6096862f03da07cc603471187920f5426c470f83921982386c27b023d1c2e0f78b4c8e132cd41928c2e8e0b1c14737470783ba1b24422470586563382381c3c91c351c066248aeb038e32aa37fc1a90bb20f2c009831a8dfb311c56681f503f2072c54146fb9ece370c13246f988ba117c13486e48def043c6fd8da282bf057c55588ee8deb025c0f145098ada14221fdc3f707f6345461b444d8ac2113427c46f38a5e39fa378c6350a611bbe1fe84db08c51bb67b389a88d93006c36443e187c20bf2375cf691a991ba666d81b88dcb13e42b346b38bb206a400886b28dc7354c0df46df84f2159a36ec43d0a5208aa279c4f309ee08aa0b2c56902c90bc617884208db7104458246d986d60dbc5c746d79ed2132a36acb1516420da458d46d39e2e2f8a368cb15163e0c9c58c46cf87ae0be227cc4f909ea08aa366c4470acd1b2e27e85668d93008c08f46c79b86339a2f7c89b0bde0432362c5110acd1b0e05d8ee28cff19fc07d451f88d2147c11546c1814a028c3ca46bf8c6a19ac23446bd870e0c1a35dc4fd0cd51ade677819e8d6b13f431a422d96262d8c5b78b59045a0dbc6b18e488d670f240df46b1883a20b2135c26b08c51abe31a822a8a57123c70f43c387fa14aa135c3c304d51ab602984131c451a965b3833716c907066a981c08cbf197c352877d01ea1dda352c0f101e61e4a32fc7830f9e03bc3cb463b8c762cd41f48b328c770fbc1fa8b908c33045c1c540e381c6047a306c42d0ca918166e1823a863f111c18f43a98752159a0a0c141027a00b2301c2cd01a517ce0668aec87bb20dc1ee8b9c8bd7082c1af45d182f634b467184830691173e1f58e268b97327c1978b6c8b7b0fdc6c34595849a08b22c4c36f0c32350472444a788ae11644f244a587fa38e40fd84a5094e127423145598ba616422a9c1530a1b07cc05344e987ee13a226fc3d509bd13ae01181e289d309346be40038512000a271c24d1ec1128e0098023020d125e75b8db0890b0f6c1e6846488c30b6c16c801107920be220ac4e91076105c1be84a30b9e10520d1c6cf034510a634e86170d321914168441789d23aa21f2c585047d0f8e0e7860d1b6d0f860348e3287bf34c41ef83031e210f7e05e87fb1a610f7660e824d1815030e061802c85cf16f417343d98a4615321ebc4171ea90d4e2e88414803300641a9413f803204fa1e8c0190aa5) (q (ReplayFast.packedGroup 6 0x13dc37983290e4e0ea444043298f4a23a410283290be50eb63d787aa86cb1efc3c887b90f8e0d943e24233810204344598233116d0e8e3c7879701032aac04083ac86cb3bd43bd423380e6227a0acc30704fe38a424c8a7308d2100410e895502b20e341d8858b09ee14c4426823304b21c7a0cec99b075a26645d94159860e09fc714849914e611a4200821d12aa113c1db819d01da09646f9838d06b633d427e84f7103a0d940ac87310edd056608687ab1252242443a892b030a05621b2c30719d21c6a0cec3071c521264539846908020f9c4aa8ce9091e099466c8225071a0d9427e858b1a4e0e8c38d819d15561b541d686ad176506760ce810c94e710f436086348de71bcc13a8d26947712047a6474f8ad214ea00cc7111bf200620f2c1e50e9e024c2d94a0f8ada15ac46247218e4228ea392c64d07de381a001c1e70005149e6778a0e81bb03742934445844211920edc0bf03b5085e2228216882b044c20a42e7858a0b9a101c24d0405000e1218002828b05143924a7188de11c43294a6d94da2dba52ec9dd14b929be63581e916c529b663881e91839271e6ae89c694d70bbc0604a2b9eba2ae24d1c2b3055e237247fc94d11320ad44d148b181be39ec2598236847328ac11c8485023202cc1da838d04fe133c6ab854904460c1c458858a8def043447f87ab1252061437b4a6981421efa533c4411dce36ca515c239048238542428119075e0ed413f838d0faa088c1b084fd0ba618d4335846504260ffc2008a671456130a533ca67122a1ebc36a80a110d1299e4b988d294c335742af4a5f81d21c7a52ec2950acd229e45389e894831524360866a910323243db8a411101295e00989ac8fab28543648760847308e452e80868ea70eb44cd81c9155508e652e848502320ebc11c8379050a088c516875305fe26cc3e6475394ae1d4c36a83ad13de109c05187d494af1f3c1a8899e945b03ac1b083670aa208440724a2b922a27bc36a47539192253452b8952847336641ee8119050a27c423283ff04ea09cc11183af142a09c40758a5d0cd6083c5158a2d04721cc6601875284731cc43cf40e7847608e40738d46842f085c7614a158c5628543b04a5d876a0462194c329121e0a9443f46dd8dba0a7a398c3510bde22fc372825117420c9458546e597ca18be1928b2080df3a4411b4047808e18bc372873100dd1ebe3c787af0f461ecc3bc87ad06ae139c2764a39884e28f2437c86f188d27ce1768487068504f621e8ced027a27c613a86348be717cc5b747f18fe20d441a689f08fe320041a587f086fb13940888d6706f9074651c81d118520fac61248b987060e044f940c181820d223a9c7531171296e20d8dca93a7274421389d28987130c3fa834d13d529662728a3c822f03fc08b8cde8f4b1de43da865f0f661e3c52c87a491d321ac40b8ef111d129660c081598ad20562474c3790f4221ac47c88e90ad2060c0ac4a57884e0eb21e7c0ff079d09a613484f294ab09641ad4037806e00fc54d4a5399be133a528ccdb04ee3b22527c17b02c5293604a82d69497128c083811501be09f2524c27304ea0a5c2b34a4394862922194c2b3065129261288a47960e070c6314a4384a228de0e481c5159d21be5218a37048e28c45f881c7181d21467688c148a47071454e4329854e21ba061cc1719ba148c194885104963212060c0c10185291623a847311c1290e6238a3714650ea66238229065e0ea23a9c32f06421d4a428c85116dd29060508228947f264c1a887ca87530ea41298bb091532b2c0e28af28e3722a419783210e3528f62b68e710a111b9657d81c318b506f667481bd0dc928ee65b832516ed1d4e3a98b828a473054641824b194112ce2598d6c852f05fc14b89d6801b0dfc00644b18a4612c251cc1d107f20fbc66142698ac609a23b6c76d1a5128de121825115ca072464b42f787260e3c17b4a359ed23542502c8fb123621c450288189087210c48980730fc910762928f6a875330a457b81c318a90e2e03581bb0dd2106420e817902f60ea41c5423f83761ba411f8d5294672b0c61a81c717f928c65618247156d21e643a886d10ee21e40a1886e945f2e941298c34945b1eac1a88926945722a4190832f16322b641298b66944b3bb437d419d833a24a215dc615057518ae21f862a944726cc67489e88db3109c65e44eb85520ad44e143ad99aa35cc5f3836917a90a56224829509d605ca00cc019075913c610284f106f11b5636a86d91bfe2dea510c14506b608cc39246ad819a1ab250fc4291a41278e6e289e28d830e142c5450f8d82143a50ec8cb119a234c46b814311a9286e44182ad12b90d4e1a98a4c9433025418e409d82fa027250bc873056a249250ac09502fd284e066879e941b232450688f8941f35b42c28eea81c7038c749407f821e01fa281c6830a05283615a886a9417004417d4005800a06820a3c01d028d282646c845311b9281e05280a30f2d281677a89189407354c3a34a019d2208ea0edc1db043127de17588d493e70ea40bf49ef814a028c3c749e9891627a24f6c0cd0f4d27a6062821893c736f411549e184fe0d024efc11902590d0610583408b17159c1eb84fc828f006c0a38cda899f00442c544c99366088a1dfc4cf077e13223b1c7631ae927761078f02904f209c03987b693b3) (ReplayFast.packedGroup 6 0xbe63d780430096004417bcd31023e0f241e983d7088a029e1a3819e80ff1d242b340498086086c024801300fe01ac07f80a68397086c03581cb0e921c9a0e5cd310d9d029e021821b00fe004c05381e11e0611241e98567070a0f82053c0a7071a010c10d807f00d6012402580110442072c17c83c907a60bdc36984450fde08a20e5c0431a61029e021821b00fe01ac024804b002a004c00882211a62365c79483e10452074c78c83c907aa106c1eb808b014e072c17e882d1db90bf639e8228839708841428705047a33ec6a382fd0b76067a053c043043601fc03580490452012c00a80c905060a0428987a90c0a07440a4886f014e0cbc3a18bf480ff010c698807e81ff08a4623872703f226b4566407f8086086c024804b0026004403f82830502021c0dc83b106321c6a03fc07f0f5e0e5203fc7af04360054110838f00fe09fc6d0808707620d6203fc04304360124009801103720a1462380ff03961f5406980a912c220a44a0888312c62564160807e8fab0a1407f8a55075e13aa3d7c04300960c1a3d4c283010d1d0e49f8743119117762ee8c528f4b32a453747a1961e2c7c0f58b0a8c3321ac477881711e223cc0788357179513be2778618892f0af405684968f270d0c1a4817d14291dbe2b382751ed5068601d81a08ebb093472b46ed841627846824387848213fc26086ed15d901a61c380688eb7087420083c680b7016c063475984f206ea396c7a9145607cc3964157830602840ab475599b61ac232dc9cf1411146e110881511b6233446588dd10d2231c46c88d10ada139c28d812f021e196a2f6c205039217b23a8ca5d0bbd1d361e4811e8e9707840ee84491ce51d2622481e08383159c13c81c08e7703f407f86d0889b113413e441d9dc210742a6473988ca10fc4ec46dd9cf23b2a17ecf37162e1b7208fc2f9071a0bf2034c069023d1cc644e8845113a364204bc273012d1ca62a8811d012f025c0bf471f93ae09f2389c15316f11c2e22185b486b3356c77683588da31d6466f46bb890a385435d414d8e961b441b7814c8aab1554282429d9d860a7442241cb868226b40e546a38d4623aa382c5511bc60bf2102c75104091bf676384bf11f10eae04c83ab0acd1be643888ad084e22aa37bc9d312251bce75e8e6712ad0fee1fd8d2e8dbf2abc0e48ba68dbb009c36e46bd83f22ae235ac09906350eae1d5831c89bf0f2426f42939cb61d520a5c2130dbd025e04b82930296275a326ce910c991abe1268cac87e70fcc3578cc307e23302357c3e907d63312115cced04551ab6518824304a22b92351c8cf055e21c2340ca67162d13ae34084eb115e0aac4514681943625a2326ca011dda18121d4c3a91419162e1d287488af313dc3a582510bd913de3828e6888c70fdc2bc424b8ac2118a11accd3185e092c64940038866000a115c2350455102e0fc8b32868304b41a086fc874731f41d18f30875b0ffc1e343a38e2631f2151c2a30562243a194c9a310d10536126814c83b71d3418c831704f2076a16bc73b0b950a5e3858b7884d32d240f78b5e809f013c5b5423398f6022c5bc422d976e0ccc586420595ea2bbc1958a8c833b117c22e87390df105164cd8aab006a07440ce413b975e093461f40c1848e094c5d6402f872603042a5802f1c2e030611c802f893200bc2a58587005f1264013802f0182117c22e872905090306120802f08be117424780270932030431b827f06ba1dac10e89ad1bd609a41d783b50faa0d646ab8205081607442e687210f2634e448a85cd12e603a653081a28183009c017849908ba117c183821d00d609a413f8241091e030407681a704b23b9c51a83af076a1f5438d83ad10f207442e6872101421a0432685c30aea10ac209875d0fce1bda060c027060e01ac134827f01821bec52040c1860e01ac13f82e11a96095c008801514ce3b9c08f83af076a285400680c1074608cc43c40c181d2028436a810d0276242446980c111c504ee0398a9106422a32074c3ad01021f743e487e10f7e06bc1548a07167903060e782a91695013e54581c7167900be027876b052e375c0278297050a099c10e835d135a12643b583030c6e113c0138329071a1bac2c583dd0abe03a433886a301821d84527802f0b0a23a448a822d113103a60278637052e0ca424c876b071a1bac1ae82850b160f742af821d135a113c71482d7034605140b1813b01d229842e6414587ba0edc0a288e9122a13dc44c458b893209d470e8d27093238a445e83b68abf253448a88c889ef068c4e3855f10a10ca6027821d12aa367a116c8ff0f9e027c1164297809e0a5c179c04305d7037469b4297809e087413f835d135a12643b586370df609941f28a5f076d081637d84fd0d5d056613f86b4809f05641948285060e126410e806b009e081427d82eb0d7a0bcc2a884a30ace031c6e18296840b08746cc830705c2113c4aa84f709460ec43b0871b01d20814356858b056229b22c5c8150b16236a027c30702b20ca410e806b0762013a356c205104a24f449589311dfa24da2c5c58b11a903a61bc88f911e223cc47785691d7a139450f404f893236646c1804f113a03a470e83d1142a0f746c7871b0eb61e822c5c56906f90ca60ac808706510ea64d182b110fd0ca60ac8307071a087403583b712aa0a146cc844f0932))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4182802d01c609a409f85651e961c8c011846d04fe086c0a18ddd046a0a0431b844f04420bdc13e855106f202741b18edb062a05cc4ce88ef133e139451c4173922a300c30c413f8a9218dc068827f0436050c6ee80270442040c33581c105ee09ec27d84f502fe132c09f862b1a7605cc48a884082e723bc07485cc828300b431b802701a201e403d8221071a08f414183cf028209942a58e168283088474881730e3a02ec0a087731e4d08f61c9828481c7009c068807900f6038c336827f1daa001c1e740e3805a0884242826901c600b431b802701a201e403d844905e208f413f8f2704c908f6224826901c608840168637060a086c068807900f608f417b8e151b3e157c1d7830e847b009c748823d020605046dc444991ee00b2134c02d07fa09a414185cf0b0e152c0164269844200b42a581a081c700b410d89ad0a5a034403c807b04d209cc0714269843608845338118805b0c1410d80d100f201ec181802d153e069c0d5869504ae08d41f3824104fe09a4007844901c70e34071444985ae1124196832f16be2d5458f8b951722035414485b10b11137e24a845a88930dac1988b5b162a2d345b88b7716f60354250843305120b1436d436b8e262f5a134c02d0d2a095c0d3821b153e0c141b5835f05ae175409b8269052e0cc42244269865e0cb458f82691ac61622134c26916aa2c7c5ca82890eb911260f68c7a86d70c140cf402d860a086c0168715025903962b6812a805b0e4c182821b01a201ec1c6802d1bba08d400780e506d50ba613985e505d10dae11088d911b6205446488d311aa15b442740e58442003c2ea80e510ae0de2072c6750baa071416b86dd04a204dc26f8d9f045a2732016c38d060a009c10d80d100f201ec13f83cf046a067c110800f01a2009c1e781b904821cac0168e9101ca099425c836b0bee23621b5c9cd0cea175455481c5045a0dac22443cf879e3b520b9ce9102e6050438e41039b86040a286c50d03ee07d459e40e3804e1c1c21e814101c6177a286cc4903e62d12064c43f01910bc60a08d46823b047428682f08a3b147475f886a8a3b03bc778405d8762017228dc47508aa20f2286cd7101d513be29c82b888930cbc5a0443d8d9214b2216c5611aa61d62203c51107290f5e13a8604877314741dc86e08737152c1e18e2912aa10ec70783fd035a0e2e21e851e87070dbc2de41d584ae09c435941a187fa3b7477181ad0ddd022e1eb8c130116310464b838315ca014c5b080cd0892066a064c3ff08c9022e64b8b6107ae304c1c18ae503920fbc064820b18d2084c0ff808b03d206842e085c30bae15d420381d519320f04215848f073604646488ce904f219aa1c1c38b070632621cdcc110b8215c40e6834f02e903265b080c915ca0e0c1cd40c9992e0f5c609806b192213bc60881cd0b86032421644ef96c20f5c609844983e6322a222c27f037110b62ba8c9707ae304c0e483ef00d632442958222880f07fc1058406811702340458c950bd631a2203ce3d18d10f5e5b08d3f065e323a1eac37f0ec50ef6009875b13590e6e1988c9887170cc45b0438387160e0c042438b87060c1401743838192088464b863718262d8410d8c8b07de0cbc64783ff0d0231a404585531b1a2f0a17bc2410a7e0f72171c0d102fd0ae66a282890bb6185415c423580f601e41e841df94a21ba2002c3f50009072e16c82db0792282a0b7c5131c89050e04b8a66820f012467841039492280207ecd910e3d003e007880881c3128406a867e801f21a407e8889110e040c447800f0f22061427280731b3616842d486410d16377c76b835711220ebc445400f8206223c07e8889001e0884446856d10d2109c10482e105c60382081c393110503f61c6888281c30d2c442400f801e220a02cc4e50a320d5c6ef86430c8a192c32c816f0735003e007888500b20d2c446405984421e44007834d1109003e1c6880908fe2234444846d0726223c2b684e5110e21a42138f6514721a2c3238ddf06ae222c22983af1121001e0b0821b01fa040c13f8deb04c609641208049004e03841668377034e052406e80c9051e05fc0448e8507060c146a481d1000e01644e08107165a2cc4593800f1645041e3b3861b0ae218cc0838b411be22cea083c1c51a3e2df202cc24101920cbc621850d181a307c6118bf5001f101c6f8400783a2041c1978c430a1a303460f8c29184630945fa818d09420364162841100b2347c31686270bf6003c32a8cc9000e10b414381df1801041e56c89c10fce0da45c581c51661040e0708049020d03f602480270c0603860d3821b004e03740248023003a036c07e80e101be0344399838b050a13bc2898391039621bc4a440dd80920374013810301fa0b341d8805d01a5040e0248f2501ba086c12c827f009203b467a81030bbe036c14c80a9017a050c40c88df122221c447d890503020b041de85a482870374024810301b6034405e84cf04be086c141827f071a08d4096851b11a6233446588d5075e050c46b423581660bdc18340dd809208840438d09020e128c06d80bd01ba0ec41da83190232196c42084dd034e2514192823481bb0124043821b0946037414085110ea2069c1108393076a277c4674359809237721a3c2df1d0a037414742f9804e180a024c2f90092010c1108d311e81) (q (ReplayFast.packedGroup 6 0xc3a18acd6b12aa08aa187c83f0fbd0be669f82e304be01146a582f797ae0cbc58f42e3865a097c1988d3f16290b760a7835b0911075e2eb85f10942075a14cc4cd1afe19420f0c25f175609fc38141cf955e2b8c584852915e9029e11089bb01a2073c0538221094e009c10d812d06be0bdc0ee8e5b0c62067a053c221039e129c0688d3f153e029c2a641cf830e086c0e781e1051e0c3c0d38d3f01a208840b188a50b960aa415a82af137e351c14c8257132d0a3e3548f7683c3047c068821b025a07844ee87490bbe0f4c1ed8a030ace09d407f851109fa0e24171426b84ee1ba20e7c0d1039e034410d812d1b2e0d7c0f083cb05ba067a0e7cd3f04d6365a08fc11f039d09ae69a83cb12cd073e1108f40830f004c0118e8505f1047e01680dd0042086c0c3830f023e073c1358187153e0a3a187cd0501a6365c12b80b70bbd0bde00980231d0a180a0c3c18701a2009c10d822105ee3d040168393061e09fc18a81e10e92374c2a6430f87260e3410d82210e0e10f472d852503c20f4c4ee86cd061d0bde0c380dd04360bdc110865b030e086c06e831f072209fc141811f06be03441d183cf12750e8e1d1834b142d0f3e1108821124e21ec49c8ef512010e8e5e78ca50746206c43980f112390e8e19b83211946327c17f847487230884420431f84820c7c71883dc863f088418f80b7042e1d24362856704ea0a1218fc0970c990bde5278730851f0a3c01382f7062b004c011860285ef34fc06883d90a9a0c7c0cf428f81a200b416f8e85030e2a7c7bb82930d51073e14781cf076a24920e7c28f0436238416082211242291440d856b0002073c15882ab11da241c141827f1ada213449188fd0a2a089422841cf8442248422a828f0436238406e80d118de073c6c18906851f086c47082c104422484522881b01ba0344439828f142e249400084550ad631bc5e781cf01de241c4768585050609fc48f892311fa14642738d02851f086c470881b01ba034417b831518de2f3c0e780ef051d0c56110845712410bde15482af051f241c4768e5b04b635aa13ec38d122d09ae10d8221076e16141a583a2830f0344096811f844223641a588d081a3061c08f83150442385408c80d11a7e12a46cc82570c6e29340b68f05149e0a0c6b587210da61be4052826b009e0aa44df426b920a244415486a481a3088410d8edb0232047c13582211c2a0344069816d149a047c18a828304fa1c9c3698d9d0e4109f608f8221062a09f2068c221023e0c54068827d85ee233a068c0d10442086c76d8119023e09ae2a483cf0cd5034608f8ee50436088470a8d9f01a23b6c08c8187062a0a0c13f86bb0a9622e41f14187823e009c06e81a70092061c06882df1d0a0a3c041817914a5061e1108e1501a629340b680b30e35047e0c3802d01a602e41108e15023e02cc1834187805a034c05b8d97062a009c10d82211c2a046476d874704d6351c13e838d075e19ac1cd86bb04ea09fc1ee8379030e03fc420427d890a34fc6cc8401060e09fc539846484d700b4110827d0a220e4431a83e11e3609aa23aca0512250f8e48a89610dee03a417443cf8bc20f3a1dcc3af12f10b3601380df00920b341ac43a391ca21ec49d83e312150d5654186bd15810c2606e8d82830f251c49f895312a225344a782bd08ea15b41dc413f8a9e155206bc6690d1d012e1988003800634fc5994003890e000c5c587650c4a004c00a83088007012c58e848701ae2e4c2018355007a0fd40cb84050a262dac7228b5d027e000c14387fb16a5035e0258b1d007a0fd40cb8487089e095406b836d072e053c1d181870b92171c2ce866919f2344c7a3404b890e012c7898d8d0eca2e2c6848b5d16d6000c5a9877519de0bfc4d9400387ea000a07cc0d5094203e206bc25507e2127c1b68e4f01ad121e1988716882b007c24343d78aca0f5a0b6c06302d906f620a8de0808f0134023413d887604f20c8c191037900a60148a4a891b009c4f14487802229aa14ac5630529120e6228a2088db05ec241444986a20d344e5441f8a5a07820b2c9970f96225c4a4816513210f7e4f7800f01421e7a1e7c6c507290ef62b6856b13cd0e2e1de8d4a862b086c2208ec303c2034c0168e84861f0e3436542f7825a04641d78613076a22946ce85cd0f4a02941908b4f03ce2d9a178c56b0a350ba65998c0503da224a13ec43b091909a61ff8e348337121c69d89f301090326064826917b1032613e8bed033618bc0648be484fb0cc4590419b84fa2f640cd82e884fb09f40cd8bed05e22ac41108b211a7e2ea40fb8a1284fb2fac1788ab103922ea413e819b9642066c5d4832f1a7e2f620cdcbeb05e22ac4247819b019a1c3c17b8bde85e30884178808485ef107c1978bd90dca0ffc0c8838b087e06f2178c269060a2f62174c32d17d909f65f68d3f065a2f62134c32f1641066e5dc8053164203340cd81f317a108f602a8e011be908d6209872483830334397417384c6021c0a1c3b51c61050610e876c827f2ccc5ae8b6b0e8a2e2a09cc6f502c5047609c88b10531038e1a182170689027665f8cc506da2f5a03dc3f7099901e61108738805b00b4110811904d2050413f80e3005a0c14013821b01a201e403d822102860bc409f85651e961c8c011809d10c20ba408e83de813b0504068802700f6) (ReplayFast.packedGroup 6 0x7b45ca408990f6027c46c407f8056366203dc13f0a7901d65038a69001d017e6e3830680a3085c03f404f821a201c07a8816809b151c6a9403980d6017a019cc5f189100ae04780cb09420144026802b006603540c6804f04c2090469f83f3007202240a980e1198201ec0d580fb18f6165c2b8807519620b1402a841102ea38ac3298335062233bc65c4075809a01440a9802b0066090404780d501f616642c180cb051e099c0278ce918a6033402981c700e901ee027803904820134047802b00a2032c69f826107e6038412f809d011a32c403d819e811b09041f9808901c20274046836d198229945318153006603540c682c500aa08f42bd85730aee17e4313859b0b2a1d740ba80f7082e044c1458339024616da046c233011a033c65c40e18112054c06a836f10bd0226250803301aa2de41b7885f05aa05dc0a8861b0a6e1a7c172403980a2032c29c804f04c234fc1f9808f009a090404480e102a607e401c82b90656138c6b98c79019e32da070c539094205dc5bb408980a2032c29c804f04c234fc1f9808f094200ac026824101c202240bb8b4d052e10cc0eb866309bd022629c803301aa054c0fc8d010572138c63b8089065631d2044c4a1031a0e7c03d81e101120ddc1b1836100460f6c18e408988220b1411e8df50112189c306831c80f70dfc03d40e1809e098469f83f301c2090402680cb00a207e429c808f02a60bdc14384e3094200ac01980d5031a095c16e86ed1bee07fc10380530826071c71086e719d606d432a80890969038602880cb009e098469f83f3011e1284026802b031a097c12080e106de1b540678b73058e10c407c85bf040615fc143802b0dda37dc72f8b3e81f310442098b7107aa2cfa070c539094200cc06a818d01c203e42668299024219dc33c8a29144e17c433285950eba0a34154818b16ea033c5b982c70862116c329849314e2103c209833c831718cc250818d05920c046f88397029e2dcc218845b0ca6124c53884130325056e0f781f916ad032e69f8261009e04da028cd3f009e0b5a015c04f019600ac575804d04ae098412f80511a7e073a028c153152d00ae69f8261019600ac57683f1011e2844026824115ce0e0c30d86230c3e18742cf866900a100ae04780cb009e0134120802b02b6128429c81771a7e2a340a981f905722b54067820482ef00fc1b781fc82b7032c1308a991a7e0ccc57b402b9a7e00aa01cc03902a60382015c2610196095c015804d011e0354027825f04820fcc555815b0a722bdc01f82d510be186c1568e5882b70984065825f1556095c015804d011e0354120815b15ee2c0c01f82d50c3617c4319822f1c060a241cb8adb064e053c580415b84c2032c12f8aab04ae00ac0268241099a19f4310838315e2340454640cf873e053a047c257009e023c0678d3f1919033e04782571a7e033a058cee10935023e12b804f065a0cbc5af407b86c6008c257405186de128403d85351bda15a42f8859509ce13a4087852903021d74097818f0586014457480b102520a442d082e30315014629484e9030217c43ae812f0b2a128406a818d06de00fc16180b1052210cc329805102b610340d9405180a2023c2b740b189ce0afc08780d5031a00fc161860b0c1e18242ff868702ee199c6858e7701621034248842f040211e217bc6110eb90b962f8875c831f0dbc0c742e3881a37a2147c4a11b11056e0ad868d1ced07866588c7309de2dc20d5c1530072035425082890a0203ea0c7c3f701aa128471d40cb9a3a032c01680a708da0a3a065cd1d008a06ac1e58d3f009e0d74683819f0d6a2684264407d9342067a03cc02d00f9013e027804d04ae098431b838b1a7e0c7c01780cb00f2063c0f081ed001e21340f6895d05120cbc56f41e1951a2a242948a98831f2b5456d852915a1032e1308257009a013c31b838b1a7e032c0a98a8d15122a1c54c82890706358c3ae40cb95ce0cbc545407995da2b9c2948adc809f01e469f806d0802095c130825f019600bc527838b1a9621340088013002a063c1d883b502c604642348e2905ca10ec1b386f10d6216040f0822b009e020415589d484571e9c1a68910831f10fc3b083b308d1032e03c806d04be008203ccd3f019600bc1108401031e121403c80d08197032c03683908197100469f82e308ca10fc0c78257071608ac0268261032e088c2e9828304fe032a171c38b1a7e1004026825704c209040c78221062a143c17b830f0b020aa417142f7889e2d8c5b78b5916d60dbc1f684e9094214a43508123053215a434f81e0809f01b4040804f019a1f920fec4631c91032e2c0802f089e078415e82e3055204bc06587e90f4e1fac3ed87e309ce11cc51c40cb800201b404f81830be62d8c5ac81fd09d2178c065812102ed0b8e405879483c300bc187404d850634fc12f804d05c60bda026c2f91a9601340f0802f063f34c406841e185f2097c1c4802104be0be46a5804d03c22a041978aa483c3097c6a5804d03c22c741978bd483c3097c6a5804d0716095c1c483cf109a0c7c12f8d4b009a0e2c1e789ed019a071c3f587bb084e07b43f4821d03c10f3e58983a3865e2f121c4c25f04ae0be4200838b031e0e22115cd6b1e6e08aa0e0cb13179a07045d74389862a0e241c8cd31014d0e262878a8116260c7e5888b0f0512))) (q (ReplayFast.packedGroup 6 0x11fc75640bd8f7e08844b540bb9d9a06aa053c05d00561a541c8406d8de625ba02ec0a7017a0e4416f80bb00ba0a041c784471af21c7202ec39101ba0884369806d04420174019800f102a236c46c81810ada042c465827f119204ac46940bb872201b405380dd04423c440cd8dfd071e1b4c05d827f0066205446488db11a6039446c40bb8722029c69d80dd050a02ec02e81da81bb037410d80a706be02f40c3855881bb0e4401980a7025a041c013822101ba045412583fd03820a140ba81a0838302f414185cf0692159c37d86c0822b0e4440c810711f6043c06e81e105be01b411081150506032c02e89190df208940c08994822b23ac0ef81c107b901ae03584190691041e1c8827f014e02f474282df020e04520f0c89305d2079c0f98b52822b017401981de820f09fc0138049020e045436841df91d61a8c735803083b700cc3b840839352020c4da8c32810707d4205404d809a1c4203cc0790105007e008801f003a180a050c0a10146003a073c13101ce37320ebc8a70416288a01fc4dd1d7a032201bc041006d00f601f803d1575073e44d81c5810e00c201cc0390f422e9c0f48bbc838308dc259823a827f090409f400b85fe07140e082db0022004c16c800b08c236741e482fb070a2e341928ccb067620720e5c24f04a203220e2c2ff06fe072a0e0c2ff0812101416c82db00163c4c0308cd907920f9c00882fb06fe073c0e281c0839f0cc459841c1839e070424a8331171e2c6c53e82550b8a170c11a86650aea2d0421583c103ae07ac2568b5083af116c5b441cf86622e2a0e2c04b039207061988a928243048411c41b580761c620d9c02d063d06ae04380c8832b131c06441918482021c1ee418b83162e020c6c5110cd504ce099819082d3044475141678932059a0aac1811d4d046e2d185a70b5a046c0aa407b8ad605a4343807b0a0a1a6c2ad8f2a82d315ac337869902d105be6a98066809f147402740fd952e2a0c0fa8a8a806b00d479e40d1876a23e44648459076223cc475839301a20de2073c5ad0319034628c8533071a23c447786fd09ca10a43a7409784b6025c42d405f84b612ac10d80e70502371c0b7805f01a2086c073827304b637441e5841f0259017e068821b01ce09c4139828104b6374411084ab00be234c166896b12da109c07e80bd13ae364476681ab17d103f607e821b01ce09d41108f0b0a8e159a07ec21b01ce0a0472240d18436039c13a84ab032a0ff42a280d1059e159a02fc2710502017c1fe8e4481cf096c2558e6301ce0a1441c841e80bf096c16684ab04ea09cc140805f149e03f202fc2211d9a017c01686d317aa2fa41998b1c80bf3b340078dd100be2b340d5c32d1761017e11088cf11b22054464811f11b6017c2b681811dee27da0ccc02704dd00960ff80250541064e1078efa800300045534059800201620c8c001092d063e0008de8831b00042dc418b800215f20bbc0010cad05d61dd81ac82b7336c0df415184e21cd209fc10307b9048e013839a8243152c08c41058e76058a07dc4870a1503a619b8054808b01141c98982808b00843e48045030a20ca022c83311c601144c580e9130e00843e480730b5e0b844c180fb130a19c423f8033060e1a5c13483af0f2503ee010834d0f9103a61c68982808b088c010c21b004200b44c14021808a03b401080e8808b03a410d88e3008a03ec668802081f7011410d897d12860664110898901f60ed44c640fb856211540188c1b06b202f406840e9808a086c4be810d112a03bc0438943055e00c2022c045050603a2022c21b128608844c484570436238c1108989084e09fc022898109ce28f42398d31130903a610d898a80ab05d402a8cfe80fb143459140398f4207c40fb8b98806701140428305005e0c0c1ae80390056010c074807d044626cc2ea819f0cea207c2c581c50eaa058c2ee8105001e0cb401940e9808a0214182802f007200ac0968303011e1ada022c03904fe0a0c0158221005a086c05380bd1d0a1644022812d0232121405d8a4106910116110802d00720a0c369821b014e3a1405e859104fe0b7c021802700c21754390848507361d841f280ca8073010c022802d014e3a1434a821b0072018405e85910442017409080e9025a04641d780fa82433b345d8832f161a2c2c0e28b1c820b2ec42ea8675038a08b207dc7610b9901160428303060a00bc02289b30d2e088a07cc5d102c50116022856506ba0214182802f1349011607c835d010a1dac02281df042205fc13b838d0e3901160428305005e126c07c8d07008a010c181876b01f6088c082860507ae3874140856708421494740848c820b00bc0968393050a1544375810509ba0ebc0ed819e820b0f742af40fb810a0c1401786b681f30214182802f0b16067a021c043004e0d1c021802d05d503de70580c71bb9038e12282470191038627380e1020a1422070c1811d3103560778030819f12e472d40cb80560992047c9b306be038a018c031179e0cc4589403180622a8c62c83ce80632c4c1d180311a7e2e72018c3a307fe2f341f780cd00622eec0f488bf039a1a4421f8269178e2ebc2a481908063023c06483a3006222fc1d6835f091e082c0e0408f874622fc2a5826880ef01dc0478c1d03ee32ba047c1f303f230da03bcb3700ee2e52046c15b1902) (q (ReplayFast.packedGroup 6 0x7e42a88b513a200b41c689f5022201bc4cf8135003e029409a808913a206cc01081ff04fe26e40dc802b035e01f2037c85502aa168c2d6885312d500be2a0800e801b00bc061806f076a143c03a80c3005e00340378513071e36741da8485010a01fc1418281075e063404383610daa088c10a821310862804114815e80eb01bc1da80c3001a3854242802f010a01fc01383af0736367411180750122021c267827f037e075c28782291e810246042809115561b543a989ef0b01024651680eb03ed01d604288430dee01d454a406f801a0462029c4f1009e0322006c02f004e1264006845d08be152433584f3080d0036061802f00a6367403f8085043a0034355835f0e3608aa006c0c3005e087403f8053004e0e6c6ce8091010a1c9c037800d045501be01780c31236014c24c807f004e0e6c6ce81d1010a123c22780b300de23ac14280a904ce076c2608c4b036e32b2059c28304fe02a447d84e70a86244a006c02f0186021403f80531b3a0874013839b01221c9c48d8499091e0aac15a82b1120a21c44758d6d0a5e21343c9800d122609640a24091810a160446788290f762504623809112b209fc14089491eda290c5194091815a06140d7810f159604a41978dd90b4d014e10e80d5085a18d40ee841f00a60ed41d8884d1c520242029c21d01aa014c05940d584e208fa059c21d085a18d40598549075e3b9c08f40b3818600bc10e8d9d004e0e6c216863500fe113c4aa81bb0e8e09fc1408d790b9a127441b83a702ca0de2048c5310939014e2678445010d00be090809100a6030c01782ff03420ffc69f8393016618940098015043a048c24c81330d7e10b406a828501961bec1f287610f26011c07fc79f069a234206ac121043a00bc1ff84990d7e10b409181a105fe02cc04880531a7e0e4c013827f033a13e427a8275027a01b40ac80d5128e3184045828903a5024601783ff078e030c10e8a5703d1014e061802f05fe06841ff8d3f0726009c090848f043a048c6c681e919b2004c00a872d03c2126409986bf085a03fc0d181890826014c0ac83b5033a0ebc1ef82850ec2090411a8b2516162cdc5968b2f16620fac16280910872193a0acc02f07fe36340918d3f07260e344aa8e2908d213f40ac89f109e2035406480d1009d011e1148325008d0486061802f0726048206ac4e107b9030e0d980a6807f14cc01f406b85660352031c1b900c601aa046c0c3011a2dba0abcc6703da2d7a08ec9dd093502ee03680ba8237311c0fa8acc818702340b8406f811201bc043804f07260884115847f0d2e06340188a0d07520ca2037c08905020ed410e811b01a203bc140806f076204741da83930186055a037c06f1ed50476095811c82af0e4c0ab83dd1b3234fc27b415783f618c41e184f681870ec41da84a319a23c4c4bf811d09ee1294061411d888e0c7208dcd830946047478186c70e9503be15188dd054e2332044c0891042249c0ab8901023623d408a87b1030a03cc36180ef0151055e14081150236208449388f501121ec40c280a90ad23bdc13e892c823709fc08d82830151046e48080890a6620844938569097e3bd4273887b0a0e0ec434289330cf6146432d853a811324ec1da887b01de02a409a81150f62249c04482a9055e0ad448588f5127609fc4808821021e03c439f85a10b4617f42d6826d1d42055a044c927029204543d88089122e0e34410892d01e204444c740ef8726245a06ec073055e06c4077811a80df08dc06e806e83ef032c142402f836600ba0dec3f51ea5000e0018b9081bf037c4d74135824a0e4c4b2412592ee20bc4b581bd12e2139409a80f103020444276812506ae16a44ba868b1dae0ee209ac965026a0e4c4bb4135801e0ec400783b512f225d409a84bf12d504d600781f704fe256c1da89790ad206f44b881350d16191c2c6896a83ef0ed44bc8569037a25c441784e512a63a24345864702d225aa0dec38d12c9036641d841701b206f20f7c023002600b43014147948e28ca08fc147073904560538115023d07ae2728428836b2dbc2f98c4b15da30740da8cac83d335dc01741e781c60934018416782ce032401882471781059e0b38c8704a6022a0b3c2450d5d024e0b3849a80a3024c02841dd82f209aa020c443075500d60208034803b007420a40dd844203720edc533070d05661e9815883830a740bf401985ea00620d5c8b90dad04f6220813c826712647b4836702661baa0d0c06102ba00b4017415d814e0212099c3a107021272073cf27019502a648c80a911ce087449c821b034102a646d82c102661ecc016838d104624a4497811102ba24f41da887d014a060407380a901a5057646d81330f66088449c82f1121a15ac2998929104606ac1d8887d056a03c40ae8ebd188a09fc0188ce706b506ae18483b682670b0446d80ad071a24bc49488230222061405180e7127a06ac43e83b1126a14641ab81c1121a0aac09941c1838203b46c141c1830a04942d085a30c9218fc1cc832106e506ae49e88db0146208c49482b51df1039e1da83af10fa039c49a41a186a21eca0cdc83511d5061e0ee88450026006c03c8f28824304846ce40fd81fa0d540fb81f315d505d6240847d08fe0a6c784412b8026006c25183d0822b00b469841079e9a126a072cd7910b228642d940dd8902) (ReplayFast.packedGroup 6 0x160e48c111b7e001201dc63b19b22cd458f8b7f17222a5c5b68065049e38945c340099a7e100c6f7800d1b160cc400480fd012e052c557400983820cc469f8631001600346c580cd007a072401d83ef03e6346c0e680090aa62f720e0c3311a7e00346c580eb17d2020c0a5c153029500f6318800d007a0bfc0068d8b01ee1f5c4e4814b801e0ed400b403d8e120cc41918b2e806f052c3714035806e00d401e412188920d2c0904115804a086205fc1150d2627e2003c007017d021600380848337001c0cd401f800e007a0dfc0070455016e003805a837b001c1b24117800e1fc2013c027022d06ee0038a3e8373001c3e641b7800e197a0d9c0070c0106c60038580835f001c78341a3800e088a063c007018d06760038782832b001c3c44193800e1ae20c7c0070f9d063600387d88317001c3e54189800e1f420c3c0070ef9060e003879e82fb001c3d64179800e1e8a0bbc0070f1d05c600387be82cb001c3e3415f800e1eda0acc0070ef5055e00387c482ab001c3dc4145800e1ef20a0c0070f0104f6003878c8267001c3f24131800e1fb2097c0070f4d04a6003877e8247001c3dd4121800e1f8a08fc0070f2d046600387aa822b001c3fc4113800e1fda087c0070fc1041600387f281ff001c3fe40fb800e1de207ac0070fd503a600387c081a7001c3c240bd800e1e2a05cc0070f6902de0038804815f001c3cc40ab800e1dda053c0070f350286003880080fb001c4014051800e1e72024c0070ffd00b600387d280331e1c003c0a7072600b4028821b004e003411080d31e52365c0b1810503de04540d38049000e1a9c14280190bbe01f202fc09701d6072407b4051801a00b40288d970142396c02f8d4e814302840058d3f005a3d5c069800d0442061c053811501f604b41c98285003204d2050c051005a034c69883af001a02dc2ab4051805a029c1c9821b1a62034c05c8051005634fc0d4874d060d01460168d971e52003407d84dd050a02ec09681c104ea014200cc00d005a0c1c00c82790e16012c3848065064a333c0e48afe809712540254019801a00b417e4017880618c40558393096e370471684dd076e17d400b80130022003469f8def0016362c1ad81e3003202bc4d0821f044500660968dc1003205e40bd8d97068a02f46a18107089a03a4050836481d304b422682290ee102f625b812d1b8213645128125042611341a88364815717d40098011001a34fc2018def0c62362c1c9838d09ba360c25b80bd1a863c346c183b1025a09fc0a080aa817b100c318839309b217d40098e2d1b160ec418e800b1bde34fc0068a4f068a1b3444e84b71b0637041c68017027204b4109844d01570bf450e4097812e0034575409786622a2a01dc331001a018457580cd0076073417f8ca2807700340308aeb019a072401d819705fe328c07487d71949024e0068e2e80ef02c4006821d00ee2a7c096849b08f6064c10b80971dcd01de03b80b1001a039c23f83af0c62390203bc0b10a26003434b822100ee1dec1a6882a80ef003434b80770442024c05587c4812702c404984b90442123c05587b7017a03cc1d7838d0f860dd43e040ab80e6003404983b5010e3b34019830c80ef088407f4021801a0084015815d04fe02241a08964804300844558001001a0ed44f28847132638c405584c712ca069c03b402193260084000899301ea05240e240fb805a003407d82fd022903ee0168d97043609fc374406580ca2a5a016c02d014d03de594800d0662306a075c0eb0096003465540eb993a0cbc5b54093801a024a073c00d0935035e00686968163003405840c3801a350a059cd170166171c1e280d6817f128c07b40b587f206f2031c9b300c502ce0fa853900dd02be01680d31a6216d418c83af1c5901a60fc815680cb2cd40e48b9080bb1b7c5f440298bda03ea003c00701b60ec40068cdf001601a413d827f094621640cf400782fa05ec0d38d4900ca01740038d3107260f8408280491aea0a1420d802880cb002c00683b100ca088c05f80c50aad01960068065015e1a5c71f849a815f0e342d5400587d2339400240ad9c3e198432e834d062502ae0798194812300d40d24085904e232203fc07f010a03241288a9a810b093c1298ac280ff00c416582551571014e043805280f3006c009807880fb04b409a407586d6327a037c3f50e6d00f601e8b9e808b09fc073401f803e0d44000401f87261f92000c01f116a00044cf8855039e00861578134800301bc03a89f502260a0c4fe808909ce0afc01089ff0ad2090400087f5003e22d40c1875710aa01cc2f48cf3008a366c2088425138a16842fe86410c9220ec1bd822519fa0d6c28b89fb02ee10d46ca407590aa022400087f500e60a0c4fe806f004227fc2b4801f116a060c1c686f7021501be13f89b8808b04bc15e80730ad2060c27281111b3633cc2d78e43031616842118425097602ac0578607031e0b9c21b8db48043215413f89b9021e0afc00080890fea01cc00f88b503060ebc4fd84c30262075c0c580ad0089007e09a83b50232022400087f5014627fc2ae8b6d055627146c182f310aa01cc54b4001826a27440168d31003e0ed44ff83b113f614644e881b3005a02241c989fd071a27d427285690aba008416089eb08ee0c2c6d580b5000227140e3852715fd)))) (q (q (ReplayFast.packedGroup 6 0x18c22c804f1b760252027c04b0016030c077800900c611641d880790a32043425f874f0d321a743228617009e02641c68006809f1394168404b86a2006201fc00909b9006600480190156056402f800d014a031c00580bd01f6109c5c840198252002c004803f033a004409e80bd0982012c063856b08a614ec1d88019071a07ac069404b801204f428c83b1003100fe06383b104fe011c1a581d7028100c615980ea805b002c004803e8023002c004802d010a000475e8379000e0e34050801109ca0ec4030851906ae10a43a78031065a18f41b8403f89ba014a01cc4e51dad00460438010805b0d4401683790726062a016c35100720624004818d09fe063c0c38ebd00ae00b41d8801680730d441c6818a80631904324816a802303a401f808480170e4c1418281001238c400584091e260b6c16c8015079a08ec1ee80d08017144400482831c62007c006800b0762067c09588588017003404383b7033e0e7c04e400981f2003400883b5009e00c40048d3f0006002c01c808719b20d2c1a8804b036e2abc5ee8be900ba015201cc08701d203bc0648039011e033426280d6801300441da80870062013c00680cf07b2002409b838d000e02b406840cf801a00840cf40318002013c0068011076a0d440c781330226047c1c6856d010e06dc0ce8105006206041528e13019e043a004c19f013a002479783db1431027636a832f0662027207cc03302b9004600680110042000c0cf40118022153203ac35106960512008c3b50a42149413f802b00ea04b4077800f06a2004203ac1e3052a33d4065403383420c0c182803307260e340548043011215b40cf85d506a203e424a811901f605f40bb84e5022201d431c836909d902be057845500a103ce40984550129017e09e8455018d016e0028455000d0016425805f13860014006805b02ba03cc1d88d831e2604ac102814f089635b2079c00500b6057404b8997115e0abc4b4405f800a017c02dc00705060ef402d405f93aa265c002800701e6049c2d085fd00be0a0448d8ecf13cd017e4cb89b7044e3c0413689db071e279a02dc131030a001c141827f1236279c4db8427021500861d7854700b6135c269805f0632011c13f81d6800f001c010401f800e007a000c00700010226003808881df001c09a40e9800e17ba073c0070da5035e003811681a3001c0dd40cd800e06e2063c0070329030e00388648163001c07f40af800e02ba050c007134d0266003885c812b001c4074093800e028203ec00700f9021600389b080f3001c4314077800e22ea037c0071185019600388c080c7001c4334061800e26aa02fc007029e025404c817f02de04540d1405b800e0ebc01285471ba635e418b8a1902fe05bc0324047800e068a01dcacd0a72008e5198a37028d00460378170800f001c006819f01ce11ec06180030162024c0308d3f001a00ec008802300be1cd40a88a0304fe392c0c886f5025a1da2008c003016200ec1db80e708f6030c003800b0ce234fc008800d037e014c1c6827f09061dc40f2812c8077039c23d80c30006001c00586710126018469f800d076200ec01181bf071a011c13f8f1f03ca04b450e404780c234fc0018007001619c4061803b004602c40498011001a123c27880d1025606d408e8d6d01dd00ee073847b08fa024c00681070e6a0544501816f02da294c13f8e4b0dea0f74096808480230e4c0ae80d7000e0034289838f033e0b6c16c8015079a35340df80111a7e001c0738a3b008d001e06b80068047003417e40078242001c00dc123069a257a003c00700c6006c0118095013209fc1c68628800f03340928cef024201dc10e808500b611ec7438f090d6a1614009802300f2001c0808e31017600ec1c984ea80b701dc09281490ac217840a680e900b605ec6968087027d02164a5834d02bd016e03b81490ac217840a680e9024a33bc090829f0ede052c0aa81af00b6031c003810907ba1da4042809682ab05fc13d85110509001e0038162829b0c6c35a814b8036008c04a870d02fd05260498566819b05d410e842d03ba110c02080cc8243048406b812580561bfa090c00d01ae33bc09640458df6011201bc037043103d604b81c901d503a60d684da81cb072462840cd88ce05fa056c351098a03d202bc56909ca05a402b84291a421904248850280df0564037815701e205240c180ad04fe06f40aa8077026a109c07040ad83060564037815701e206040a4808702be00fc0b28077026a15b47678ef703620e34074406f82b20524141808702be01ac0b2804f85060e4c012800d1dc2039c1c78025001a153425883af0a42057402783b5010e212400f828115561074072814d0335013e01282d907fe0b6c005854d1dc2004c22580b10686013a032c8a70345009603284d109aa00940cc81a280cb151c0d64063801a268202cc4b903cd015e2b48058809f0484010403d99d2018a01dc031188e013a00bc087036e00fa004ce0d033d001648d80730261000e00680090006362c006800b080637bc69f8009007617d4009801119b2005c2998495000a03f404b8a8f15022a0c02b824f045201bc2898e45086610c45438a9104161dd2002c4950c76001401e82290a2601940928d43020d01961698afc807b2cb424a80ac800b125431d8533039200140fa80ad16c9) (q (ReplayFast.packedGroup 5 0x21c00e8f1300da04da013c1cb145d00661c98009003200b406289b305de122c2e982ed006e05fc03389e9114e009c1d8804a806f01041d28561029e00da016c01900ea03ba013c393071a026c16e8489103a08c452d40198002009a00bc67318f1000601c838d003a00cc00b801900920ad40008051005a0d4408c8ef504fe05e2028c4550ad2109c03d8097097a12fc25d807300e204140c9820914b211cc237847105cd00062b481810002022407884bf012e384c03980b080930064004800d00660124044807d01ba01cc0288010809300640c080170012011c0ff838d003a012405c802d125624c404f824101e2044413f890319ee16844c785fd0c820aa406c40498ada060421380bf01e20154708804901ba09fc0084055884e15b40c080e11c2226f200bc019001602a4004801d001a017c01980550226024c05b8017056a1154015858e80ab002c054803301ba01cc008800d00a300ac07e4039871a007400680330012002c01c80a900ca029c40888c500e6115403180fc8073002c02a8009008e07fc0288089100e05dc43b802d10fe283c01c827f097e1a0c436837d0bfa37841a7835280a30024006805f00a2015c40980f300b10146006805f015e014402cc0631599015e0048073030a015c03b806f09ca04442b48eb480af0614039800b0012283c21386931d9e042c008827f1141015643a88b7101a047c00086931165007602c802b001a04b402a800d025a01a402c82830012007471680571b0604e202bc05900d2098c00ec00d025a011c1078083001a04b402c8047041e09fc0198161071a1d7c00e834100ad020e6c1804480b3003402c812d008e0834008820f0206002471883dd01b626bc16e857880b300440068dd1035233441e583cd1b06293c09c89d700b20232034c047004f01a402f81bf004e27a2034c00900b601a40024027804e083c106807900562a7c0d385d9002206a408180130796059c00381e3084e360c0ef4027841a01e427f8027011e0e52013c07909fe00340418009000a08340ae80fd03fe090413f808506820aac15a8871120a360c0ec8026811f017c3948284804f009c1ca4085810a31fc2c985c1170e03da042c00d00be14345f940798012001402d800b015201a603480f900c501a60ae806880c7003402f802b00c501a6006805f1599018e00882b10e01017e02f800d008e082c096406180120e4c26e405f801a069c3768a9f03aa00ac046801100b3016402f8069191207c4632405f80b22d641298b1080bb084442d4045827e011400840578366022202ac20d008d013e004804b89ba02ea00cc019009603bc0518009001a) (ReplayFast.packedGroup 4 0xc065402f80323c4a012c0f9032e00ea00dc01700360724124401b802e03e404b824f04862a8200bc0170956006c01240178036005c06f801b0022072c01a8038804b005c19f80251b8d006e12080f9032e011c006825904b60a0c01c803d0036084c10880451b0600640d880e7005e2ab200dc0b501f2065c66c803d034a00d400d80370452171c0a982ba802f005c01c803d801a017c07c81970235005e02380f9002e004401c8035007a010412e86c70426290a020c011049e072c02e801a807b00e400680f9032e09c401dcacd007a0ccc114403581f203d200dc0f9032e006a00bc197001a179c02381ff01f2090412d8259012217042eb827f007200d44f082110426005c55481ab0ea5005e07c803b0392005a01ec03d0386039201ec0f91151006e00d81c90a4500d607c819707f602442e386150cd200d46238acd006e008c15b828708d61d4c55480b3077e3d1c36c403b951a2bd471e8ad4802f330400b8b76807300b403488ce80372e945da81c31559001e016800b0012001c1de800500d2010c00e80ed001a00ac131827f007200dc01e801a8073244c054812f103223ec25f8688806f00ec623401d803a00b600c8046803b00742888173010e128c0d3815d09fe01e400881b10502025c3568a5d1161007600484dd001a))) (q (ReplayFast.packedGroup 3 0x904000804e804300440098020802b005401c402184820074004839300c20054029401b82ce006c071808b04a603040e38aa08037025c0e3813b189500560018c47004e01fc01181c704a62e5a009c0110482007400b801b07ba059c69f86b304ee0a043a0803900be0904108817f0bb203bc0078013002a109c149883100d625ea00cc0190e81006e289803e802f035410882130205004600880f9050600ac0168069000f000c07381b1157d000e0068039000e00441418003000f090400e801a8007011c00b8011000e000c0124007802209fc02380170006001c06580f9032e00a4010804d1c5a35e40ad4003805e) (q (ReplayFast.packedGroup 2 0x4400080050006000400340038006016c1588c1a800300cc0098a9f002a00040088241003a004c5278d830072006c4eb83cd035100560098d3f0031004e0088241003a000400981430029004e120801d002e050c1ee400180422a7c01080391a7e0044120801d0026006c0008281003e349404040018022) (ReplayFast.packedGroup 1 0xd0002057400480070002000c03480110482001466881b11b06025c153895c800f00240058001000a0044034800f01ce00c2001c0090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21577 : (runProg 6 (evenMask 217) (s21577,get4 s21577 0) p21577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h76 h84 h86 h88 h94 h96 h104 h106 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s21577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4901,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z5854,Z1148,Z1148⟩,⟨(R u113 Z2574 113),Z7192,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3577⟩,⟨⟨(R Z190 u84 84),(R Z5074 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z6713 u70 70),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u127 Z2841 127),Z7488,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨(R Z506 u76 76),(R Z5244 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1848,Z6862,Z1848,Z1848⟩,Z3073,(R Z4282 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z5436 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2218 108),(R Z7008 u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3351,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4934 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z6043 u70 70),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2645 u116 116),Z7249,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3639⟩,⟨⟨(R u38 Z262 38),Z5121,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1499 u95 95),Z6735,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2921 49),(R Z7696 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩,⟨⟨Z567,(R Z5289 u84 84),Z567,Z567⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6900 u70 70),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u127 Z3152 127),(R Z4384 u36 36)⟩,⟨⟨Z887,(R Z5570 u106 106),Z887,Z887⟩,⟨(R u110 Z2327 110),Z7045,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3432,(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4995 u76 76) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,(R Z6159 u116 116),Z1288,Z1288⟩,⟨(R u113 Z2733 113),Z7331,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩,⟨⟨(R u79 Z341 79),Z5190,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6762,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2978,(R Z7766 u116 116),Z2978,Z2978⟩,(R Z4050 u76 76)⟩,⟨⟨(R u79 Z658 79),(R (R Z5317 u36 36) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2022,(R Z6926 u70 70),Z2022,Z2022⟩,(R Z3201 u46 46),(R (R Z4564 u36 36) u106 106)⟩,⟨⟨Z969,(R Z5669 u36 36),Z969,Z969⟩,⟨(R u49 Z2514 49),(R Z7104 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488,(R Z4793 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5046 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1329 92),(R Z6559 u116 116),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R Z2800 u102 102),(R Z7395 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3799⟩,⟨⟨(R u65 Z441 65),(R Z5214 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z6812,Z1765,Z1765⟩,(R Z3016 u106 106),Z4184⟩,⟨⟨(R u110 Z704 110),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z2130 u106 106),(R Z6970 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3253 127),Z4676⟩,⟨⟨(R Z1072 u86 86),(R Z5782 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u113 Z2537 113),Z7146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531,(R Z4842 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4905 u76 76) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z5862,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2593 u116 116),Z7201,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3591⟩,⟨⟨Z194,(R Z5082 u86 86),Z194,Z194⟩,⟨Z1452,(R Z6718 u70 70),Z1452,Z1452⟩,⟨(R u127 Z2850 127),(R Z7586 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩,⟨⟨(R Z510 u106 106),(R (R Z5251 u84 84) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1871,Z6883,Z1871,Z1871⟩,(R (R Z3096 u28 28) u44 44),(R Z4306 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2225 108),(R Z7015 u70 70),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3375,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1247,(R Z6063 u70 70),Z1247,Z1247⟩,⟨(R Z2668 u36 36),Z7256,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3647⟩,⟨⟨Z300,(R Z5152 u36 36),Z300,Z300⟩,⟨Z1508,Z6740,Z1508,Z1508⟩,⟨(R u113 Z2946 113),(R (R Z7720 u94 94) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3885⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5296 u84 84) u106 106),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u38 Z1931 38),(R (R Z6906 u70 70) u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3163 127),Z4450⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5575,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2340,Z7052,Z2340,Z2340⟩,Z3437,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5019 u36 36) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1296,Z6203,Z1296,Z1296⟩,⟨(R u113 Z2744 113),(R Z7351 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩,⟨⟨Z353,(R (R Z5194 u84 84) u86 86),Z353,Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6768 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2988,(R Z7795 u116 116),Z2988,Z2988⟩,(R Z4074 u76 76)⟩,⟨⟨Z671,(R (R Z5330 u36 36) u86 86),Z671,Z671⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6933 u70 70),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u110 Z3211 110),(R Z4580 u36 36)⟩,⟨⟨Z986,(R Z5763 u36 36),Z986,Z986⟩,⟨(R u113 Z2525 113),(R Z7120 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5057 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z6571,Z1356,Z1356⟩,⟨(R (R Z2804 u86 86) u102 102),Z7422,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3823⟩,⟨⟨(R u65 Z450 65),(R Z5223 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1789 u36 36),(R (R Z6836 u94 94) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3037 63),(R Z4194 u84 84)⟩,⟨⟨(R u15 Z730 15),(R (R Z5381 u36 36) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2144,(R (R Z6986 u70 70) u94 94),Z2144,Z2144⟩,(R u63 Z3265 63),Z4704⟩,⟨⟨Z1082,(R Z5817 u106 106),Z1082,Z1082⟩,⟨(R u49 Z2542 49),(R Z7170 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3538,(R Z4865 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4919 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1161 88),(R Z5987 u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2597 49),Z7225,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3598⟩,⟨⟨(R u1 Z213 1),(R Z5087 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1471,(R Z6723 u70 70),Z1471,Z1471⟩,⟨Z2860,Z7604,Z2860,Z2860⟩,Z3868⟩,⟨⟨(R u15 Z519 15),(R (R Z5269 u36 36) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1887,(R Z6888 u70 70),Z1887,Z1887⟩,(R u108 (R u92 Z3107 92) 108),Z4322⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5546 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2276 108),(R (R Z7034 u70 70) u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3394,(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4950 u76 76) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1262,(R (R Z6091 u70 70) u116 116),Z1262,Z1262⟩,⟨(R u49 Z2706 49),Z7282,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3694⟩,⟨⟨(R u15 Z315 15),Z5166,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1518,Z6747,Z1518,Z1518⟩,⟨(R u113 Z2955 113),Z7739,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u15 Z622 15),(R Z5302 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6911 u70 70),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,Z3175,Z4484⟩,⟨⟨Z925,Z5585,Z925,Z925⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7058,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3455,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5036 u76 76) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1306,Z6231,Z1306,Z1306⟩,⟨Z2762,(R Z7359 u116 116),Z2762,Z2762⟩,Z3763⟩,⟨⟨(R u88 Z385 88),(R (R Z5200 u84 84) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6780,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2992,(R Z7816 u116 116),Z2992,Z2992⟩,(R Z4118 u76 76)⟩,⟨⟨Z683,(R Z5335 u86 86),Z683,Z683⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6940 u70 70),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R u63 Z3234 63),(R Z4624 u106 106)⟩,⟨⟨Z1031,(R (R Z5771 u36 36) u106 106),Z1031,Z1031⟩,⟨(R u113 Z2529 113),(R Z7127 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3505,Z4820⟩⟩,⟨⟨⟨Z149,(R (R Z5063 u36 36) u84 84),Z149,Z149⟩,⟨(R u92 Z1369 92),Z6599,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u63 Z2811 63),(R Z7443 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩,⟨⟨Z472,(R Z5229 u84 84),Z472,Z472⟩,⟨Z1799,Z6842,Z1799,Z1799⟩,(R u127 Z3051 127),(R Z4234 u84 84)⟩,⟨⟨(R u15 Z735 15),(R Z5405 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6992 u70 70),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3318,Z4726⟩,⟨⟨Z1086,Z5835,Z1086,Z1086⟩,⟨(R u49 Z2546 49),Z7175,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3553,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1181 u95 95),Z6023,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z7245 u94 94) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R u65 Z238 65),(R Z5108 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6730 u70 70),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u88 Z2889 88),Z7632,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3876⟩,⟨⟨(R u79 Z555 79),(R (R Z5275 u36 36) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1919 u102 102),(R Z6893 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3127 63),Z4362⟩,⟨⟨Z875,Z5563,Z875,Z875⟩,⟨(R Z2316 u46 46),Z7038,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3413,Z4765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4976 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1283,Z6131,Z1283,Z1283⟩,⟨(R u49 Z2719 49),(R Z7296 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩,⟨⟨(R u79 Z331 79),Z5178,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1525,(R Z6753 u94 94),Z1525,Z1525⟩,⟨Z2965,Z7746,Z2965,Z2965⟩,(R Z4021 u106 106)⟩,⟨⟨(R u79 Z647 79),(R Z5310 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1984 40),(R Z6917 u70 70),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3195,Z4508⟩,⟨⟨(R Z964 u84 84),(R Z5635 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3462,(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5041 u76 76) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1317 92),(R Z6527 u94 94),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u38 Z2773 38),Z7368,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3773⟩,⟨⟨(R u1 Z426 1),(R (R Z5205 u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6791,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R Z3012 u106 106),Z4134⟩,⟨⟨(R Z694 u46 46),(R (R Z5342 u36 36) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2104,(R (R Z6960 u70 70) u94 94),Z2104,Z2104⟩,(R u63 Z3239 63),(R Z4668 u106 106)⟩,⟨⟨Z1063,(R Z5777 u36 36),Z1063,Z1063⟩,⟨(R u113 Z2533 113),Z7136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521,Z4825⟩⟩,⟨⟨⟨Z174,(R Z5068 u84 84),Z174,Z174⟩,⟨(R u92 Z1376 92),Z6667,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2829,(R Z7450 u116 116),Z2829,Z2829⟩,Z3845⟩,⟨⟨Z483,(R Z5234 u84 84),Z483,Z483⟩,⟨Z1814,Z6855,Z1814,Z1814⟩,(R u127 Z3062 127),(R Z4254 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z5416 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2211 u44 44),(R Z6999 u70 70),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3324,(R (R Z4734 u76 76) u84 84)⟩,⟨⟨Z1096,(R Z5842 u106 106),Z1096,Z1096⟩,⟨(R u49 Z2550 49),Z7180,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3560,(R Z4888 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4902,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1150 u24 24),Z5855,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2575 113),Z7196,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5078 u36 36) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z6714 u70 70),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u127 Z2846 127),(R Z7578 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5246 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u108 Z1853 108),Z6873,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3092 u44 44),(R Z4290 u86 86)⟩,⟨⟨(R u15 Z760 15),(R (R Z5466 u36 36) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2219 108),(R Z7010 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3352,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4935 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6051 u70 70),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2656,Z7251,Z2656,Z2656⟩,Z3641⟩,⟨⟨(R u38 Z263 38),(R Z5128 u36 36),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1505,(R Z6737 u94 94),Z1505,Z1505⟩,⟨(R u49 Z2932 49),(R Z7703 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨Z576,(R Z5290 u84 84),Z576,Z576⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6901 u70 70),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R u127 Z3153 127),Z4418⟩,⟨⟨Z888,(R Z5571 u106 106),Z888,Z888⟩,⟨(R u110 Z2329 110),Z7047,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3433,(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1293,Z6163,Z1293,Z1293⟩,⟨(R u113 Z2738 113),(R Z7343 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3718⟩,⟨⟨(R u79 Z344 79),Z5191,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6763,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2979,(R Z7767 u116 116),Z2979,Z2979⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u79 Z659 79),(R (R Z5320 u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6929 u70 70) u116 116),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z3203 u46 46),(R Z4568 u36 36)⟩,⟨⟨Z973,(R Z5671 u36 36),Z973,Z973⟩,⟨(R u49 Z2515 49),Z7106,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3489,(R Z4794 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5048 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1330 92),Z6561,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R Z2801 u86 86),(R Z7396 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3810⟩,⟨⟨(R u65 Z446 65),(R (R Z5215 u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1786 u36 36),Z6816,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3017 u106 106),Z4186⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R (R Z5377 u36 36) u86 86),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R Z2131 u106 106),(R (R Z6982 u70 70) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3254 127),Z4688⟩,⟨⟨(R Z1074 u86 86),(R Z5786 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u113 Z2538 113),Z7150,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3533,(R Z4860 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4911 u36 36) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1156 88),(R Z5955 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2594,(R Z7216 u94 94),Z2594,Z2594⟩,Z3593⟩,⟨⟨(R u1 Z200 1),(R Z5083 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1453,(R (R Z6720 u70 70) u94 94),Z1453,Z1453⟩,⟨(R u127 Z2852 127),(R Z7587 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3863⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5255 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u38 Z1873 38),(R Z6884 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R Z3097 u28 28) u44 44),(R Z4310 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2241 u111 111),(R (R Z7024 u70 70) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3378,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4944 u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1248,(R Z6067 u70 70),Z1248,Z1248⟩,⟨(R Z2670 u36 36),Z7263,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3649⟩,⟨⟨(R u15 Z305 15),(R Z5154 u36 36),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1509,Z6742,Z1509,Z1509⟩,⟨(R u113 Z2947 113),(R (R Z7730 u94 94) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3886⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z5297 u84 84) u106 106),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u38 Z1934 38),(R Z6907 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3164 127),Z4458⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5578,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2341,Z7053,Z2341,Z2341⟩,Z3451,(R (R Z4777 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5020 u36 36) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1297,Z6211,Z1297,Z1297⟩,⟨(R u113 Z2745 113),(R Z7352 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩,⟨⟨(R u40 Z360 40),(R (R Z5195 u84 84) u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6769,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2989,Z7806,Z2989,Z2989⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨Z676,(R Z5332 u86 86),Z676,Z676⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z6935 u70 70) u94 94),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,(R u110 Z3220 110),(R Z4584 u36 36)⟩,⟨⟨(R (R Z991 u24 24) u28 28),(R Z5765 u36 36),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u113 Z2526 113),(R Z7122 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496,(R Z4816 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5059 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1363 u28 28),Z6579,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7434 u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3826⟩,⟨⟨(R u65 Z452 65),(R (R Z5225 u36 36) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1796,(R Z6837 u94 94),Z1796,Z1796⟩,(R u127 Z3045 127),(R Z4202 u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z5400 u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2145,(R (R (R Z6989 u70 70) u94 94) u116 116),Z2145,Z2145⟩,(R u63 Z3266 63),Z4706⟩,⟨⟨Z1083,(R Z5820 u106 106),Z1083,Z1083⟩,⟨(R u49 Z2543 49),(R Z7171 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3539,(R Z4866 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4920 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1162 88),Z5991,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2598 49),Z7226,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3601⟩,⟨⟨(R u65 Z232 65),(R Z5092 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1490,(R Z6725 u70 70),Z1490,Z1490⟩,⟨Z2870,Z7610,Z2870,Z2870⟩,Z3873⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1911,(R (R Z6890 u70 70) u94 94),Z1911,Z1911⟩,(R u108 (R u92 Z3113 92) 108),(R Z4332 u36 36)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5548 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R Z7035 u70 70) u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3395,Z4754⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4959 u76 76) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1267,(R Z6095 u70 70),Z1267,Z1267⟩,⟨(R u49 Z2707 49),(R Z7290 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u15 Z318 15),(R Z5172 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1519,Z6748,Z1519,Z1519⟩,⟨(R u113 Z2956 113),Z7740,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3990⟩,⟨⟨(R u15 Z634 15),(R Z5304 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1943 38),(R (R Z6914 u70 70) u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3177,(R Z4488 u106 106)⟩,⟨⟨Z926,Z5586,Z926,Z926⟩,⟨(R u110 Z2384 110),Z7062,(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3456,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5037 u76 76) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z6283 u116 116),Z1307,Z1307⟩,⟨(R u38 Z2767 38),Z7360,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3765⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1712,(R Z6782 u94 94),Z1712,Z1712⟩,⟨Z2998,Z7817,Z2998,Z2998⟩,(R Z4122 u84 84)⟩,⟨⟨Z688,(R Z5337 u86 86),Z688,Z688⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R Z6943 u70 70) u116 116),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,(R u63 Z3235 63),Z4644⟩,⟨⟨Z1032,(R (R Z5772 u36 36) u106 106),Z1032,Z1032⟩,⟨(R u113 Z2530 113),Z7129,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3506,Z4821⟩⟩,⟨⟨⟨Z158,(R Z5065 u84 84),Z158,Z158⟩,⟨(R u92 Z1370 92),(R Z6619 u116 116),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u63 Z2814 63),Z7444,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨Z475,(R Z5230 u84 84),Z475,Z475⟩,⟨Z1800,(R Z6845 u116 116),Z1800,Z1800⟩,(R u127 Z3056 127),(R Z4242 u84 84)⟩,⟨⟨(R u15 Z737 15),(R Z5406 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6993 u70 70),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3319,Z4730⟩,⟨⟨Z1093,(R Z5838 u106 106),Z1093,Z1093⟩,⟨(R u49 Z2547 49),(R Z7177 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3555,(R Z4883 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4929 u76 76) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6027,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u113 Z2634 113),(R Z7246 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R u65 Z239 65),Z5112,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6731,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7689 u94 94),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3877⟩,⟨⟨(R u79 Z556 79),(R (R Z5276 u36 36) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1920 u102 102),(R Z6895 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3128 63),Z4364⟩,⟨⟨Z876,Z5564,Z876,Z876⟩,⟨(R Z2318 u46 46),Z7040,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3417,Z4766⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4977 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1285,Z6135,Z1285,Z1285⟩,⟨(R u113 Z2727 113),(R Z7304 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3706⟩,⟨⟨(R u79 Z334 79),Z5180,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1526 u32 32),Z6754,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2966,Z7747,Z2966,Z2966⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z5311 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2015,(R Z6919 u70 70),Z2015,Z2015⟩,(R Z3198 u46 46),Z4510⟩,⟨⟨(R Z965 u84 84),Z5640,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7071 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3463,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5042 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1318 92),Z6535,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2775,Z7371,Z2775,Z2775⟩,Z3774⟩,⟨⟨(R u65 Z434 65),(R (R Z5206 u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6792,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z3013,Z4138⟩,⟨⟨(R Z695 u46 46),(R Z5349 u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2107,(R Z6961 u70 70),Z2107,Z2107⟩,(R u63 Z3241 63),(R Z4670 u106 106)⟩,⟨⟨Z1065,(R Z5778 u36 36),Z1065,Z1065⟩,⟨(R u113 Z2534 113),Z7139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3522,(R Z4828 u36 36)⟩⟩,⟨⟨⟨Z180,(R Z5070 u84 84),Z180,Z180⟩,⟨(R u92 Z1377 92),(R Z6703 u116 116),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u127 Z2834 127),Z7451,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨Z484,(R (R Z5237 u36 36) u84 84),Z484,Z484⟩,⟨Z1815,Z6857,Z1815,Z1815⟩,(R u127 Z3063 127),(R Z4258 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z5417 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2212 u44 44),(R Z7000 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3325,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R Z1098 u24 24),(R Z5844 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u49 Z2551 49),Z7186,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561,Z4889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4903,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1151 u24 24),Z5856,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2576 113),(R Z7199 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3579⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z5080 u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z6715 u70 70),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨(R u127 Z2847 127),(R Z7580 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3859⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5248 u36 36) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u108 Z1859 108),(R Z6881 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3093 u28 28),(R Z4294 u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z5481 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2223 108),(R (R Z7013 u70 70) u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3357,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4936 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R (R Z6059 u70 70) u94 94),Z1235,Z1235⟩,⟨Z2662,(R Z7254 u116 116),Z2662,Z2662⟩,Z3642⟩,⟨⟨(R u38 Z267 38),(R Z5149 u36 36),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1506,Z6738,Z1506,Z1506⟩,⟨(R u113 Z2940 113),(R Z7710 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3882⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5291 u84 84),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6902 u70 70),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R u127 Z3154 127),Z4422⟩,⟨⟨Z889,Z5572,Z889,Z889⟩,⟨(R u110 Z2330 110),(R Z7050 u116 116),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3434,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5016 u36 36) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1294,Z6195,Z1294,Z1294⟩,⟨(R u113 Z2739 113),(R Z7347 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨(R u79 Z346 79),Z5192,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6764,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2981,Z7768,Z2981,Z2981⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z5327 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6930 u70 70),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3208,(R Z4570 u36 36)⟩,⟨⟨Z974,(R Z5690 u106 106),Z974,Z974⟩,⟨(R u49 Z2518 49),(R Z7118 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5054 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1339 u94 94),Z6563,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7412 u94 94),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3813⟩,⟨⟨(R u65 Z447 65),(R Z5219 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1787 u36 36),Z6817,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 Z3024 63),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u15 Z726 15),(R (R Z5379 u36 36) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2133 u106 106),(R (R Z6983 u70 70) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3257 127),Z4690⟩,⟨⟨Z1075,(R Z5787 u36 36),Z1075,Z1075⟩,⟨(R u113 Z2540 113),Z7151,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3534,(R (R Z4861 u36 36) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4914 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1158 88),Z5959,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u49 Z2595 49),Z7217,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3594⟩,⟨⟨(R u1 Z201 1),(R Z5085 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1454,(R Z6721 u70 70),Z1454,Z1454⟩,⟨Z2855,Z7595,Z2855,Z2855⟩,Z3864⟩,⟨⟨Z512,(R Z5256 u84 84),Z512,Z512⟩,⟨(R u38 Z1874 38),(R Z6885 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u108 Z3100 108),Z4314⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7025 u70 70),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3392,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1259,(R Z6071 u70 70),Z1259,Z1259⟩,⟨Z2700,(R Z7269 u116 116),Z2700,Z2700⟩,Z3651⟩,⟨⟨(R u15 Z308 15),(R Z5155 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,(R Z6745 u116 116),Z1510,Z1510⟩,⟨(R u113 Z2952 113),(R (R Z7731 u94 94) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3915⟩,⟨⟨Z618,(R Z5300 u84 84),Z618,Z618⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6908 u70 70),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,(R u127 Z3165 127),Z4462⟩,⟨⟨(R Z915 u86 86),Z5579,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2347 u111 111),Z7055,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3452,(R Z4778 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5029 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1298,Z6225,Z1298,Z1298⟩,⟨Z2750,Z7354,Z2750,Z2750⟩,Z3739⟩,⟨⟨(R u40 Z366 40),(R (R Z5196 u84 84) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6777,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2990,Z7807,Z2990,Z2990⟩,(R Z4114 u76 76)⟩,⟨⟨Z679,(R (R Z5333 u86 86) u106 106),Z679,Z679⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z6936 u70 70),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,(R (R Z3225 u94 94) u128 128),(R Z4586 u36 36)⟩,⟨⟨Z1023,(R (R Z5768 u36 36) u106 106),Z1023,Z1023⟩,⟨(R u113 Z2527 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498,Z4818⟩⟩,⟨⟨⟨Z141,(R Z5060 u84 84),Z141,Z141⟩,⟨(R Z1364 u28 28),(R Z6591 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2806,(R (R Z7441 u94 94) u116 116),Z2806,Z2806⟩,Z3827⟩,⟨⟨Z459,(R Z5227 u84 84),Z459,Z459⟩,⟨Z1797,(R Z6838 u94 94),Z1797,Z1797⟩,(R u127 Z3049 127),(R Z4206 u84 84)⟩,⟨⟨(R u15 Z732 15),(R (R Z5401 u86 86) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2146,(R (R Z6990 u70 70) u94 94),Z2146,Z2146⟩,(R u63 Z3269 63),Z4708⟩,⟨⟨Z1084,Z5823,Z1084,Z1084⟩,⟨(R u49 Z2544 49),Z7172,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540,(R Z4867 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1165 88),Z5995,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u49 Z2610 49),(R Z7238 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3602⟩,⟨⟨(R u65 Z233 65),(R Z5095 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1491,(R (R Z6728 u70 70) u116 116),Z1491,Z1491⟩,⟨(R u40 Z2871 40),Z7611,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3874⟩,⟨⟨(R u79 Z550 79),(R (R Z5272 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1912,(R Z6891 u70 70),Z1912,Z1912⟩,Z3124,(R Z4342 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5549 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),(R Z7036 u70 70),(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,Z3397,(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4969 u36 36) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1268,(R Z6099 u70 70),Z1268,Z1268⟩,⟨(R u49 Z2712 49),(R Z7291 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3699⟩,⟨⟨(R u15 Z320 15),(R Z5175 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1520,Z6749,Z1520,Z1520⟩,⟨(R u113 Z2958 113),Z7742,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4002⟩,⟨⟨(R u79 Z645 79),(R Z5305 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1977,(R Z6915 u70 70),Z1977,Z1977⟩,Z3182,Z4502⟩,⟨⟨Z940,(R (R Z5610 u36 36) u106 106),Z940,Z940⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7065 u116 116),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3458,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5039 u76 76) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1308,Z6411,Z1308,Z1308⟩,⟨Z2768,Z7361,Z2768,Z2768⟩,Z3767⟩,⟨⟨(R u1 Z414 1),(R (R Z5202 u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1736 u36 36),Z6783,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z3002,(R Z7841 u116 116),Z3002,Z3002⟩,(R Z4126 u86 86)⟩,⟨⟨Z692,(R Z5338 u86 86),Z692,Z692⟩,⟨Z2083,(R Z6944 u70 70),Z2083,Z2083⟩,(R u63 Z3237 63),Z4648⟩,⟨⟨Z1046,(R (R Z5773 u36 36) u106 106),Z1046,Z1046⟩,⟨(R u113 Z2531 113),(R Z7134 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3510,Z4823⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5066 u84 84) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u92 Z1371 92),Z6623,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u63 Z2815 63),Z7445,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3832⟩,⟨⟨Z478,(R Z5232 u84 84),Z478,Z478⟩,⟨Z1808,Z6846,Z1808,Z1808⟩,(R u127 Z3057 127),(R Z4246 u84 84)⟩,⟨⟨(R u15 Z738 15),(R Z5409 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6995 u70 70),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3320,Z4732⟩,⟨⟨Z1094,(R Z5840 u106 106),Z1094,Z1094⟩,⟨(R u49 Z2548 49),Z7178,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3557,(R Z4886 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z6031 u70 70),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u113 Z2635 113),(R Z7247 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R Z244 u70 70),Z5113,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6732,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2912,(R (R Z7694 u94 94) u116 116),Z2912,Z2912⟩,Z3878⟩,⟨⟨(R u79 Z557 79),(R (R Z5285 u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1922 u102 102),(R (R Z6898 u70 70) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3140 63),Z4366⟩,⟨⟨Z877,(R Z5566 u106 106),Z877,Z877⟩,⟨(R Z2319 u46 46),(R Z7042 u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3418,Z4767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4984 u76 76) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1286,Z6139,Z1286,Z1286⟩,⟨(R u113 Z2731 113),Z7305,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3707⟩,⟨⟨(R u79 Z335 79),Z5181,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6756,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2976,(R Z7756 u116 116),Z2976,Z2976⟩,Z4044⟩,⟨⟨(R u79 Z656 79),(R Z5312 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2016,(R (R Z6921 u70 70) u94 94),Z2016,Z2016⟩,Z3199,Z4512⟩,⟨⟨(R Z966 u84 84),Z5642,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7080,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3465,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5044 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,Z6539,Z1324,Z1324⟩,⟨Z2781,(R Z7374 u116 116),Z2781,Z2781⟩,Z3793⟩,⟨⟨(R u65 Z437 65),(R (R Z5207 u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1762 u106 106),(R Z6807 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z3014 u106 106),Z4142⟩,⟨⟨(R Z696 u46 46),(R (R Z5353 u36 36) u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z2108,(R (R Z6968 u70 70) u116 116),Z2108,Z2108⟩,(R u63 Z3242 63),(R Z4672 u106 106)⟩,⟨⟨(R Z1070 u86 86),(R Z5780 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u113 Z2535 113),Z7143,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3527,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5071 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1393 u95 95),(R Z6707 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 Z2837 127),(R Z7486 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩,⟨⟨Z491,(R Z5239 u84 84),Z491,Z491⟩,⟨Z1817,(R Z6860 u116 116),Z1817,Z1817⟩,Z3068,(R Z4262 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z5424 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2214 u44 44),(R (R Z7006 u70 70) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3327,(R Z4737 u76 76)⟩,⟨⟨(R Z1102 u24 24),(R Z5850 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u113 Z2572 113),Z7187,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572,Z4891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4904 u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1153 u24 24),Z5861,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2577 113),Z7200,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3589⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5081 u86 86) u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1447,(R Z6716 u70 70),Z1447,Z1447⟩,⟨(R u127 Z2849 127),(R (R Z7585 u94 94) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5250 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6882 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z3094 u28 28) u44 44),(R Z4302 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2224 108),(R Z7014 u70 70),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3359,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4938 u76 76) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1236,(R Z6061 u70 70),Z1236,Z1236⟩,⟨Z2665,Z7255,Z2665,Z2665⟩,Z3644⟩,⟨⟨Z268,(R (R Z5150 u36 36) u106 106),Z268,Z268⟩,⟨Z1507,Z6739,Z1507,Z1507⟩,⟨(R u113 Z2943 113),(R Z7711 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5295 u84 84) u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u38 Z1930 38),(R Z6904 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3162 127),(R Z4432 u36 36)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5574,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u110 Z2331 110),Z7051,(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3436,(R (R Z4774 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5018 u36 36) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1295,Z6199,Z1295,Z1295⟩,⟨(R u113 Z2743 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3722⟩,⟨⟨Z349,(R (R Z5193 u84 84) u86 86),Z349,Z349⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6766,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2984,(R Z7794 u116 116),Z2984,Z2984⟩,(R Z4062 u76 76)⟩,⟨⟨Z669,(R Z5328 u86 86),Z669,Z669⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6931 u70 70),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u110 Z3209 110),(R Z4572 u36 36)⟩,⟨⟨Z980,(R Z5762 u36 36),Z980,Z980⟩,⟨(R u49 Z2524 49),(R Z7119 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493,(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5055 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,Z6567,Z1341,Z1341⟩,⟨(R (R Z2803 u86 86) u102 102),Z7421,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3820⟩,⟨⟨(R u65 Z449 65),(R Z5220 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1788 u36 36),(R Z6829 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3025 63),(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),(R (R Z5380 u36 36) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2134 u106 106),(R (R Z6984 u70 70) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z4692⟩,⟨⟨Z1081,(R Z5788 u36 36),Z1081,Z1081⟩,⟨Z2541,(R Z7160 u116 116),Z2541,Z2541⟩,Z3536,(R Z4863 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4918 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1159 88),Z5967,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2596 49),(R Z7224 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3595⟩,⟨⟨(R u1 Z206 1),(R Z5086 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1470,(R Z6722 u70 70),Z1470,Z1470⟩,⟨Z2859,Z7596,Z2859,Z2859⟩,Z3866⟩,⟨⟨(R u15 Z518 15),(R Z5257 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1880 38),(R Z6886 u70 70),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u92 Z3101 92),Z4318⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5530,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z7026 u70 70),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3393,(R Z4751 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4949 u76 76) u86 86),Z35,Z35⟩,⟨Z1260,(R Z6079 u70 70),Z1260,Z1260⟩,⟨(R u49 Z2701 49),Z7270,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3689⟩,⟨⟨(R u15 Z309 15),(R Z5156 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1517,Z6746,Z1517,Z1517⟩,⟨(R u113 Z2953 113),(R Z7732 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3978⟩,⟨⟨(R u15 Z621 15),(R Z5301 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6909 u70 70),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R u127 Z3166 127),Z4466⟩,⟨⟨Z922,Z5584,Z922,Z922⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z7057 u94 94),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3454,(R Z4779 u84 84)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z5030 u76 76),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1305,Z6227,Z1305,Z1305⟩,⟨Z2753,Z7356,Z2753,Z2753⟩,Z3756⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6778,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2991,(R Z7815 u116 116),Z2991,Z2991⟩,(R Z4116 u76 76)⟩,⟨⟨Z682,(R Z5334 u86 86),Z682,Z682⟩,⟨(R u40 Z2040 40),(R Z6938 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3232 63),(R Z4588 u36 36)⟩,⟨⟨Z1025,(R (R Z5769 u36 36) u106 106),Z1025,Z1025⟩,⟨(R u113 Z2528 113),(R Z7126 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500,(R Z4819 u106 106)⟩⟩,⟨⟨⟨Z146,(R Z5061 u84 84),Z146,Z146⟩,⟨(R Z1366 u28 28),Z6595,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 Z2808 63),(R Z7442 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3828⟩,⟨⟨Z471,(R (R Z5228 u84 84) u106 106),Z471,Z471⟩,⟨Z1798,Z6840,Z1798,Z1798⟩,(R u127 Z3050 127),(R (R Z4216 u36 36) u84 84)⟩,⟨⟨(R u15 Z733 15),(R (R Z5402 u86 86) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z2156,(R (R Z6991 u70 70) u94 94),Z2156,Z2156⟩,Z3317,Z4724⟩,⟨⟨Z1085,Z5826,Z1085,Z1085⟩,⟨(R u49 Z2545 49),Z7173,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3543,(R Z4876 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4923 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1171,(R Z6019 u116 116),Z1171,Z1171⟩,⟨(R u113 Z2632 113),(R Z7240 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩,⟨⟨(R u65 Z237 65),(R Z5105 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1492,(R Z6729 u70 70),Z1492,Z1492⟩,⟨(R Z2881 u24 24),(R Z7631 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3875⟩,⟨⟨(R u79 Z551 79),(R (R Z5274 u36 36) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1918 u102 102),(R Z6892 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3126 63),Z4358⟩,⟨⟨Z864,(R Z5550 u36 36),Z864,Z864⟩,⟨Z2295,Z7037,Z2295,Z2295⟩,Z3412,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4972 u76 76) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1282,Z6103,Z1282,Z1282⟩,⟨(R u49 Z2713 49),Z7292,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3703⟩,⟨⟨(R u79 Z328 79),(R Z5176 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1522 u32 32),Z6751,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2961,(R Z7745 u116 116),Z2961,Z2961⟩,(R Z4012 u36 36)⟩,⟨⟨(R u79 Z646 79),(R Z5306 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1978 40),(R Z6916 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3190,Z4506⟩,⟨⟨Z941,(R Z5616 u36 36),Z941,Z941⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),Z7066,(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,Z3460,(R Z4785 u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5040 u76 76) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1316 92),(R Z6495 u94 94),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u38 Z2769 38),(R Z7367 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3771⟩,⟨⟨(R u1 Z415 1),(R (R Z5203 u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1754,(R Z6790 u116 116),Z1754,Z1754⟩,⟨Z3009,(R Z7852 u116 116),Z3009,Z3009⟩,Z4130⟩,⟨⟨(R Z693 u46 46),(R Z5339 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2084,(R Z6945 u70 70),Z2084,Z2084⟩,(R u63 Z3238 63),(R Z4661 u106 106)⟩,⟨⟨Z1048,(R Z5774 u36 36),Z1048,Z1048⟩,⟨(R u113 Z2532 113),Z7135,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517,Z4824⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5067 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u92 Z1375 92),(R Z6663 u116 116),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 Z2826 63),Z7447,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩,⟨⟨Z480,(R Z5233 u84 84),Z480,Z480⟩,⟨Z1813,Z6847,Z1813,Z1813⟩,(R u127 Z3061 127),(R Z4250 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z5415 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2189,(R (R Z6998 u70 70) u116 116),Z2189,Z2189⟩,Z3323,(R Z4733 u76 76)⟩,⟨⟨Z1095,(R Z5841 u106 106),Z1095,Z1095⟩,⟨(R u49 Z2549 49),Z7179,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3559,(R Z4887 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4931 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1218 88),(R Z6035 u70 70),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u113 Z2636 113),Z7248,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨Z261,(R Z5117 u36 36),Z261,Z261⟩,⟨(R (R Z1497 u94 94) u95 95),Z6733,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2920 49),(R Z7695 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩,⟨⟨(R Z562 u76 76),(R Z5287 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1923,(R Z6899 u70 70),Z1923,Z1923⟩,(R u127 Z3151 127),Z4374⟩,⟨⟨Z885,(R Z5569 u106 106),Z885,Z885⟩,⟨(R u110 Z2326 110),Z7043,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3420,(R (R Z4768 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4992 u36 36) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,Z6147,Z1287,Z1287⟩,⟨(R u113 Z2732 113),(R Z7321 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3708⟩,⟨⟨(R u79 Z340 79),Z5182,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6761 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2977,Z7757,Z2977,Z2977⟩,Z4046⟩,⟨⟨(R u79 Z657 79),(R Z5313 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2019,(R Z6922 u70 70),Z2019,Z2019⟩,(R Z3200 u46 46),(R Z4560 u36 36)⟩,⟨⟨(R Z967 u84 84),(R Z5664 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u49 Z2511 49),(R Z7096 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3467,(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5045 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1328 92),Z6547,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2790,Z7387,Z2790,Z2790⟩,Z3794⟩,⟨⟨(R u65 Z440 65),(R (R Z5212 u36 36) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6808,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R Z3015 u106 106),Z4178⟩,⟨⟨(R Z697 u46 46),(R (R Z5374 u36 36) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2109,(R Z6969 u70 70),Z2109,Z2109⟩,(R u63 Z3247 63),Z4674⟩,⟨⟨(R Z1071 u86 86),(R Z5781 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u113 Z2536 113),Z7144,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528,(R Z4839 u36 36)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5072 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z6711,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u127 Z2840 127),(R Z7487 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3849⟩,⟨⟨Z502,(R (R Z5240 u84 84) u106 106),Z502,Z502⟩,⟨(R u108 Z1846 108),Z6861,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3071,(R Z4266 u86 86)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z5429,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u108 Z2217 108),(R Z7007 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3328,(R (R Z4741 u36 36) u76 76)⟩,⟨⟨Z1129,(R Z5851 u106 106),Z1129,Z1129⟩,⟨(R u113 Z2573 113),(R Z7191 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575,Z4893⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21577 ok21577)
