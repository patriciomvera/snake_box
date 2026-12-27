import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211559) (lf 111063023042616) (lf 90117)) (node (lf 6509830173) (lf 131951596797976) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 1080973869248512072) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930637) (lf 81373255860236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9740205143287027277828) (lf 3490133) (lf 129755660517446) (lf 9740205143287027277828)) (node (lf 11745452175) (lf 100059853537308) (lf 11745452175) (lf 11745452175)) (node (lf 51132995624981) (lf 945860934235734024) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 6789140490831622602772) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 9663963152) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655833) (lf 12482936890) (lf 3825655833) (lf 3825655833)) (node (lf 68725718491165) (lf 12819333180) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255332411) (lf 6789167521225479897124) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428896601853558792) (lf 1080943082922541072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 7600959373956556062766) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 81372987424776) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 7305793449980110340134) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3359031) (lf 7453367414664683094076) (lf 1597587)) (node (lf 1351843) (lf 7600896311467144855576) (lf 1351843) (lf 1351843)) (node (lf 12249052438445024641036) (lf 9298276015816687157320) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211051) (lf 6567788564747913576460) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033517067) (lf 3408225) (lf 134154512400466) (lf 5033517067)) (node (lf 133603213631667) (lf 981894675969933340) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 14966423564) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 6789203541226405904404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 113263120072776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1062958370959122502) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 101166076067876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 819734302656217104) (lf 1946378259) (lf 1946378259)) (node (lf 1026930679425286276) (lf 9150485880549023481910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 7231889363602151653384) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 101166478721066) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 134153036005436) (lf 13221568645)) (node (lf 15503646887) (lf 1116976278525280280) (lf 15503646887) (lf 15503646887)) (node (lf 15101190345) (lf 1008926169741606988) (lf 15101190345) (lf 15101190345)) (node (lf 62129856946281) (lf 9002839847275296391180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094107685) (lf 131948912214044) (lf 4094107685) (lf 4094107685)) (node (lf 138003542139091) (lf 860288694903832612) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130743) (lf 7305793440084505690132) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704458261) (lf 16107724912) (lf 5704458261) (lf 5704458261)) (node (lf 4362575931) (lf 13825114190) (lf 4362575931) (lf 4362575931)) (node (lf 942147) (lf 15570821224) (lf 942147) (lf 942147)) (node (lf 139104664395965) (lf 8707745998485074772004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 981863889644388368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 7896134307331279798330) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044872) (lf 103363220307976) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244301) (lf 9002857882564526833714) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 8560235113882099269700) (lf 13355786375)) (node (lf 1044936279761125512) (lf 12214255644) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47834460741651) (lf 8265123247394833252438) (lf 47834460741651) (lf 47834460741651)) (node (lf 17248952557) (lf 8560181039900245147660) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 3473785) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957927) (lf 123156980039726) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 891817741525762098) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554745) (lf 8117513229723985657876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 83572547584016) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 136354475212896) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 7231754255613330292744) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 8560280132286187012132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 83568521084952) (lf 1319067) (lf 1319067)) (node (lf 15638012101) (lf 119852807913536) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 127552476479496) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 7231970454783723536440) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 115461069619256) (lf 1138821)) (node (lf 4362346513) (lf 783709902341521432) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 7896134315027861192776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 9002677717688710758412) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13490004103) (lf 3424599) (lf 115462277578826) (lf 13490004103)) (node (lf 16040452239) (lf 1080966172666970140) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045637) (lf 1044909887320743944) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 7453223277486374420500) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 927825091356811288) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 138550948364346) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295962) (lf 1004413780731969604) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599003) (lf 6789203550022498926628) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094462613) (lf 109960827043856) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 837769591886659638) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 6567779555349635563528) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 108862791794726) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 8560172059089269456956) (lf 1409359877)) (node (lf 1351717) (lf 927825091357048856) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339946054) (lf 1008919572671742028) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 6789203536828359393292) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3514795) (lf 129757136912476) (lf 13624254603)) (node (lf 1089973376418857106) (lf 5637767196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951382) (lf 1098983321835044876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 138554908754148) (lf 7453286327881157722132) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013707411) (lf 1597504) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 123158724870216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457348640) (lf 14966931530) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245757) (lf 7231970443788607258660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 79169937997840) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 981884780365381686) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 9002776794681489833992) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 8560181056392919564330) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 9003074060844199149628) (lf 11074183301)) (node (lf 1515687) (lf 963853888913047576) (lf 1515687) (lf 1515687)) (node (lf 15101190289) (lf 1117024657037197388) (lf 15101190289) (lf 15101190289)) (node (lf 1657386792662171752) (lf 8117414146134136815628) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797112474236461066) (lf 3285391) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7852204069) (lf 1008926169741606940) (lf 7852204069) (lf 7852204069)) (node (lf 138003542139035) (lf 1044940127917113380) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 8117450179329202356244) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572884127876) (lf 109956263641123) (lf 83572884127876) (lf 83572884127876)) (node (lf 8389107771) (lf 136353267253326) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 15839518828) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 8043708236831480463376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 109956263641152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 7453367386077380771848) (lf 16712016103) (lf 16712016103)) (node (lf 3408145) (lf 108863597101106) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 129755526299716) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 622620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 860264503768612872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974505) (lf 9002920912068589207564) (lf 1974505) (lf 1974505))) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 1044940128856637490) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185273) (lf 129752305074196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429659287) (lf 684626312492679184) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 138555109113976) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 8117197971152999383048) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 9003056033251550101540) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1080947480969052184) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 1008926169741606976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 9003001974662858768392) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 8560136028093227171896) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 129754720993336) (lf 1138823)) (node (lf 15100813465) (lf 9297942723055982067736) (lf 15100813465) (lf 15100813465)) (node (lf 59929625469003) (lf 1080973869248577608) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 6789140486433576091660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268844169) (lf 3391835) (lf 134153975529546) (lf 10268844169)) (node (lf 1974417) (lf 5637668892) (lf 1974417) (lf 1974417)) (node (lf 12544308438262509879316) (lf 860268902083624972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329415253) (lf 8707601874500905631764) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805715085) (lf 548892) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023577) (lf 688192) (lf 66524816023577) (lf 66524816023577)) (node (lf 16913244378) (lf 1044942878508122180) (lf 16913244378) (lf 16913244378)) (node (lf 16846250203) (lf 7453286336677250744356) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 117657408552976) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904130) (lf 927841584031465526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 120957419880486) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 8560181066288524214332) (lf 2483134469)) (node (lf 30239724199943) (lf 1080947480969347096) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714443) (lf 123151745450060) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 6936804511016068513804) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3228003) (lf 134156257230956) (lf 13624369291)) (node (lf 3825623061) (lf 136347495530524) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 882810540257738772) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 6936804515414115024916) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 13825065036) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 14094426194) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 8560136017098110894116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 981863889644290064) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 9150666024534118629430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 8707664918298619166728) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 101167015591986) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3342663) (lf 8707755023276515573828) (lf 1105927)) (node (lf 1515685) (lf 1116976278525345816) (lf 1515685) (lf 1515685)) (node (lf 131956429406408) (lf 8043744299713359953998) (lf 131956429406408) (lf 131956429406408)) (node (lf 132507192107241) (lf 7453367388276404027404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174300680324) (lf 3482023) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852236821) (lf 1135043453861691420) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956933029675210) (lf 860285396771553322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 108861583835156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10201768068) (lf 1080973872671359048) (lf 10201768068) (lf 10201768068)) (node (lf 68723839311901) (lf 16107044948) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1062977062656868447) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 8560199067492894195748) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 10200776728) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 113254932774976) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 9002893888271801679880) (lf 16712016101) (lf 16712016101)) (node (lf 3522833) (lf 120958225186866) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 9003002007648207601732) (lf 13745036271623)) (node (lf 1053944579064422562) (lf 14630469660) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 860280996443275272) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 129751768203276) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 3473789) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 119858981978166) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057749) (lf 882806688410271800) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 8707908119275567382548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 8043465042451602014224) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 927837185984954414) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 6051198663690790535176) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 8707664934791293583398) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 10201071640) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 1117024657037197376) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 6124985642184786214924) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 7748515317645549535288) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 8707908139066776682552) (lf 1204363)) (node (lf 303139) (lf 819738700702728216) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 8265105225299742343240) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554573168874) (lf 90169349013516) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1138699) (lf 3244381) (lf 9003074068540780544074) (lf 1138699)) (node (lf 7717969971) (lf 136347495432220) (lf 7717969971) (lf 7717969971)) (node (lf 12618104422856248672278) (lf 1004410478438940684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131093) (lf 8560036929110215540756) (lf 8121131093) (lf 8121131093))) (node (node (lf 1187977) (lf 123158389325852) (lf 1187977) (lf 1187977)) (node (lf 16711622809) (lf 16107044928) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 9002812838871671652388) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 136349106503696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943859833552900) (lf 1116992771199598646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8707601867903835865096) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 9003056034351061729318) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 9002956967253887303740) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 900803493995544600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714383) (lf 981902372551442508) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 101164465455116) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3211625) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852236851) (lf 1008919572671741980) (lf 7852236851) (lf 7852236851)) (node (lf 104575551798932480008470554) (lf 990873288258060308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986667575) (lf 9002839851673342902292) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 14631329882) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 15033172044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 14765514844) (lf 876645) (lf 876645)) (node (lf 141304224653501) (lf 7748515306650433257508) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537050976269) (lf 1134986279256588304) (lf 33537050976269) (lf 33537050976269)) (node (lf 113812943986823) (lf 900822185156345914) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 101164197019656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 7231970451485188653106) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 8707773037675025088580) (lf 4765048839)) (node (lf 1515657) (lf 9298167903037351002136) (lf 1515657) (lf 1515657)) (node (lf 1080987069697294480) (lf 981902372551442516) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194345) (lf 8707745985290935238668) (lf 16175194345) (lf 16175194345))) (node (node (lf 9664831620) (lf 3252619) (lf 9664831620) (lf 9664831620)) (node (lf 1499191) (lf 11677564974) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1098983323848310826) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164280) (lf 8117477200926966628372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 119859854393428) (lf 3691192343) (lf 3691192343)) (node (lf 16912982202) (lf 131955757547606) (lf 16912982202) (lf 16912982202)) (node (lf 1990891) (lf 6051162634893771505672) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 120957285662756) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 83567178907672) (lf 188431) (lf 188431)) (node (lf 13490512069) (lf 136347495530560) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 111059801817096) (lf 16175145161) (lf 16175145161)) (node (lf 3473689) (lf 8560280139982768406578) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 111063962566726) (lf 40133852274697)) (node (lf 1433647) (lf 16912449564) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 882810539452432392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 111830139851395719213236274) (lf 8707908114877520871436) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 14966784056) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615731) (lf 7231871364596804927524) (lf 8389615731) (lf 8389615731))) (node (node (lf 31337759285257) (lf 9663905808) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 1008901980485582894) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 8707691956389057855526) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 10201235480) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 109956800544840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 6936642381429482881036) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 8707746009480191049784) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 8117477220718175928376) (lf 155655)) (node (lf 2214797329) (lf 136349643374616) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 1117002666804346952) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623630630988) (lf 8117234002149041668108) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84122371432583) (lf 3539285) (lf 134153707094086) (lf 84122371432583)) (node (lf 16040452267) (lf 100060658843676) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 12818907144) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 6936714443421567451156) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 10939924496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639543) (lf 123157785346106) (lf 8120639543) (lf 8120639543)) (node (lf 105181121531399715726983244) (lf 12617244732) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8255135803) (lf 7305676355290286866468) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 95667175669776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 8265042160611307880494) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 8559955857719852957704) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 107763280150566) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7748515319844572790844) (lf 7158066364012550996100)) (node (lf 1368227) (lf 837753099212242968) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 113255335444556) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 6789149493632830849036) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 3440993) (lf 9003002015344788996178) (lf 9597722763)) (node (lf 837769598262853778) (lf 1008916274136809500) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116066455) (lf 990868890211549196) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 6936777493816350752788) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 524323) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 13422461000) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1098987173548294214) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 8117396144929766834212) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 9150404794865009737744) (lf 3959660571) (lf 3959660571)) (node (lf 1026930679425286276) (lf 963870381587398710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 7305676339897124077576) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 8707854098070271393852) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 927825091759816728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932169) (lf 1117012562409111628) (lf 16174932169) (lf 16174932169)) (node (lf 70926084186217) (lf 7231970430594467725324) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143932933) (lf 3244397) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094107669) (lf 136347495596060) (lf 4094107669) (lf 4094107669)) (node (lf 121510733439131) (lf 882810541331480612) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880279) (lf 7453367392674450538516) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704491029) (lf 16644333688) (lf 5704491029) (lf 5704491029)) (node (lf 35738222026781) (lf 117661569302606) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 15570108511) (lf 942115) (lf 942115)) (node (lf 139104127525053) (lf 9002893903664964468772) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 1116971880478769168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 981886979388637242) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860028488) (lf 8560136001704948105224) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293453) (lf 107764085456946) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 9002956971651933814852) (lf 11208351879)) (node (lf 1400875) (lf 12482723868) (lf 1400875) (lf 1400875)) (node (lf 50033483997203) (lf 8855446079352376918102) (lf 50033483997203) (lf 50033483997203)) (node (lf 17248952557) (lf 111060070252556) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3506553) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 136351119769646) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 945860937054306354) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 9002956945263654748180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893331) (lf 6420151563962208682000) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 138553498501216) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 8707854084876131860516) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 963853888912588824) (lf 1319063) (lf 1319063)) (node (lf 13490495625) (lf 123151745450048) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 129751499767816) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 7453331383668640809016) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8117513249515194957880) (lf 1204357)) (node (lf 6509830161) (lf 7600842268271616311320) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 963880277192114248) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 6125057699778824273932) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731907717) (lf 3473751) (lf 120959835799626) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 109955995140124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1062954524547579912) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 7748371182666264117268) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187983) (lf 927825091357073432) (lf 1187983) (lf 1187983)) (node (lf 4362543129) (lf 13422362688) (lf 4362543129) (lf 4362543129)) (node (lf 15034196186) (lf 13154902084) (lf 15034196186) (lf 15034196186)) (node (lf 16980598971) (lf 6936777502612443775012) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462601) (lf 9664299024) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 8043618185729653817398) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 6789140484234552836104) (lf 16443547813) (lf 16443547813)) (node (lf 8658034753) (lf 8707755006783841157158) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 8707746011679214305340) (lf 2483101701)) (node (lf 1315106069256880132) (lf 83568521379864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 1135020364117164108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 6936777489418304241676) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3539297) (lf 134155183489116) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 117653516156956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 860277698713649172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 138555110105316) (lf 97866467393556) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 131954818023496) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 990902975072010314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 7305757420083579682852) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 927820693310537744) (lf 12550627475) (lf 12550627475)) (node (lf 56630151028807) (lf 1008906378532257846) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 6936777487219280986120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 127554758180906) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 108864805060676) (lf 13221666949)) (node (lf 1368201) (lf 981868287690965016) (lf 1368201) (lf 1368201)) (node (lf 16175079625) (lf 1135043453861691468) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200723052) (lf 8560136003903971360780) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852204053) (lf 1117012562409111580) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855819) (lf 1098983323445657636) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 8560172037099036901396) (lf 16577650871) (lf 16577650871))) (node (node (lf 10201768082) (lf 109956263641155) (lf 10201768082) (lf 10201768082)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 16376127604) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 8707755005684329529380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270363) (lf 1008885487811330064) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 109956800512064) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 107761266884616) (lf 15638257865) (lf 15638257865)) (node (lf 3440913) (lf 9002902918560800620594) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 134153572876356) (lf 13356032135)) (node (lf 102816082649227) (lf 13825064988) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 630578720997998600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105585) (lf 115458116829196) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 3391869) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 12214435894) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 1062954527366152242) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315284712) (lf 134150351650836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 684626313297985552) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 819750793988456494) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 8559919828922833928200) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 9003074047650059616292) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1116976278524887064) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1117012562409111616) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8707908112678497615880) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 8707709980683172020280) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 134152767569976) (lf 1204359)) (node (lf 15100813457) (lf 819738699360550936) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688525) (lf 1117002666804412488) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 6936714439023520940044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13490069641) (lf 3473755) (lf 8560280153176907939914) (lf 13490069641)) (node (lf 16107552912) (lf 119852807749660) (lf 16107552912) (lf 16107552912)) (node (lf 12544308438262509764628) (lf 860277698176778252) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566579) (lf 9002749779680795328532) (lf 8389566579) (lf 8389566579))) (node (node (lf 10805715085) (lf 1597468) (lf 10805715085) (lf 10805715085)) (node (lf 12416639129) (lf 14362001472) (lf 12416639129) (lf 12416639129)) (node (lf 16913268957) (lf 1044942872669577284) (lf 16913268957) (lf 16913268957)) (node (lf 16846250171) (lf 97867541135396) (lf 16846250171) (lf 16846250171))) (node (node (lf 6789122479188201341064) (lf 119856431841296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926090784102505085681668) (lf 100061195796534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 90169080578056) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 127554489745446) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 111063291478076) (lf 4630618117)) (node (lf 56628003266567) (lf 1116976278525181976) (lf 56628003266567) (lf 56628003266567)) (node (lf 13893197967) (lf 131948912214092) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 7231952416195958210572) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3309923) (lf 8707908158857985982556) (lf 13624500363)) (node (lf 7852204083) (lf 113255335444508) (lf 7852204083) (lf 7852204083)) (node (lf 67626206978123) (lf 945860935041040404) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1335380) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 688204) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 14093639762) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719069) (lf 9002857874867945439268) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 1008885487811166224) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 9298276005921082507318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 9002812823478508863496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 8117396152626348228658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3424585) (lf 9002902928456405270596) (lf 1543577607)) (node (lf 1351817) (lf 8265123213309972791320) (lf 1351817) (lf 1351817)) (node (lf 123159128375440) (lf 8265105228598277226574) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175194349) (lf 107761535320076) (lf 16175194349) (lf 16175194349))) (node (node (lf 79174300680324) (lf 3506545) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852040213) (lf 100067235512366) (lf 7852040213) (lf 7852040213)) (node (lf 8191345281055680184474) (lf 860288695306485802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 8560181044298291658772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1237015) (lf 5637767203) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 16643981396) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1099005865245966440) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 8707773020082839044132) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 783709901133414424) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 5637767232) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 108860778528776) (lf 15638241481) (lf 15638241481)) (node (lf 3326229) (lf 127555295051826) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133315338247) (lf 3162451) (lf 8707908145663846449220) (lf 40133315338247)) (node (lf 1053937981793255562) (lf 15033171996) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 860285394489851912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896979) (lf 134149814779916) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 3539325) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 12348547128) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 9003056024455457079316) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 8264825971336519286800) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 95663149285422) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693605) (lf 6124985639985762959368) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 6936804525309719674918) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 109961363914776) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 1135039055815114816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 6272559594774731063308) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 107764488110136) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 9003056044246666379320) (lf 1335435)) (node (lf 319523) (lf 8264961083723387158552) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 8265123239698251857992) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817700) (lf 8117306059743079727116) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885787659) (lf 3277149) (lf 120960372670546) (lf 2885787659)) (node (lf 3959840787) (lf 138546787123228) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248573974) (lf 1004413776973873164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566549) (lf 8707610881700160389140) (lf 8389566549) (lf 8389566549))) (node (node (lf 1319057) (lf 11678277678) (lf 1319057) (lf 1319057)) (node (lf 136351858475160) (lf 16643981376) (lf 136351858475160) (lf 136351858475160)) (node (lf 778319) (lf 13289119814) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 6936804524210208047140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828750302635278472) (lf 138548129792016) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125907571875973) (lf 1135007169977516086) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 9002749773083725561864) (lf 16577798375) (lf 16577798375)) (node (lf 17249018081) (lf 6936777505910978658346) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 120958896275516) (lf 9463472261)) (node (lf 12282355879) (lf 9150485864056349065240) (lf 12282355879) (lf 12282355879)) (node (lf 131405532717255) (lf 1008923970718318668) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 8117396131735627300876) (lf 16040714415) (lf 16040714415))) (node (node (lf 42332338626571) (lf 3309929) (lf 42332338626571) (lf 42332338626571)) (node (lf 3422855189) (lf 1117005965339246620) (lf 3422855189) (lf 3422855189)) (node (lf 104576584825608357357961242) (lf 1044940126843371540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 7231970434992514236436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946329107) (lf 15033720928) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150619963546) (lf 16107044940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 14764728412) (lf 876647) (lf 876647)) (node (lf 141304224522429) (lf 107763145932836) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 900799095412162576) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 900822185693216826) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 8707691939896383438856) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 103366038880306) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9002920942854914785348) (lf 9597689991)) (node (lf 1908921) (lf 9150666008041444212760) (lf 1908921) (lf 1908921)) (node (lf 131956429357200) (lf 1008923970718318676) (lf 131956429357200) (lf 131956429357200)) (node (lf 1974511) (lf 9002893890470824935436) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 3375481) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 113261375242286) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 860288695843356722) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259417144) (lf 8707773011286746021908) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 123158389325908) (lf 5838675991) (lf 5838675991)) (node (lf 16912982202) (lf 131956025983066) (lf 16912982202) (lf 16912982202)) (node (lf 1925315) (lf 6567671468958578475016) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 127554355527716) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 900803493189877784) (lf 778263) (lf 778263)) (node (lf 110514274869385) (lf 138546787221568) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 8707773004689676255240) (lf 16712016073) (lf 16712016073)) (node (lf 3490073) (lf 8707854092572713254962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 115462009143366) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 95661806960668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 891817738707189768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 9003056020057410568204) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 3473791) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 12482773050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 990896933730746424) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615723) (lf 7305658340891777351716) (lf 8389615723) (lf 8389615723))) (node (node (lf 84626873552489231146975240) (lf 79169132396560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 581699) (lf 1080959575597252654) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 6936642379230459625480) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 7231970444888118886438) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 963880277192048712) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 9002893914660080746552) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8707773031077955321912) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 138548666662936) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 1135017065582264392) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408036) (lf 8559955859918876213260) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731907719) (lf 3359063) (lf 8707908146763358076998) (lf 9731907719)) (node (lf 11745419407) (lf 100061195714588) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 9127583752) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 13087408144) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (node (lf 105180088500219139439820828) (lf 990895278490615868) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599027) (lf 7453250307880231714852) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 100065222246416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663171) (lf 8265069182209072152622) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 8560172046994641551398) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3359035) (lf 107764756545596) (lf 1089541)) (node (lf 1400995) (lf 900803493190172696) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 963883575726948428) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 6936723446222775697420) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3473761) (lf 8707908153360427843666) (lf 10403029131)) (node (lf 1089973376620322978) (lf 1135017065582231580) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951430) (lf 1062926485121916940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138555110105330) (lf 7231925398996240449556) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10134659219) (lf 1335360) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 117661166649416) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 13557555274) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 8707691955289546227748) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 837748699823554576) (lf 6107144219) (lf 6107144219)) (node (lf 125357547602052) (lf 1008906378532192310) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 93467615510536) (lf 16577781959) (lf 16577781959)) (node (lf 3195139) (lf 107763548586026) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 9003002003250161090620) (lf 11074117765)) (node (lf 1368229) (lf 8265069170114444247064) (lf 1368229) (lf 1368229)) (node (lf 13893181585) (lf 1117015860944044108) (lf 13893181585) (lf 13893181585)) (node (lf 13577380161132323242088) (lf 7453331359479384997900) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000833945388945089052676) (lf 3309933) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852236857) (lf 981902372551442460) (lf 7852236857) (lf 7852236857)) (node (lf 138003542139083) (lf 12819136548) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 16912769148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723839311931) (lf 123159127523406) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 15839256684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 7453376408669798318116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 927820693713305616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1008908577555513402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 8707709954294892953608) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 8117450195821876772914) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 120959433146436) (lf 13355835527)) (node (lf 58827831894059) (lf 524316) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 9150593986731289870426) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974509) (lf 8117477196528920117260) (lf 1974509) (lf 1974509))) (node (node (lf 9731956875) (lf 3539321) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 138550143057966) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294605) (lf 12819251250) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956283625) (lf 120956211920916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 6715299469142098378768) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 136355548954736) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 9003001990056021557284) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 981868287690506264) (lf 1319055) (lf 1319055)) (node (lf 128106595131529) (lf 136347495596096) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266891) (lf 134149546344456) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 103366441533496) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 120958627840056) (lf 1335429)) (node (lf 6510092321) (lf 8264925054926368129048) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 981894675970031688) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 6272631652368769122316) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10268778629) (lf 3539287) (lf 127556905664586) (lf 10268778629)) (node (lf 1433745) (lf 5100797980) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 1062924286098661384) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 286748) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 622656) (lf 8120705081) (lf 8120705081)) (node (lf 138553499295962) (lf 13154115652) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315739) (lf 7231925407792333471780) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 113259361976336) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042054213) (lf 900819985864589366) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 6936714436824497684488) (lf 15369543845) (lf 15369543845)) (node (lf 8657969249) (lf 9002920926362240368678) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 9002893916859104002108) (lf 4630585349)) (node (lf 125355399856260) (lf 981868287690801176) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920488879339913230) (lf 117653516222540) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 97865930522636) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3162467) (lf 129757942218856) (lf 13624270987)) (node (lf 4094107699) (lf 119852807847964) (lf 4094107699) (lf 4094107699)) (node (lf 9076798001593970114710) (lf 860280997248581652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8560090972305744085012) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1335372) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393243) (lf 136352864600136) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 1062960569982378058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 103365099356196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111123) (lf 79170474868752) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 1116992771199762486) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 97865662087176) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 9003056036550084984874) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 8117459212916736180292) (lf 13221798021)) (node (lf 1908903) (lf 1008889885857841176) (lf 1908903) (lf 1908903)) (node (lf 15101141137) (lf 963883575726997582) (lf 15101141137) (lf 15101141137)) (node (lf 1657395039200723048) (lf 8707709956493916209164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474236461060) (lf 3441009) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4093943829) (lf 1080987063388209180) (lf 4093943829) (lf 4093943829)) (node (lf 120410684874907) (lf 12819152934) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 8707745989688981749780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83572884127876) (lf 109956800512035) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362575901) (lf 14630469716) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 16375513183) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 9002902910864219226148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270359) (lf 8043744265628499492880) (lf 270359) (lf 270359)) (node (lf 57729259987013) (lf 1008916274136809536) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 8117450172732132589576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 111062620389426) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 8560280149878373056580) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 688156) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 860268901815189512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 120955675049996) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 113261912113206) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1098983324385181746) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 8707854076080038838292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 7600743184681767469072) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 9150404811357684154414) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 8707493781512778776584) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 6936777503711955402790) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 95667712540696) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 1080987063388209216) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 9003056017858387312648) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 9002857885863061717048) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 8707854095871248138296) (lf 1335431)) (node (lf 123156108083344) (lf 7379517368183718068248) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928551710733) (lf 1135017065582329928) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 7231862344203410636812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13490135177) (lf 3490139) (lf 8707854105766852788298) (lf 13490135177)) (node (lf 1466419) (lf 123151745286172) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 860288693293219852) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 7231871355800711905300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187981) (lf 13086916636) (lf 1187981) (lf 1187981)) (node (lf 16711622839) (lf 14630469696) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 1062957271447494724) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 8117369123332002562084) (lf 16846119099) (lf 16846119099))) (node (node (lf 720660063086346376) (lf 123154966773776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 1008906378532094006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 8117306057544056471560) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 129753513033766) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 8707773033276978577468) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1134990677303099416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 136347495596108) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 7305739392490930634764) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 9003056064037875679324) (lf 7453250302387237781643)) (node (lf 4094058533) (lf 963883575726948380) (lf 4094058533) (lf 4094058533)) (node (lf 51133398212635) (lf 12819005460) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896983) (lf 101165002326036) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161436819) (lf 14362632278) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 14362001484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1062964968028889170) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719037) (lf 7305793448880598712356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 981886983751221386) (lf 1080943082922835984) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768159698950) (lf 102260219052090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 6936804508817045258248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 8560118010396182773810) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 111063828348996) (lf 2617319431)) (node (lf 1908901) (lf 8855446045267516456984) (lf 1908901) (lf 1908901)) (node (lf 131955221397648) (lf 9298122896727891165262) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194349) (lf 8117450174931155845132) (lf 16175194349) (lf 16175194349))) (node (node (lf 9664831626) (lf 3539313) (lf 9664831626) (lf 9664831626)) (node (lf 11363716799950966112276) (lf 11677466670) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029675162) (lf 12819185706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 9002902902068126203924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910035) (lf 13086916684) (lf 1677910035) (lf 1677910035)) (node (lf 1548474) (lf 16912449620) (lf 1548474) (lf 1548474)) (node (lf 1892547) (lf 1099008064269221996) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 115459727441956) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 819738698689249304) (lf 221199) (lf 221199)) (node (lf 1477237857281687620) (lf 119852807848000) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905372803273) (lf 8707754990291166740488) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375385) (lf 129754318340146) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3195219) (lf 9003056050843736145988) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 16107044892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 860288693024784392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332435) (lf 8560280119092047478796) (lf 8255332435) (lf 8255332435))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057741) (lf 12819300408) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410180968632) (lf 6272640672762163413028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7896026202252887867526) (lf 8855121781696298680336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705568800) (lf 963865983540789294) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 6272559592575707807752) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 7231952430489609371686) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 10201169944) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 1135043453861691456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 6567707499954620760076) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 8117450199120411656248) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 9003074058645175894072) (lf 1597579)) (node (lf 352291) (lf 8855256894083166552088) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 9150593976835685220424) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554573168868) (lf 8560027917512914272268) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033271307) (lf 3318163) (lf 127557442535506) (lf 5033271307)) (node (lf 7718002739) (lf 109956263641116) (lf 7718002739) (lf 7718002739)) (node (lf 135804116164807) (lf 12818939916) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 93468420816916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 16912449600) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 13288333382) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 7231952429390097743908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302635262088) (lf 783705504295010320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125357748953282) (lf 900819986133090358) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257863) (lf 6936723444023752441864) (lf 15638257863) (lf 15638257863)) (node (lf 17248952545) (lf 97867943788586) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 127555966140476) (lf 10000343173)) (node (lf 11745419399) (lf 83568521478168) (lf 11745419399) (lf 11745419399)) (node (lf 131405532717199) (lf 1117010363385823308) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 8560117989505461846028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143932939) (lf 3342697) (lf 42333143932939) (lf 42333143932939)) (node (lf 7852154917) (lf 119852807913500) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825608357357895706) (lf 1062930883168428052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 103364025614356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946361877) (lf 15033983072) (lf 1946361877) (lf 1946361877)) (node (lf 9224227823600260169882) (lf 16643981388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 14967079004) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 8117450188125295378468) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 8265042144118633463824) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 927843783054819386) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 7231970428395444469768) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178765) (lf 8117414167024857743410) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 115461874925636) (lf 10134560903)) (node (lf 1908873) (lf 9298239960631389061144) (lf 1908873) (lf 1908873)) (node (lf 1728595) (lf 1008926169741606996) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 108861046964236) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 11677630510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 860290894866645042) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710125199416) (lf 9002920916466635718676) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3691175955) (lf 138551552344148) (lf 3691175955) (lf 3691175955)) (node (lf 2064573) (lf 136354072559706) (lf 2064573) (lf 2064573)) (node (lf 1925283) (lf 6789032397843495747592) (lf 1925283) (lf 1925283)) (node (lf 1007711) (lf 129753378816036) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 83567984214040) (lf 778255) (lf 778255)) (node (lf 15638012103) (lf 113255335444544) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 115457848393736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375389) (lf 9003001997752602951730) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 120959567364166) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 95662612267036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 891787499385962504) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 9003074034455920082956) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 1044940129259290680) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615707) (lf 91270471270436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330320810210796666888) (lf 79170474573840) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 1116988373153087534) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 103365233573926) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 119856968712216) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 981894675969966152) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 7305577262904345001996) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 108863999754296) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 9002920936257845018680) (lf 1106053)) (node (lf 6509830169) (lf 6715398552731947221016) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 927851480038883400) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429734148749317144652) (lf 8707529812508821061644) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268778631) (lf 3408215) (lf 9003056051943247773766) (lf 10268778631)) (node (lf 16040452263) (lf 102260219002908) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 990896930509520904) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 7305649324896429572116) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 10939990040) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 1044940129527726140) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 8560054952304818077732) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 9664200720) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 837769591349788726) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 9002677715489687502856) (lf 15906676901) (lf 15906676901)) (node (lf 8658034801) (lf 9002893904764476096550) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8117450201319434911804) (lf 872488965)) (node (lf 1466531) (lf 83567984508952) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 981897974504865868) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 91268860657676) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3490145) (lf 127558113624156) (lf 11476770955)) (node (lf 1089971177395601554) (lf 113254932774940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 999917328870719638) (lf 1062972117002059788) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136355885498596) (lf 7305712375291212873748) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10403094675) (lf 548928) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 119860189937736) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337444088922204) (lf 13556768842) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067245789) (lf 9002839860469435924516) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 837748701165731856) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 1116992771199696950) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8560054936911655288840) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 8560172049193664806954) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 9003056046445689634876) (lf 13221601413)) (node (lf 12416508069) (lf 8855364980474223640600) (lf 12416508069) (lf 12416508069)) (node (lf 16175079631) (lf 1135030259721961548) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 103363488743436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797105876965343236) (lf 3342701) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825508373) (lf 1008923970718318620) (lf 3825508373) (lf 3825508373)) (node (lf 121510733373595) (lf 11006631972) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 107762072190996) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 16913031292) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124061) (lf 131955220676686) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 15838576735) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131196) (lf 108862657576996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 7896134284241535614992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 9002857859474782650376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375377) (lf 9002893911361545863218) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 127556503011396) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 13422362652) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026183699) (lf 9150666047623862812768) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952553) (lf 8707773006888699510796) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 12214337590) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 990896933328093234) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283577) (lf 127553281785876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282175639) (lf 6862873421732043227152) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 138554572243056) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 8707908128071660404772) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1008889885857382424) (lf 1564833) (lf 1564833)) (node (lf 15638012041) (lf 1135024762163740736) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 8707854069482969071624) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 8117414170323392626744) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 127555697705016) (lf 1597573)) (node (lf 10805780625) (lf 9150368770466037219352) (lf 10805780625) (lf 10805780625)) (node (lf 42336231399437) (lf 1008916274136907848) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 6567779557548658819084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 3359067) (lf 129755928952906) (lf 13490004101)) (node (lf 1974447) (lf 113254932676636) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 1098983321566609416) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 8560027921910960783380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940489) (lf 1335324) (lf 9731940489) (lf 9731940489)) (node (lf 8120639513) (lf 13825065024) (lf 8120639513) (lf 8120639513)) (node (lf 138553499295962) (lf 990899676537126980) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315707) (lf 7305712384087305895972) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 9664364560) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734143692805) (lf 100060658925622) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074085041038983332) (lf 7231862342004387381256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657969217) (lf 115459861659686) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 108864268189756) (lf 1409392645)) (node (lf 1368103) (lf 1008889885857677336) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 119852807913548) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 8117369110137863028748) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3195235) (lf 134155988795496) (lf 11476885643)) (node (lf 3825623077) (lf 123151745384476) (lf 3825623077) (lf 3825623077)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 8121147507) (lf 9002812830075578630164) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161207443) (lf 1597516) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 138551887888456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922144) (lf 1062972121162809418) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067049149) (lf 8117414159328276348964) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 963849490866372624) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 9150593966940080570422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 8117369107938839773192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 6936804531906789441586) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 8560181070686570725444) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 1080947480969510936) (lf 15637733513) (lf 15637733513)) (node (lf 16174882961) (lf 1008919572671791182) (lf 16174882961) (lf 16174882961)) (node (lf 1657395039200706664) (lf 7305793435686459179020) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 79174300680324) (lf 3457393) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852236837) (lf 1135030259721961500) (lf 7852236837) (lf 7852236837)) (node (lf 138003407855771) (lf 11140849702) (lf 138003407855771) (lf 138003407855771)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929))) (node (node (lf 10000416900) (lf 109964249694280) (lf 10000416900) (lf 10000416900)) (node (lf 8389140541) (lf 15033172052) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 9445872510601273245884) (lf 111061680865316) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270351) (lf 8265123208911926280208) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 1117002666804314176) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 8707745983091911983112) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490065) (lf 115460666966066) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3490127) (lf 8707854102468317904964) (lf 1122313)) (node (lf 837765199679471754) (lf 14362001436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 860277697908342792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 127552744914956) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 12214501430) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555767885) (lf 882810542673657912) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058410315284664) (lf 9003001981259928535060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 684626313834856464) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 837765192497971246) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 9002641686692668473352) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 97867675353126) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 100065759117336) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 1117015860944044096) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 7453367412465659838520) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 9003002001051137835064) (lf 1597575)) (node (lf 1335331) (lf 819738700165857304) (lf 1335331) (lf 1335331)) (node (lf 59929625468997) (lf 8043744296414825070664) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957302051044) (lf 7453223273088327909388) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379382255801213173892) (lf 3539291) (lf 8707908148962381332554) (lf 7379382255801213173892)) (node (lf 3959873587) (lf 131948912050204) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 882782499154460684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389599349) (lf 91269397528596) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715081) (lf 123151745048604) (lf 10805715081) (lf 10805715081)) (node (lf 136901614297241) (lf 15033172032) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 1062972120760156228) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 8560090981101837107236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635278484) (lf 131951059927056) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681115941660810297348) (lf 1080963973643763766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 134151559610406) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 115461338054716) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 900803493458673688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 138546787287116) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 7453313345080875483148) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3178857) (lf 9003074085033454960744) (lf 1155085)) (node (lf 4094058517) (lf 981897974504865820) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357961290) (lf 9932890132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986896951) (lf 8117396136133673811988) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 14631067738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 14630469708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1098993770618060882) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 7453367401470543560740) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521677) (lf 1116971880478670864) (lf 51129505521677) (lf 51129505521677)) (node (lf 118211393167559) (lf 1080966172667019322) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 7231952413996934955016) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211529) (lf 9002839868166017318962) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3539273) (lf 8117477227315245695044) (lf 4764803079)) (node (lf 15637880997) (lf 9150593950447406153752) (lf 15637880997) (lf 15637880997)) (node (lf 131956429406352) (lf 8265123242996786741326) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 8560172032700990390284) (lf 16175194345) (lf 16175194345))) (node (node (lf 9463480452) (lf 3539315) (lf 9463480452) (lf 9463480452)) (node (lf 11363716799950965997588) (lf 109962840309806) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9224371956933029609626) (lf 11409285162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515448) (lf 111060607123476) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 123156241842252) (lf 1677910023) (lf 1677910023)) (node (lf 16912982202) (lf 123159664394326) (lf 16912982202) (lf 16912982202)) (node (lf 1892515) (lf 5460866824533992112136) (lf 1892515) (lf 1892515)) (node (lf 1056863) (lf 9002956954059747770404) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 837753097467166744) (lf 778267) (lf 778267)) (node (lf 1477220814650114056) (lf 123151745384512) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712081641) (lf 9002902895471056437256) (lf 16712081641) (lf 16712081641)) (node (lf 3424537) (lf 134152364916786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338245) (lf 3227987) (lf 9003074065242245660740) (lf 40133315338245)) (node (lf 8633913991695749628042) (lf 16643981340) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 860290892048072712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 8707854071681992327180) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555702301) (lf 12348809272) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056315) (lf 6936723459416915230756) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 9150269686876188377104) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 981880382318706734) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 6567707497755597504520) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 101166210285606) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 113259898847256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 927851479636213832) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 8560172056890246201400) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 7305793462074738245692) (lf 1335443)) (node (lf 417827) (lf 9150404799263056248856) (lf 417827) (lf 417827)) (node (lf 12249124504285601153092) (lf 9298167929425630068808) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3375457) (lf 129756465823826) (lf 2885902347)) (node (lf 102816619585683) (lf 109956800512028) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 9396019212) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 8560054943508725055508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 12215148598) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 13422395464) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1044943972181205062) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 7305739405685070168100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 819734301314039824) (lf 1269787) (lf 1269787)) (node (lf 109964384813188) (lf 900819986669961270) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831)) (node (lf 1157563659344281824) (lf 6936804527508742930474) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 129754989428796) (lf 11074084997)) (node (lf 12282290311) (lf 1008889885857775640) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092016033906830) (lf 1135024762163740748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 8707691942095406694412) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 3178861) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852154901) (lf 123151745450012) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439179) (lf 860285396368900132) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130775) (lf 9002857866071852417044) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 16912449612) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 15570108479) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 8560172045895129923620) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569869) (lf 79170474967056) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 963872580610654266) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 7305757404690416893960) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195149) (lf 8560136024794692288562) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 8117513256112264724548) (lf 11208302727)) (node (lf 15637880969) (lf 11677319196) (lf 15637880969) (lf 15637880969)) (node (lf 50033618231379) (lf 1135030259721961556) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 8117459182130410602508) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 117659421818926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 882810542271004722) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554793) (lf 115458653700116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 684626310076760080) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 6936606350433440595976) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 134151425392676) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 927825091356753944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 117653516222528) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 9003056040948131495986) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143286557491204) (lf 3424597) (lf 127556637229126) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 1008901980485435420) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045651) (lf 909832137216704520) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 6567779561946705330196) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 1335363) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543159) (lf 12482871354) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 882810542942093372) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 8707610890496253411364) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598996) (lf 1008885487810871312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 680003) (lf 900815588086579246) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 7305577260705321746440) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 8707709970787567370278) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 123155503644696) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 1008916274136842312) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 7453151215494289850380) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162407) (lf 8707755016679445807160) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p34238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c0308ffd0b26017c7bb87f50f461ffc028821b046e09e4139514b8aca160c2c5858920223c847f98379007245748af91650fee1fec8a587a70f6214ec45c8845072a17fc2de51658b163c842c48ff322c700e48b0c5652191457e8ae858b1e4216247f980390432160c80885650a9a151c1e583cd07a63ff46dc8061078a10bc80085e1229608aa8aec58b1e4216247f9803906f2160c808856522ae45741ca83ab87960eaa8aec58b1e4216247f980390aca456e42287b122b31fec8645157881a106c8a8d001015238e28a5c7fb0f6221143fa87a31092162c79085891fe600e41bc857d201e15942a6854922963ad48a88395081a106c8008e39008603440878db922ab10148a9c423085e3ff42c98057076145462c48ff30afa403c2a7854d0a8e33d467c83cb079a0f4c7fe8db900c20f1401e8437004644140c68117012d452e3fd87b1108a1fd43d188590b163c842c48ff300720de42be900f0aca15342a3914b200210341ca83cb079a0f4c7fe8db900c20f1421183f5013a38e48a7c03b229b043c068514b8b123fcc2a68549229a452c203514d8b163c842c48ff300720de42be900f0aca15342a3839707960f341e98ffd1b7210bc03083c4a29712142459149a01a12fc80451479e4217f40189013043215942a7854b06f20e2420d858f228e0b4c7d88eb5059e04a41548fe5063a0c8c7d0809b0bc609a440487a3107a22fc1cc869b0c15451e2c0857d228b3c848a1c2bd202544fe2d685fd043e159434686710b1e151489ac595226309147bb51238d9605cc17b46938a9e152c19182a887570eac8009135108a1ec43fd856522610eae89183790aca151c04c801d002244fc41e88410f461ea442c88ad1186450c80785810af615f47909011202608642f0860b07ea1a4c2118545078a0eac7fe5143a24644fc41e87a310b20de42a38099003a00440048cf519f20f341e98ffd1b720f141e3842301da0fd42f385e11f42404405785870b063c848098119012e05a40fb82d3031a3ad2891ccf519f200cc01b802d1c723ad46dc80a5224544fe1bc85650a8e026400e8011227e404c2c1857d0b1640448078f210bc20f347fe83c508460fd48a0c8590f461fd4864513f86f2447475a913d803200240a7513586f215942a5801d003202a471c8033073244d47fe83cd201e15f480984890906403489dd009227312fc23c51358a8e0074008912ea26708742a380990b1a16042c585871fe6403c809901106f2178c89a8e390152400489c8395107a1e8c42c83f707ea12bc2119132a27302a480080a506f2026400e801119ea33e41e683d31ffa36e41e2912308463ad41fa911d226f2164473883ca26b1604807858d1fe6151c00e8011163e0f347fe83c5085e00242c68ff306f2162c809821d0032400489a911d029e3ad289ac8450f621fec41e87a310b202642f383f707ea12bc2119133224a3c82899c547002200741e28ffd0a9620f43d188ad003216042c5900f2026164c2a2866f225944c60548e39006602cc7d0821d0a8e0074008822b1e42160480783cd1ffa44be21783c4a25b11e4804512b803a00241cf512990b2239c3fa512784a63c82892c033043a15e4115512380220024051810f223e025a890c379223a3ad400c800919ea33e41ca8033005a38e46dc80a30292447e0c6818703ed44762ba8037091e0e6288dc6cb02e612a288cc85911ce1ef288bc6df0dca1dea88ac0470741444e3ed88a911c5054638484d482970544005814aa21f029c067460d870a443a304c60d0a721822888d111031e051a888d10503ee06240a3510f8bf202cc202510d8e260cda885c0a704fe09ca884c14700324414883c111019d4416093812503ed43e625186cca00743e43ff474f8a4618ec21f474d8e9a1d8c3a74807844e400a3d9c7b3100d440e402884f913a213a871d0e31011440647b88caa1ff239c42c50fd8f46212287dc84921f3239c45b4f058bc6178478250f791ce202287ac5850749216e425885a90f305a40fb47ad8f5a21e2879c593076143c63d388b890971e9c42550ef87020e7a876c58d21a943ae1c083a2a1d30e041d250e78c16439642c90e391ce22fa870c7810c9920064748800a1bf15fc1c083e1074143761c085890749436e094814e90c31ec4430480b900223a440550d991ce1ffa86bc8d910194356110822ca1a71a6424950d1914a433e46887cc973305b40b880228c3b18742a48618946705bc0b58022943f05940b180228d57036c081437386be0dca045c129054d0216042808b00451a96355854b0d49284e50f8a33061e0c0c5094a33943e2e641808a32943f0c3417f830b143d43367f9847d2011400e0948681054d3fbe7f78ff5081e400a7f7c41308323fba821c16703354016821900508363fba821c415081e3fe2810c41b204139267248e4d0832410a724c41b082e3922865c3cd07a6374a864c2190455431e11185530542090a862d0c7218a432479982af1f81431e86382c5055a0b0478c50c985660b2478550c5a18a431e86382b9059e3c22863cf27056a3eda862cf1b1f5e0af47f6406380c6019c0fb50c38626059c0cc50c1808e0e9285fc043029d42f685e90bf004e00ac6f750bfa17a35c40188d56a17b00a401780351ab142ee85d8e71083242a285dc41b082e39b285cc20d06e1) (ReplayFast.packedGroup 6 0x2146dc87ff1e421a4c2b2822b0b0a404486487f90f52230c3fa87a310b220241d590010bc208641be914b202615341c88fa10142099c13c87a70e321c6c806839f1c7210541fb84af0a210e7e023839f0a26113406c47a78bc21814305863f082a38e408a82928c3304540694391810a36e43ff8f210d2615941158585202243243fc87a911861fd43d18859075640042f0837d2296404c2a78549221638e404e841507220fdc305900d095e1c64288422b810a1ffc790914b2026153c2a58ff30c3208ac16982cf057a3ad47f28fb102520aa4153832302e63e848928e3900862122115c619010a36e47f983d322961a4c1d5900106fa404c2b287fb0f6221141ca8397081e123c24187a71c723ad4804806b008608ac24f88498292066c10780d88c3316b43ff914b0b1e15342a387a700d60f1c1e4843508861ffc790914b2026153c2a5854919ea33e416982cf057a186475a8fe51f621cb439c8129054e0bb43bd47a7810a36e47f983d30d260eac800837d2296404c2b28ffd0b26015c89787a3109203dc03e87b70f721e9c3d8883f117622e2897c83d116e22e61cb86990b7d21260428db91ffa015c2d683e91fe60f4c3ff914b0b1e1a4c1d5900106fa212487984230cca11523ffc0851b7216347f983d30d260eac800837d0aca161c808840d072a21043d488c30bc222e43ff8602917315948a59013010a36e434983ab2002161c808858d1fe60f4c1be840d072a20f43d188ad107e1e9c45c9131043616548b9868f0b7d1bd6385877a8de31bd43b286f08fff44d42c39011010a36e42c68ff307a61a4c1d5900106fa15942068395107a1e8c45687ff2296404c2a7854b048a44bc7bb85af00aa08e48b982d90ce245c41538fb0a26b086c898512f8aca02146dc8693075640041be858d1fe60f4c2c39011081a0e5441f87a7117244d42df4693805a00ac8af8ff287570eac2a685490d260dec896cffd085e1012895c7950e891a4e1d580851b7215942a685490d263fcc2c68f21080a43243fa87a31092454c21783d11ff9448688487f88fab221447b87d48d27452c80983ab010a36e41e9853d107a1e8c424854d0a92455229ec5650a9a15241cb84890906452420343ab810a36e48a590130aca00640548e39004e0eac7f9837907a614f43498397225a44ec806453d810a36e40548e39004e159442287b10ff614f4808858721923c8229ec83d0f4622b440483ab1fe60de40598fa1043a026400c914b2026178c8a8913f1f610eae0428db9015238e401380b31f42087400c80112296404c2b2854d0a8e16342c28f212022178c86487f50ff21e8c3d488ad11860e4480683ab20120dfc33785450b263ff41ec912e875715342a5913887231c6c20e860a810b02141c8912b1fe50e461c8900d010a44b41c4912122cd0e468a59013072219bc8048085003215342a583ab200202a489d84bf1c7211ec01984952296404c3379009097e150429e85650a9a15242008423085e3ff41e68397075a44ce87e883c8757021400483ab226638e28b3d14b0b5a094c2c751518a9e152c8b343ab8712452c80983910ce23ec42a185410a7e14f40428099003216b42b2854f0a96103c1d591210d26163c41e87a3101245447d0916784d20c7415451518066459a896c419081645421c8d12d072240442c38f210b0a3fcc042914b202645a41678fe4a27715342a58483227545a68b48e390832403433291758e8618728b4c0092267043406c512d87224044890c5652296404c04285851fe60eac34988450f621fec2c38f2122d243221c8c0852296404c2b291751e4216347f9837922ae0eac349883d0f4622b41c89001016602a47d08e39043a178c01985450b2644cc1ef8ffc8d270de41ca80331c72029489043918bc202148ba8f210b1a3fcc8ab837901320064008914b2026159442c88ad07ea108c8968ffd0b260f342a283910d263f9438e860aa25b15342a383df07891a4e10e821f1f421a4c7d8439186f2026400c85650a9a152c45f88c30f461ea442c884107ee0e442578483225945d62fe8085229616b4114858f22570f8c895516d917e239c4564085a296404c042825322da3c828b9c37d0bc215128b8c66f0ce2402409a8fb0a2df1784303516d8a9e153416982bd1d6a3ec401e8129004508ae08e87fb0f6221143fa87a310e60de48a590130aca04a40958fb1201219c4241846d072e1254115516b86f244741cc8eb5090604ac80451658bc6181a115c54d0a8e0f2c1e683c71ff902162a7854d000e004c11591650b1a3fcc0198e39010a033a8b2c22b1e4200c48b28e38a2d3161c2c28f2100723fca8b3c565072a20f43d188ad0b0e40442a2915d0ce21c747d886931fc945761ca860b224f2104884c8d9118508ae8ae805f1eee08ac7f99109224d4596003914ca213017402d8013000e452c809854f0a9633d467c82d3059e0af475a8fe51f620aa419183251f4207dc892818d221238e2115c21b0aca16341158f20a2bf1634790515d802601440308ffd22be3fcc2c290110fea1e8c45688090ffe017c7bb821b0b260dec003914b202615942a7854b04720b648ae8fa10bc615143388fb105560c74134809b229a38e28afc7fb0f6221143fa87a31092164c1bd914b202615942a6854b079a0ecc1cb8495090611dc804515d8a92)) (q (ReplayFast.packedGroup 6 0x1e8647387a090e7239c439476191f61d8245ac8f90ec122ce47e8760916323d43b0467991ae19e22a2c8b10a8922be4578544915b22b42a247f3916a15123f8c8b30a89077e3f881de8fdf1fbc0ef47ed8fe6077a3f4c7ed03bd1ebe3f481de800b1ebc00247ab8f5600123d2c7a500091e863d08004a3af10bc20451d5809643a2190c361064112ee28b84ba892f146424b44998a32126224dc519093510a628d8428885b146c21643f386fa0fca1fbc37d07ed0fc61be83f088df0dfc237452b8a2a14aa293c5150a4d14a628a8528a38f08948e350f5870243d28e1c51f238546f610691bca35f0d9c8d743a387020e8a0a8c51f02a1465e28e9196a1830e0486043a587020e928b9c52122e546361b3918ca32b0e1c8ca51d3841614b23dbc7910f6d45ae2f3916aa2730e1489c4859870a21623d8c3610f6123a61c288e88b030dec2c043a187020e8288ac381222944361b3910c85170dac145443f8a4610fa137c22504dd09ce112827284e3089413844d18a3e13421cec381073910261c2840888070e142014401870a1002045c22701150bd61b482f485f30da417c42fb86d20bea239c38708e50cf61b3833c866f0d9c19b433586ce0cd2121c223048509d611282748547089c15142a7844e0a9a23dc38708f511d61c38474878f0e0c1e344ad8a4212b2255c521095512a629084a885e70da417942ab844e0aaa152c22705490aa611382a884ef089413b43c987060f221e2c38307890f061c183c087870e0c1e14405870a1012203c385080d11e61c38478894b148425244a78a42129a29ac51d0a69136628f84d889ab147c26a44d38a3e134a26bc51f09ad46fe1c191be85ef0c5c17b517f844a45fa88dc52122351e9e11387a6a2470da489150df808e437a8e8c04b21b9473e2be86a2a39b228c3ebc8df0fad1fae3f581dea39700dc1cb51c98aa61a8a411c8df1045471e14080ab04e54716108819aa38706c40a851c180be01ac1f451bf80d616a41e440ef81de03ac011439786f20e5a17bc3690d82059c17b51bd8a2a1e4429551bba376121c2418ec6a3773b7c247905c88ef0e1c23b51b983fe0d0c8dbc1a30385417e243905e81cb06c407281f6a36b080445581c30fcf20ec3f351b3841a467a8d8c1a90e06117c25d51af8e160cda8d6c26d066d14be28a852e874701041d151ab8c5a18ac2b151a986d2059c17951a79146237646f88dca34b145410084f30a5539a6206841b1cd1428e7779071090a428a8d1c7650ed61d1223bc68b08ed2c1e5838a76a0733afc81c8485205911de09a8476a3430fa421783c8a33f14543c8852b10120dca8cec1a508be12e2583cb1b06862c1a8cdc043221d466628e82110f2e14d219cc3670671465e1088534902320b440843a5809a0e928cac12b08f1464e7aa847d1e75168e2d385a30ef546462428dcaa31f0e1c0958476a31b1c2c19c518b9bbe12046ee47a98f2a1ea28c4c38708ed461e2c980570b7e440603f88bb91761ee644e87b890274404409518581b609f28c1c54504721ecc45a433b86ce0cea8c0c3670e160cea8bfc5f9016609d28bec77f0d2e1c82116c2210b1608b28bdc56b0b7d18e631c86350ac50e4e1bc8392a2f3087404d82689cef0fa421a83c89ccf399c83383d12095399e1e983cf20fd396671c81791c0139467288e591caa103473b4e599ca2399c2058e589ccf10447284e6588621022728ce671cca105c72851778ed61d8c379517382d212a2837c413081e41ba8b8c03322d145b60f081e9032945ae10e80a104d1459e1109166a2d315c41cc4845913a2112333c1e103d2066a32cc6670cb21dea8b3c0450459458e3a086a48fa7211c41687d2a2bf105c20c8d6c901b050c0e147cd8a32219c43688f711a21f1c4458101039a126a35bc20b0f1a1454313836501b60c7444f88a511ee23443f4881311ea1f34467915704fa0404081864b0c9a098c2ca80550136009c2f1856704d2203c406889d11b21ebc4588803000a151411c815d0d6e077c3b0819f0dee0cea8abc62706ca036c13d51558f0a0dc2296c5150f1a14b28a9d0f70fe91ba688e87930ef51b8e37186e90ef5454614580ad01e610128a5c0a104cd452659c860116c506760ce85770ae641da0cecf410ade3d0a0ccc19903c6067216ec36305b9451e115883e8f6f0d7c3db513f805a0e5289dc38300ca03cc1e451398152100a89ac8f7102544be45087df91da1f7a896c169033544968808866a23b1c1c3828562a217138c59b40d98be218f206ac0d500120362474c0a90809230e2fa84050802006c386856283ab075408048b9834a12f2453c6270c9921660548406909315ec2f68616901320dc3ffc8a9114d1ede10683748f631c0c0d483208f5318ac3bd43a180960e823d3c68b026a0a9a3d1c67b0ac61af435346938a8a45b430545818b2e01641d9453d841e066a1d5d0c9073f01f41c8c7f7045723a43db408584561fec3d88845010a403c2bf8ff30af640441cf840d2002455c042900f0afe3fcc2c0857d0af640448a38e390722453c6dc439f810a403c2bf8ff30b0215f42bd9011228e38e41bc8f210072404c2b2911d1d6a010c8b5814e87230214807857f1fe60de42c08f21007215f4809854d0a9214f41e7912c84570214807857f1fe616048b18f20810b16b404287ff04c2) (q (ReplayFast.packedGroup 6 0xdac149530f8b3a0f1a986c7690eea1bca985c119012d4c263b487750ddd0f961f2857f07454c1e33f9194a60b189c3255303869e236290fc78f0412487a92fc68924bd4c0606081fd03894bfe35886d2a4c3038c93052fd88363b1a97dc16903294b0610580dd258214ba97cc20725ef05fc3eb88a30a5d4bd60d9871509a94bce3cd86eea5e348041ba52ef83461bfc19052ed8d920bea975c79124e14ba61059282a5cf056c3588498904f209c45a52e58c4a192a84ac8cf0fc506f60de81bf1c0112b60b984aca0af1ac436b41339ca223ac82b841b212904be099812f03ed4b8e8478e71081e41a285dd0bb20c94b861f19298974705640ad8ba2a47b081c91e527d840a0d3c3c2830b06e1431e03c927c85d7431c17552df84760a2a958c16125614b76025814ca53b4a741ca52db8bde09ca8fdc20d23f5485e381921693470bfc4d152d98d021a9a96bc20922ae1e3c89a882f06e94b560d284e71019471e0f591c7067549ce458927283ab07f43e787e503a9452e06081fd22964b4e8688100a5a30f1c21f5279a4f2040291bc20b246e040a967c03b019d4b1696281ad05454b362c186a2a597015411c52c980f2060a962c7a7258a0a92963c5f704e94aa695481c2a58b1a2426a52c3807a025a960c42b257f21b445252bd852e1ec295dc29706414ae609482a2a56f05cc25552b582d212aa959c387070a134a958c6b905b94abe0098146a487490c43552ad8fda21c2955c06f02054aa63f2882aa54f08bc46f47e98fae1fa2952c0550b2a45c2951c16922b94a860d284baa53f43c4457522b84d20154002880e827704ec915529d8b7e4a6e878883ea1eb011c87a470f86ce1c3a94cc04121dd4a5e3eb883306e94a562d283c6a52715242ac86a6a5230a4430e528f8b0e4352946c8891145492e925842aa51715f43535289a4021eda943c373038a4a163f28836a507037408052818b161a9a93fc885113e14ba93ec159030549ee33f918e85d70bac1535279a19e1fba93bd125085549d64488868a4e7232c3255271841614ba937c5890d4d49b63b2876b0e9549ae30592698f8a231a933c7970e161d2a932c6c30ef5498e1f692618c5210aa387c70f0672497e342877aa4bb18a413d525b8092435292cc5bf24af43c43fb52558066032a929c7130675494638485070e95493e0f59180a49b068c1a181c4a41b0d44906524ba3ba0402924c0db0201467e1a8919ea48f17bc13848798a4221e2922c8c91061490e444849aa48301e408147bfa1e21efa8f3d1e70c9548fe1058079247b14bc8e68182a43b189c90e48c1a1e2230291dc04721dd48763c7921ca4731f5c3e55237a1a214ba91ad1350f8d48ce38183ed097948c6071842ca33f07fc27c919ea45f1c5426c522d827e05fa915c1a1038548a635c81610935489e31291f4a44b152c153522381b6487a910c04301a1487e1b9920102014876902921b91aa192a90cc88f0fb91f9e3f388f2a3b307148ec8100a42f06a425e5215853e0bca909c1e503e20652908c16705f107560ea81c4a41f16141ce520d8f0a0dca905c625085548262d483c6a40f4484305464f83661c5426b46498c9e1d54324520583fe480e3c78372a4031f3c41b51ff841a1e441b991fd906e1ffc29751fb8f220dca8fcc7ff102d47de404852aa3eb037421551f3a19e040a8f8c8cf0c9947be05480d6a3db1c2426b51eb8c4a0ea421648d5907223528f4c7a11079479e8f0852e8fb71f6c41b51e588be12ea8f1c52b23c31ffc46948978fa2225a8efd1690205477643387c6a3b718a413e51d9a19e1f8a8d8c7ad108546b60f8819aa343474c8ced0d10205461e40887f2a30b016c02e81f6a2e300143f848b383be22ca8b4c7d111a945761db84aaa2ab1bf445c515181ba040a8a5c78309f214aa89fc1350d160aa2879c0072173004c0a746b786ce1ada837c385234139961c28e6491fb0de48ae48fb87a2461a47cc38522a10eae01583aa91ef145c8ce40e58a3e039247ac517236123b61b591ac91d7105483748e7883645c23d4c7070f51237e1b2918491b30d7c8aa48d786f245a2468c379227d230e2f3914a9173145c45c48a986f643ca44ec38511850dd61af837484f70d9413d4269843a09a2133c21d04cd0fe61be83f8912b082435543ad86f60eb21d9c37b07650b7e1b182de8473086c11c4237843608da11ac21b046909f61b2827c87eb0df41fa483b86be42e21b8c35f06e10dbe1af836e86db0d7c1b6439586f20e521ccc379073111b61bf846c875f0dec1d743b186f60ec21dac37b076911a61bf846888d70dfc23544b98a2e12e225ec517097910ae28d842a896f145c25b47ed90761fb241cc83b1071206641d88188fa320ec3e841df9152077a440c8a911011f9645487e490cb22a4432486f915221ba42ac8a911291f3e45487ce905b22a442a47db91521f6a3fec82d0ff91f1641687c48f7720b43dd4005913a00123e1c89d0f85233e46888ce90db2344436481591a2205243fc8df10fd207646f881c9113237c444485391be214a464c8ed11d52246476889090fb23b443e482791da209a40dc8ed103522c647b88b08f5f23dc3d7488f91ee223a442c8f71109219e47b8866904b23dc412482191ee208244dc8c91135226646c889890bb236442e47c191b21f02456c8e71159) (ReplayFast.packedGroup 6 0x3e36012856521921fec3dc87f50a8e3e341e890911f5b4e248414f8d82420b1c10c8025000e0dfc7d6805500ae420c1e2842f200e09247c64fad9f5a1e8280dc41507e93eb65fc80bb00f922a61e888a89f333b9c8bc90ae99b30864012800b05760b34163938d1fbe411c80d82e105523e6419180551f5a3364864517985a63d6a8a9c5e32192454c8bc538d85760a9c7ef538b88360e52256c6cb09594e262a48547085e0f149c3c0110809439e04e85e1082a439c1fa5385806200ac6b0538390021fda9c0c67f26ff12fc8ca537d91ca1b5a943c1ff250d4dee08a80d4a6e7048c9b953798af24dde01c90c8a6eb456c1cc53738cee11ba9b8c73d26df160c354536d881a1784305536b8b0617b430d5369856a33929b0c5490d4d239641c88e4a6bb1e2c36b931b91ca20e41ba51218f160dd2639c54918e5324e09590be99233244890931b19254d6e2178454a6370d9c1b48619054544861b3836905460a94005854b21a932a686c82369923448406a8ca91aaa448406a82d319214c2e00c80d0a55f006400580d2a4970c241888b92a243355408a8c9105a632a6654911386ce0da49964d5586ce0da495c4a07860e0c445034cd18a9633426a9c6690bb934de117806f04c1348e00580132615186600580190c31346625883f69a2344843034cff87a232c2677c60719db346c4634ceb80fa22ec2de4ce98b2616f242dc85b07e90c7e18f880f901e1f0c9924ccd8cfe46224c2c3051309017e666824d00bd2e365c68309179d339e2ac8276999300b41cb914700f9017e666824500bd330e42787f0874b179c8c3916a80bf0e9402f8cc90ada15ac6614cc99a2215e4664405f874a017c6664ce38aa2184a445c86d111531fe2c18c7e99c3151c2a8861699bf056c82b8cdba22605fa668c5590c3531be25f847280bf31bc02f4cb180ae01fa63fc61318e715643514c6f98fe31bc6618cdf18e60ad415d82af1a3233fc6588cef0b061cfc6684cd981364d72645c177263531be6378cc499031cfc98f4c6f990231bc15a8d4b19164c7c6804cd186d20dac35486a50aa6090c18c8cbf800e4aba645c73f1a01321e39f86a898df31fc9ad8ced18de33a401c90c9079a160c3fd87f7108a43c41cb93130d9e1a9c352867f0e7a338c23e8ce680bf017c6628c8198fe0af4164824919b531ce66182bd19bd31c601d810f18d302a4068405f80be31a49ad8c6f18e231fc65f8ceb00724324665824b18e531fe1b3836906d60a94151855318f3004c1214c7186ce0da468c932d19bd31be1b3836919c24cb46914c6986ce0da46a9932d19d1017e02f8cc904920abc67e4b878136031a02fccd118de017c1258c7880bf017c1258c8a80bf2e1c63f8c8f00be178c638405f970e31fc02f866d0cee31a263fc24b18fd31ee87885bc98d300e49ad836906d6092c63d8c81079a43243fd8845072a105c20d8c8719b231a202fc03906f2017c10f8d36970f00e41bc805f043e10342f08b871a6f1fcc68dc7fd2191017e9ad836906d616442c9824300be31ea5c3c36706d20a7414c8b8698e3092c6384c6f99a2092c6374cd199a24d6c68d4cd199a2331266cc4bf015211e420380130aa2090a665c02d07a21fec42288d1083610346654cd19a1633641e88cd111a13366015859307a2015c1b58847107e1eec878807d0b7a03dc31f829299a300ac6a2841b081a4324665c59307a2015c3fa87fb0fee43f43dc90f1115201fc03e85bd04060374320924a991f0d9c1b583b38bf202cc13b43a5999a4d6c1b3836906d60e942a385650a92152c2c6857f0b12161412180510022004c02f82770556323c9b483cb19a2348c6a98ced1996355466c837b0b26087c01585e321921fd487e88ad076619dc24a91891a6d33461e5836706d20aac1b5827726d6338465f8ce919a233ac1bd8593043200ac2f190c90fea43f445683b30cde4d829b5c2bd19894da666683a506d60da42a3824326cf001c8774c8f991e31bc15e8c72a53f4a7c2df53658bc622b29b1c5e707e94d7e5208cb399662e9a65dc551080932ce182830917b132be121800721d10e961d28ccc87230e448644cad90961e92655c42301ee18fc22a4c6da1fa22a21d2d35b06ce0da41b583a521d20e740038009001600940258041008e090c2a885530b22172c13b8c9d0eea07cc255918906ce0da41558d1b06f64d7c65d8c6d195632b46578cb30ada015c10c809b02464d74864535f99aa0dec04d8c830796331402b836706d20aac10c935f21fa1e841d98121023e4d8624a918919c54d7e3fa90c9057615b4674535d800a1fea9adc36906d64d662d4806b04854d5e2ea86eaa6ab4a140e153538afe47529a8c09d0ff61f0c065534f885e18321d6c59307594d3625f8858a69701841e35349813a032a9a3c65f0c394d162c4934387c60e8a9a0c3670e820d6a99fc58921814cf65b5830914114cee1f0839ca67315fc1ce533786ce0da409a868b05554cd638c835a8c0b44243025321a642031a999cbf106122e5a998c66905254c761b3836b26394cbe1b3836b248d4cb634082a4a657161c8b3532986ce0d52993c04904594c9604d80ca863f0c7c991c5e322f14c863e087f8a63f0d9c1ab531d814e09ba98dc6cf06354c661e8859300ae0eca98bc58907454c5604a819aa6270f342c9917aa623)))) (q (q (ReplayFast.packedGroup 6 0xe529d0c56b2741500602391eea7ff026c2f18266a7fb12fc20353fb8092053a9fcd105029d4ade36592b6a7ef16642cd877aa7eb1acc16e53f38a564afc21651078032002c88353f180d20f0a9f7c5e90af6158a9f6c5a107894fae3bc87730a4205c425593e980ca07da7efcfdf1d560ad47464fdf859a0adc7894fcb8b2a08da76acfcb057a0aec76a4fcb9d4e0b4c7e54ef39de63f7c1698eac9de70af415d8ef280f70e4403d53e7a4be0aa29f2c52301d207da9f1c20502fd4f8611183830b5244729efc4e30a554f760ff8209040a257a561c9eb02822b0a9edc4f31dc94f669ec8143027a28aa9ecc9d902822a429ebcd9327ab36b415a8dc0a7a7117c2738ee0a7a30a5c16a53cf8c66158a9e6c0db25a6474a9e5c0dd0c4a10b29e4c0b1098e101a9e3c7670eda1d129e2c7930dd54f0e10081c2a49b07fc9264a57860e0c1452b53c18f12415a93fc789040e49fc97353bf879a472a9dec4e318714eee34086a2a773156430a50ed809a43b29dbc73f0c294ec624291868c0721048848602990f160c6434ca1a76232829dac7bb10a14ece2c186a6a76314742918665275f045422b5365843a159c9b252258252489492d53ad854e0cf29d5c30b02fe1f6c1b8529b8cca18728bdd29b22f54ea601388faa74f00640a353a580aa0eaa9d1c29304920a2a9d0c3d311a14e7e0c8814aa73b16542de539b8bde09d268dc56d1a354e663409370a72f08343c88375101246f2956cab109c631120dbd2ad0855031620c8033036e03ec06244b581ba48da259c4b5096622ca9c8c51d0a3e139c9c851e78f1a479a9cad1e10c954e4e13f8242a72313cc620538f806243229c6c12905511eae3d687aaa6eb114c1488450a413469c36d4877881a178443b87ad10ba210c1fb800111ad47c62c291d4a30f103c1cc4409816617e420451838252458634082a8a2b315e4864501b8a3a147c28540e18a3e148c20184010012152487440df81be03843d050078b16459a1abc32306ad3eb619183549f3300e49ba4f4b88320e620a6c12902993d1634086a89e57038c92e4f1184021f4e77d852a828b1f4c0a24f038f1e18941048f019dea0dd277fc78d23a63bee8f0864c904f1c0c41392bc9def1e3c1b74ef5a3e220d276ed2450e4139ee09584749c1f161c92d4e0b8a3e148c6fec5ed080137e638a81b3067537ce27a86d7234e14aa6d4c06b241136168d386d69af71e6437946f58f2a1bd26bcc31305f135de94d85bc9aeb016411b4d19813a104c68c4d739ae60af415f8d709ae735dc1698d8899b316741e24cab8ab209d24a9c7c322b1253638484d0917b17bc30b48a98ada432243dc6650c2d20462f6840487eb17e420343a5a4ae43221cdc047008201340258025001216242c2839b0afe000c1fa84871bca002401283f5074a121c73943a5801200941fa84871ebe002401283f5074a121c85843a5801200941fa84871022159443d802521921fe488487fb0f861fd487f90910bc2105423683a50fe521ee012856521921fd487e85490012101421185ff090e3eb2408c1210a9615941bf8f691cf633646f647f3813a105406343f59dce36042b28e0107ea15242b28e8d1dae101486487f521fa108c2ff842f1da10fd67748e8d082a178404e90c90fea1fec3fc90ff0f86442423680c7074b32ac30340038a9615242b28547004a002c004800706fe11747cc83a507ea000c7038def1c12086433791610fea43dc87e8873059e37e43f98dff0bc222b42c98dfd078e0af46fa88111be645ac88d831d055520462a5800b0646446c15547f3880e1014257842308d217fc24a83c71bf91ece6f885b18b2a015411b400380063ba2233c3230551000e2a485650a8e3a3486487f521fa000c2338edd080a10bc21185ff1da9119e86487f922121fec3e187f521fe08641bf809d0bc2105480385b108ce0fda001d0c90ff244243fa821906fe19bc0018ed70b63178420a88ad0c0e16c45fc40038cde43243fa887321fa101c20284af084611bc2348003092a0f1c4548ed088db02742f0901a87eb0dfc6c28d711b0e355c33782190a96159415e82cf059235dc6bd8d79054e0aa4170831d064635cc6ba85950bc6461c99143a5801600240038da9074a0b4c6c943a58a96159470583a505a619bc0908f5d057e15242a3846d10ea21dc425885d07ea10547888405085e108c78785ff8b260f4402b83b087eb151c5fc83d11e1e0f149c484231e2202742f083f488db11b42378495095e0f1c2038f0f1c1e3c421d2c5470aca0b4c33781210a9615241bf82d105960a9c15487b310a221ec45e846d08de125425783c7080e0e942c983d100ae0ec42de894d17f20fb43f985ff1ea50e9618e8f1f1e563d2c7a282e10646105477d8f0312a616541d247b3863a0b6440887b31c1a3bd41708f251e364c8c1918f009deb0c7477f93231dee0c8c77a4e0f882a0f445fc4e0b8cde0dfc7058e0e9c1b16549654e0b85a60b4416582a70552387c7098e1105b20b841918e0b1c1a086c2ca80550bc6460a707c2bf05a6383a6d4cda91ce545e62c983d10b7d454e9c190c89b5336a48584f8d90021e926d4c54b0aca00940058f8d1b360aec1668db31b8e0aa418e832322a636a27c6c1210aca00941bf8f5f043243243fa87fb0f863e34803c09d082a1e84063807317f1) (ReplayFast.packedGroup 6 0x537e0a189e6a9bb001c00880d6a9b70f4c6b354d980864e9c06b54d780220f123f3c6fd09da06943f354d5827a0504542522d83f648b2a69c35d067151162799444a9a3089c17d54cf869a4b52a66c30115cd532e1d4852f257e48c2a64c0150789531e0488167062614f2a2ec211089618b43178773256a42e6a2e90b8a98b07fc1a68370a98737e428554c181b62b6aa5fc5530ab218f245ac51b03521c0c45a54bd83f645f41b854bb961e2c341f68b14a5df2d0459983ed169945f641988370fae1f9497747e783861f9c8be4cdb82b21acc66d54b9869a0d0453154b78d4643129d8c33727620ce2a59c1af04e54df6a5982faa4fb0c4493e869726f9520627f9480a96b0e2c27e84929b0f18046c3480d83460d1c40654b383d20cf2a58c5e90c29469e8d386d8a88b07ec29588a311421f5c3ef92efa88a05fa45ac89111694aa6977834b03464aa2a57c5990bb952b62f48616a79f18dc9e751cd94ea0d445b35035a39a05f2726d0351c9a40aaa55c00f003a035aa54cec71da20f3c6c04af9860a2be2a53c35314c91c8e27e87870d2a18041a88723248a0dc2704c6990286030470454a5a0223fcc20d8e38a8a30bfca2852f782b2081c18092f6a94708ec18a944aa9430c643b387732931527e25484a502e20f12a4ecb0b060a2ba2a4dc38707061292a4cc5db0de524f649d893d0ac5032618380c8a92f0b447af5495857e3c4a7a4cf49079e3cfa921c0dd2485524e27b852a93f303344fc814313a152465cc84aaa5fb19fc35346dd9dd24bf470046d98dba1d4c36c50b9a80e0f041e290b925f5523e18c8d7aa91b08044bd4d858f121a642778d84907708341a6883aa91713bc2788b3ea9130fb40db5487883a394aa30c4ab28c21292610cc210d323052625c699189552160d49275a4ea48caa41c0e32487058492154818e421f9c0e1524387521ae4921547f90460b72a3ec30d061e27c2a3dc35114e536166c28526a8f304fc0c24cdb99b61b5aa3bc32304e1209e28b8826a8eb1e2429754738182299aa38c019002603d2a37d233164d44be8978528a8db05cc17d546b9daa3a1c1e881caa8d3058424c543b827a050456051b58ece1dcc37540cd827a0332413c363104d3bce8da852a9dab3bcc76a94691ed14ed602b9319276a01f20e5c1cb287551a615f82d31e2d35d62c08d74a8cf05dc09e8ac2a487490c216546588be1262a31c311060a2ec2a30c16d08f1517e7638ed1079a3b9aa2cc15b28b11e9603e822b0f49517600383c4a3ef135c26881ad231120ee27b91f71075516e3ed93e2a8b30ea4358849aa8af1e3429754558f1a149a76acef31d1d3a1e76a8e86a8a7141c26b5451869a506a865c1d90859399e73390ca9e6b0f4c1e88f3496ab2d5427a8b328fd31fa40bf5005a00a38fc719840d1c6d0ed62cb83b4a89f103446b544d836606ac23c439f805622a41e88057073d512e0b982f8995332a43fa50858026025a416c82d11a537ae6f59073079e42125c3c039170d181630287f8a893434407e4d758b2e35d284bd0971cf2103c83954479d2e0aec7b754359dce0aec7e95403826250d246cc1ff06a22362894d0ad1cde106c8334d87871641a26b9c12f08f11a4634888ac970f456ca0149538062254c5c340018062254c00041cd9bc641a41e79080839708a46b98d87057636ca0e3d12907ed06160e381cb039106060c281cd030151160e981c2a88728dc5e4831118053d4e181899e9e9b28c41878bf09e1f40646dd83d31ff13a1e7a68e87057e3c3a70fcf411c3e103c7a954418f1248228a3c1b3067902068a38080a87f0154a07543d8b2a16c4801d0030b7950ee6b98d9aa8730dc447286daa86f1a640a08eeaa19737848658dca9baf375c6f683cd1ba150d619282a8a8671ed403e54318efe1a5c36b542fa00608e2a10c6b302b222ca985c7891e3f081c2974af7a8422bdc17f8b1a9b173c7478f8d8a909f010c985480b901608da2c0c805109e1602a16c415085542660049098a857366c1e78f4ca853364c79d83cf1e8d509e02b8cc8a84b2cb41888b0a9e3f0f3c78f54238052363aa10c303061a2b9a97bc13d25ed507e1d4849aa83b05040bf541b841a506a0a3d105028d41461e883d320a146f68de88091075506e3c891fd1075506645d807ca82f1b44858541596aa1a5c5a9530ba616051a904d2090a5d504e11d82f8a82308ec6bc40cd828229b2064c6b30db5000606680010191503e016807d281b451c468540ba34e14ba322c8cf0c892c26a05834f06822c22a05cafb06922c72722ce45081a390a70bce171e6e105470a4e178836103470b4e4d881e393284cc011012d41de34d869916d139f683b9099081e39f2a04c12d054d501e03083c49aef35dc1ca53ef91b61b5a9d8c0af04e501ee015807a9ccb17c473248fd8ae223f2665c03727610bae2b88cca80cf019c17550c78406431a911c209244523e61b588f8a7bf16649f753cd84024f7a9dfc20b27994ede2c193b6a30f00cc8c3536d8ad64efa37ac3670de93d2e0198f4aa4c715c49b6523381c6498a0d4c1a924654926104924891ef139c47b54038af2500a454c02b11514e4627e93909af3059c6bc538580724e12977c34b25dd48360ff920ca80b084489648ed8e2623b2473c37911cd230e10e88c290771e4441d54038072)) (q (ReplayFast.packedGroup 6 0x572e35e86bb0ac545a63c7889522d2229aae4c37503b220cc3eb87daab8f08241829297218d4bc610492f0ab8b402480984831fe5570e18b9210ab8317546bd55bf8fe6446423652f1a5e2040a964c15b0d621e2c1ba88330fae222446e93e325ce121c36b47db84064b222e7c7db2a79171e2e385ce87771c24382876b278a1a7ca3083bb22394f063c69270a6371e24186931b278156f61fe843eab77097437845cf8b9e4472adcc7930e8956de3c392711146229446e88cf0da656d63af864cab6715cc93555b18d3a4f128a2d1451f6156be35f84aaab5b151c2a5949f28c211e400983c4ab570f04a7f95a98b4a1deaad3d3f70bb9544e2a485592a2556962c290eaaa3f41aca8f8de4ab47163487555a18f3614d2a89c7072a25567e111828aa2ff45fc145406580ca0f0aacec20906e5204e313827d102654fe3c3953eab0318a4930958104f9432e31287870b72193446688d31112432aacdd2f1020156662be85dd0aa64a2a865c86f2195565e33f8472ab2b154c2ee54c98b721b6a2abc5572991564e585834f165d564612c8196ab1f1894ab6558d81ba487a671c54719c5562e02590eeab1317d420055878bd61852aa0c7872a8156163c591fd841a47f22e6c5cd0b8a4472ac1cf2b24c256064378816a4371e3c90d836e9e231e34788557fa15e0f44841557d88621832549c4f309ba2a4a033c12d00cd55863299560aab715e4aad55498bfa5522a92c2032a492fb63c38beca8a71c24a2954f38ca253caa51c6c1294548c63149230aa6f15cc9c7544b8d96512a8a0c573228112ce28b84b2836f146c0db4df38efe37ca73bd5371ced5536aa69456a7db10d49f6557ba0ca39b4207908aa06b081c81a52ada55a310aabcc5f10801551e586954714d155de5f18a9109c62f82abac585074551562d0843b280d226644c88409eaf13ac27b8c5c9d173a2c7ab8e929d17120c2478e8aa72b1e349ca9454a3c71e348f1864a91ab2354a9e557396164e5c5945571827e52f2ab7c5a1086a18f2581cb03162d55b646a9202aad753c4a564d639ac60f346b5508787a60f3c843556996224e5c5a748d591aa54e29b1c0a126c5559e588956594da0d0c5805563a3862042ab0c5852959557e02c9170aabb15d47b450b78ada42daaadc5710ad63d9a9b9c56d0ae615e48394f57890a3d5a43bc87726e54fae79c8e85090e3d0a03dc05500f53d4e1e093ed175e3d4c26193eaaab315cc2b38f5aaaaf3a340bc8f20aaab10ec06c5553943e066a040c8d1005a020284fd0692162120c84f4f53a7da2ebc00984788d171a2c7a95551806a35f2aa7c57912a549ae2f1809b24d6031aaa4c571033954d6aa48b0aa9ef54d4a7b554d8f1a3bea3e9c78d0fa53bd63c78ef52409552e1838a60aa93299c1a18afc99b70c2466d550d840a0c44a9e54f7aa1a53daaa3c34315fd23963c588e506e955163bc87772a8704bc23a5541a8ae16e477d553f8b7219325d7c7730b42527ca7f4a5794ae2ebc1888a1aa84b50944f94ee19dc2120c76453c3834a138c9e1553d8f1e0dd25c3c579170d285e1838311142d2e2e0d281a3171539861e78e60a7b704fc9ed51fda3fa1eda581cb0314e554ee46a920296070d0c58154b3a35e52cc8c655398f1e192aa9bc38307020fa2a9ad50d2a3b08140ff89e6975f295c5d7540b8ee654729e8c81d27a14fd63c4940b278141663b385350a0e394205ac1e903e202d450f4e518be210c420041d3a7ea074c19048eb9ce6105484841339ca204cc475841d08324162472c8e50db154ce4729430aa63016411c552f80f20602a96c1e30a6954ae7f08feb081a3f8aa94c0dd01b62e123f3c3530fcd072609e81c8a76b072c76a8e8728d64ed2a93c8e520ad549610281fb12f52e6e1818b9aaa473ac47d782bb1e3514be106852e90771e4441d5449a89214aa904c7890d6248227a9c13508f126de283874492ef25dc4db830f12d125de185830d12ed268e4d18f53136d268e18689a2a8731acc1839438876b01641da55218076025aa8fc3cf2105547621a92b487230e4403f551b9cba0f4473754898a365222a8cc7c3018d4aa614b92a8aa2f3a340188e00a0333ff480783cd1fe53fde80c8e3d08363fdaa8ace472066103c81255138d4e1d12a33c40f1d992ede34082a695132a245db8347152d2fb63c4878b17d92b0ea338ac2a8731e2ca1c40e781ce01b293ec6b124f9544601380291c01518e02b83aa943b28741838a30a667518c999550f80ae01547c4550d841a080410389d8a86b50d47ad550ba0d60af47e1550994260212a83c35317e9541681e902507a63702a81c5f304ed540627184f318192fa62738be8a95f15f4a5754ff8b420f02a7ec2130a6953c62a394f0802b00540088007047e28cc0364fb7856e3edaa7dcfed1d620afc7d75467a8ce050c528481b903620c2a4dd07d214e0f446ef5491a9365242a7cc5951f1153de51781fb152953d62b5940e9cef39dc2d083e883930d34a629285039153ce2bd94aea9e3152431e4bc7834a068c5e354ef8ae2503a568c34d069e2b42544c34d06822a22a76c5f108091c8e0ff8722814b029405181f6a9d7001c00480f4a9d304c419282a2a1971ac41d490cb0935539e2f98272a9cb0a5c95854e3815e07da8f0d1e128a942e63b992b50b4242e2a70c00721a9) (q (ReplayFast.packedGroup 6 0x33b69708dac99cb19fc66ac4bf08f1331615e82cf05a63a8a65accb505760b347e04cb59d7e0ad47574c9d88be1d6c9504c918422059c189931499071b04ae14a8389e64e5a53ed20101fd21de35894c88ce3182c871916a876715242ac86a8846733b4b1041f58afe4cea08fc11f2652340208fc1f5023e32d415b911319c907d608f82331969047e08f8d0b03ea43b4662431f8b2a4a7a0fac36706d24ae49b4411f823e32d49948d0103ea3394889823385a2352a0fad3290766047e08f8d451c1e047c6a281f5190208ca14dc67f0d5107d666281f519ca0ad468042339a96593466241f586ce0da48898d4b05a64ae465a411f86ce0da40fa8d4b023e4cb4672411f846607d46a5811f200e331208fc11f19aa00e40fa8d4b0ae20d9c15a8d0126820d6469c87192192105caf94233823e335464e831f198a0ad4680809b0066106c2f1857106f2017c33890f726464ffc10d829d053622b411987a08ce30d9c45f8670863f3274019841b023e33542b881f303ce0c7c9948d01037232d40a5825304a2066a18fc367264a0c7c3e28d01118e19c699a9620823f047c68081f51a9619c415a9327198919c608f83b39a020adc65a411f86d60d9c1d98d25081a07d46a5857106f2017c10d8369263a3274019809d0ce232d408f931f0e8234e40dd848b14fa2a0c8c3823123d119c669281f51a961dc40f6934109ae34e49838d31096211f443b41f583ea120c2478d31196a4cdc0958ce5057a4fec66241f58ae20de41b3836906d6320c66a83b31a4a178498e8c9d11ce20f40fa8cb5057e0b446728d01054a1564a3b41f580be086c6488cc51aaa339433888ad0b2a35040f981f503ce07b4159825719e932461b38369057a4992641cc911906106c2068c9d1a4a010e02191ee992332d415f8c9119c9320eb268cc51922339433885712c9e0e6401682531905593e2f1857106f2017c10d883d115a165412a8d409923178c2b8837900be086c6aa9337192232d469880330136239c090866f107a1e8487b88ad04664ffab26c36706d20b4c15e8cb524cb4ae46724faf852e3eba290c52124c9592e92f82aaabdb152c30955b589460f220e7d33314b5041601e95ec81ff03fc0e781048db71e1c419883511ba233cada86daac933d642468f5e90fb14ac249887d1141591e3ac8320ac8b076408056438a8e154c35441d38692074ab20d125246535ce0798c371ae5538e13780ab29c558fe36086f2ac7b189c3c68efb2781312e2608472986b30d434d8c4a94830c341858a40ac77060494bc205252d58e62e485d10ac558de1148da11f8e0aec767555d8ad65572b1acff32012121475a4ca99952412ab19c5510a921772acfc2252b3d58c61b5879d0c621deab17c30d069e1a5c16a562d8bae1e6418a86f2ac571b049084f8d812a066211bcf8d046d34462b98d112a6d58a61828a00ac4f2bac58683071679589601e93f8ac4708141048972a90718a4a4156218bc6182ab0fc21d01361e82ad1c04d2b45557e10d955ea863045491052578af6197c30a4ca9a106120c83d480b8136099e65485390a6e202c1334ca9a19220843fa853b21ee099a46dc56d1152495c8bc4821995243220e9c303052e1acc37f81d311b650c20e9c821104a074a9e8d3d11051191e38f875b0c8d20269e088092a794a8627392a0a433139c96a921911e9587606d9278ac371afc25248879122221ab04c50702a106c60d89608abdf00ecaf75619815a1012b0bc5830c255856386856307f6135ab09c5191555583e0d9922f08ee583ab08c1b32c1f1c5419c48f391e620e41b94d159a6a121468a41c9861607228aec6bf22b958362c490eb001a158ab05c589073958260d68022ac0f57ec69d56059a1a120c2448d33097e34eab01c1eb09b148be0d9922e8e1b1c34388856288d315d423453a780124e9ab00c29101a9313e28d8515189d57fe2448d3a98fb0eb463e55fd8bd617b426855fb891a32daafcc03307e644dc1ca45e78caa1dea1fcc51b0a2e02842f383f8abef1afc37543db87b643baafac7fd2a6d57ce2f19206abe302a491051b1a7fa12fc00c847887e7146c28b83f28a07145c28a850288d3120c1cb91b10a2e14643378468abdf02a4011471b8a2e1464241866f2bde235a281c71b0a0557be8d8846887e3146c28b85e107e10eb628d851907590fce04e83f2872700dc2428393236211aa282c1bb0a0911ae28b8519024211aaaf6c12b004557ae87e93188a7b015c1d7409fa1ee027c13481a70f41020e041853cabd317841fb55e7804e01f2af2c7f51151578e42895e18ffa22a2946d457251a126aac0c0e32b01577e34e869f279d57761b486c10ef50fd605983f49f4701acaef4f49801a006c069406380c6090a6d0d5dd05a60af4752417b9f463e9c1e88da081fb05ec0ec80fc9e6b394c72e83cd1cdd36466c88f351e91577e2d483c49b23365c6c783cd1b214b1e19592c6abbb3a1415f8f0cabb7497c1525301a4324c02610cc210d361a5c60955d99dda3b342058eda986f1a1c341877a986b30dc34b8c34abaf10649d0496b83f607f44b555d58cfa19ec3bd552784121e2ca938374aba7162c35451db8e160cf267cc0e323b533d667c8cf503ed47f63c891fc8fab15ec2ee417f827e05fc3ea8498aba3070cae7c7df10620db2ae6c78f23f9) (ReplayFast.packedGroup 6 0x3c01083870af200e486487fb108a450c1cc847d0916052476f514386ee0e041c2810f128d253e0488376928303441c0838320ca41f41e68dd3214d24be2af854d0d525a1a068d16b125e25041bb8021003a003c0a79687129e495c8a1809301a1450e1c08385128e45048a187432415495e16782cd1dd5482e2a6855b0a26112c309516b925e157c1c083852956251c9b89140a2870e041c29514a2834b8c494c92920aa10547294947aaf6251c82a84131ca5449e8a18fb09f130ddc1c0800f1fe63f0c7638191029934661bb83872012064476f4941928224ba29cc5391a323e247ac504b80420e040078387029e593a7c4c5751f1125061c28f4f0702250479d4f899ebe15c42b58f5d1eb61cf492b4dd384ba0dda494c40d1251367e846840f1cdd202e018880a99df00ac2b98cee928f102c20c8e629253106c73145278bc2103430343778abe00841c083830a4e399c12d824d06ee0b644948ffd1f120b6c1538fc8927343dc8b5492986ee0b641c083830a4e399c126825b0abe008449483cf1fe63e0c16d82a71f8524a61c083830a4e399c1bb82d9049a096c2af80211b72367c16d82a71b590dde1c083830a4e399c12a9429049a096c4a38377125207346e989391b9524a61c083830a4e399c2a686692d110dde1c183810a4e399c33483772d1607321bbc94707020e0c2938e6704aa50a4126825b00420e141c38dd31b9637746ec8db91b3e24a402c83771ace0b1c85f8d809ba700741c083cf1fe63e0ca9890d90fea54dc1638e5328623b1a4a3c3810706149c733866904aa50a41268385070e374c83c904b20f600b4a8789472d1642041bb94ab1cb93bee211936286ef15e410c8377013a54dc8a095e90fea1fec3d0884508c60e624a3c3810706412c1c290790a4e399c334854d0ab6103430b81cc9283103c49ed4ab1c3124e61c28dd9081a378c332968a92630084007814e92571b04b1645278a4e24aa494c02d0072364a48ec7410d51244e2b88607224e2342482d40d00fd15563b587630ddd149e1c1838107d216b433489410abe153400e855b0702155400783850c2e24bc2939679125224c43c786250c9a234c3ff87cf10de14bc49e844d01a62414971820901ba040420a920a8a4f24bc2a6855b0c2e25042af83810aaa0e1448e86271226113408a893d02661e3426d852692272474497854d0ab6185c4a0855f003a0e042aa800f070a034c482813325c658f477d893d128e110449c8912aa63165ca98568b8a9a5a262ad8616ad0f0e041c391bba37641ac775848521415a1637696838ed61d1ab40c20b020159fe2eb86eca5a7082c969852a998b189c8f14cb5998a32d277dc601125d24e62838385126224e449783ed0182398a293cefb0a4d256e1c283871299246631291e6922b245427f84f912b5245648a84f1123159f60a1869b290112663d0815f08c21262b3dc2112b4159e631d8383070a03cc21f5677a136419424190aaaceb05a42535673a0da37341e8904cace3007400780d28e9f03cc3a7566f851e09ca789c2cf1e2559b634384729c3f18048f14e179c2e387ab35c4ff155d59a62c186169e333c641678cb49e333c6474982b91cfd3c6615b82d11e31599e39b872b0ef559962178810acc70be4b30c5a50d964d2ab2fc20109c63bcab2ec4df09ee13bc55e565b8b4a1afc9a5526587160f5a6d0cda124c959662f485eb0ef5456e2bc915aacaf3bac74682bd1d55595616482c12081594ea1d814313d159463c986f2ac935924746564f9e763d542428e8cac9b05b498f5637815602b42fd555b8ee61d9c3795373a6e6556c7a085671e7d57ce34e869f0ac5456e01c915a98f71fdc29d8c7aa2b7456c1cb55e59eb61b447af5417a82e42b2af1cee9091e42c2ae1ce6b090639caa64c5a50d7e0f22a3bd3270de151d604e80c6a8e700dc1ca546d80664dfe2b585951aed4da60b983c8a6831cf4b0b5337a1de0e6c1ce533582d24c7e35f84a8a63b4afc9e05315841651d2445c6b102b6189406e842b11161262950c6cb28d945ee1e9917b27414996b1b8f42a3d312fc345480f901e4c8a001c41b00063f0a7e6c2791f9945c602b837f21fa1e842329318a22751cc4c45103885e4fc2871c8bb0b7d3f4621793749f9b17fc88185b09f3b17d426284069d5f10bc7d14ea9816617e41394d4b986e11e26a2c0ad0866100a6a0c5491aa534c62a9854b0bb933d626295888007000c67a958b1d5533d620a8fcd00063aac20e8fd123a20f848ea85490a9616349bf8fd307c60f84698837b082a164c7e78fd71e2636b467a866f016657949b28f9c9a63000c20a8d3107b23f22698cd311a4a562c7534d31ab163aa2692d389085e43ac003800919760f12680c09b22e133b621783c48007000c00590e90afe1524877801919da43b420a8cf59a023f4a001ccf51a4a000c67690ed07c20f646988fd29a7316243544d31805e3c4c7e78d411f91000e676806f21da04e42fe80b726720e74b0590ef00063f3a692cd25082a10746984cf59a4a105420e8d3119da43b40178f131f9e08641bf8121090e3f5cb058cf507b222a469c8fc89a830864454837f024234e602b839f0fea02ec3d04d319f9a33547e84d2599da43b42ac854b21d20e74004841519ea34061ec8fc91e263f3420295e3084617fa67ac3e11fa5))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc9cf48ffa36e24b2464c91b06a309e41494265906e0db2118c3411f5d085e492894506a2243c10b920d10622324113822104464314a3f868d003a482c48f89371f5e42c44904217a41a20bc41288370fca07fc12c825b042e2484858893725aa24ca10bc6ff0f0a23fc1138223042e247c9509475062624d44a1927d120d085e48d82270442085c1118225052e3e6c7858f6d1f7e0c846d58265046222a4015809f0fe93ebe17f8fae86a324941a8890ea8ff158411382210a9e52daa3ac22704460c5400e5449906e21bc930532580664c92a0fc1a32cf950361e483e8a73f24841a3890ea6ef05a4ad7536386ba476c1aa535781ba4bc21a1c90f068624827a4c2092a79246e48d892d051e3d229aac1f105154bae104958e9e930a349758f48a637153c006850721d204ca7a4c55d0a9e185c7a4801b080a153c00690e922814bae079863b2b3d043e28b81a503fa043a971c2910c2d4ace3328292a4f3411479782bd1f7948d63848748a41713b40f751b789ee46ca16ed64705b942c60d990b08c6b18d414551938f164bc28b5c00f0b9a1962442c3a910ce2214216875f283d374e6e992ea8c0718eca7640fd840603f229dc53b0c05456660f8aa309da306a8aad6612421402e245848520150e5e2ca856d0b7d051601b8121028a0e5a76ec7851dba0dba8a6c5972abd450e01688fca1f708040ff81fd136542c611382250e2a0cf2269c20109ee0304a24410589b2134c384851281e3003c0f880ed01e2066c0828196a1234f741b64f018f1e3c0282dc57b0c25370e6e18dbd07a240a26e1c3cf079a370a825c2050b9e4f8a819c575072d3f3e3c692f89f531e3cae34f9989de4e5a7c7c79926ad24f635c893c9f13189cb209538901b13cc4064f4b8f3259fa13ec62704f93c4691891dd112939f644a923511bd39a63b687489cb70f4c7d44dd3a1a222526cfc79b293109f6117827c9a331b0417c4ccb84e60cea654c699061a549a4aec02d1209256e18392f08daf1acc18386d692b33fbc71d48b59cfa39a482d84151cb50d861b0878711692556102953c92831e2c1889570916b189445a493d88be51a2498d0fb22f1126e1e8849a925f083498d49158c4e3c42463c415020120a631494ca8e430d2c8db455fa8fe20a22adc45108b61536074843e8a730c647c644b18f0a4bc21c7c3a924610e363c7864c849f320c0cd824f0de50e1e06e91f2870b0694b2f4383a6aa56721c0c0c1277d0dde1f6915484bf1b0437741ef8dfa1e14390410f818249e2068c6c125e5031e0f7877a8043570c729401d8d820bd2007c37704a6003a00bd02f079a40f2007c0d1070e005c010800f2ce238e2007c377003a0e04007838304be453479a402186ee008412f810f1c7100861bb83810706043c79a4017870e0e3c06883770706005c790825f0a71005e1c78033070e03441e58377002e003c1c28021012e0e3407b825f22b240043fd840f013a5462010c0d1071e00841e6838706ee0e14063908d04be4002063c38f0af200cc1bb855f0a9a45643fd8845230e031c0c883190d4e5a1a063c0d1070e0e041c18dd3203100861c78033070e03441e583770abe008400b800f07060e1483c8f471ffa103c04e84b1018e03dc04b819106263b4415382bb1f9112c61c783831e8e00cc3e187fb22b10e1e1c38dd3071b0ddc00780d10796005c04b80f7071e0e041c183850a7215e401c90c90ff61f0c1c683cd211a043c79a8d9f28e90e361c7838301a214e401c80f706ee0e041c29079021e3cd42079474870f0e3c1c180d11ba614e401c85790ab60e341bb8091049643243fd8845070e0e041c196711e690e1e2bc82fd0abe15341c18387230e12c4350962b118e0f3483d8ccb055e3b444038fc8918f15e484e8ccb055e3b9c4038fd28ab70ddc1c1838512b10e361c6838f01a20ddc1c182c104ba14e67a383cd1eb512c61c08383070e32a41e6909d090642ba1c6c38f071a03441bb8383096214e481783cd04ba40f229cc7410e8642c41648f5c89630e341c784b10e3215c493188c5118e21143fe93770a7112c61c28f4f096240ca29cd04b11ce24f2258c741059242421c7c38d07023cec1c7838112623b1cb4384b1125d0e3e1c08f3b06ee0e3c15782bb1fe64e7c763438f87023cec7e1838f20d60b4c1648f88871f0e041c6838f1d8e3cec2af80210a9a0a9c29c93bb058e0c547f9453987023cec1c684b18e820b34812438f80420e041c29399217e45044aa438d81a20e041c28387128214e41c6905520ba3cec2588915070e0e0482e800f0796005c1bb809708fe12048358ec7032243341c782af1f850e3e1bb81910a9a4b64403824b2c550e3600780d10796005c1bb8539012e25041c08383070e156c8c9847d0912122c1c6838f20f6428476f8d1921920f343fa909d21b2093c7c780590b2e08e416c82db100e3f3a2adc941070a0e1c2ad90891eaa102c4a7455b81a20ddc1c183850ab6256683c83cd04ba42322adc55b1281253e2bc8f988ab712c448a453992820ddc2ad8381070a0e1c07b894f1e763d3c7aa91932286043c70c8033013a031c3de87c521fe211c29c8f4a929f25041c08385070e253c8b5905520ba12c49058915870a0e1c4ac895b256613444ae81e10ec614d448a520b870e0e0482e8021001e12040a48ec6a2d7) (ReplayFast.packedGroup 6 0x3ec2270c4f909c22a82ad8c6ef0d760a9a94ac4a3252940be6e083cf205d56ae0c3818d014956a60588406ab4f0c141888ba6ab3f1a6c27890aaa8ff0da40b381f6849f0c643cd82110d82059c1274cb5996a51fc741471187f61c44b01843ea88b05041858791069a5112910c323227d02960529220ab2b1e5c2838534ab1f127426084c3239555ee94c958b0329472e3bd80e127d93bbe1088169032d03be077828a9dc709fc75444af885e46fa23dc4af08f53b862ba91ca9d8b3b847778ee309123b12777c47d08fe3b3a770cee11ddd55c605781f696572cac58f8601165d557e18c8198aabb101420185f509a94dbe2c1936f076619ec33e85e70c29555e35f86f2aaa70f7c2555543aaae364a32cc6a127d219ec33e8658a7d3565435040e181c24fa29e7c0e1279d179e07085e6a2d703848b5553981c2576a0a3c0e1028d54ce07096589a9703846a5553181c2599aa71c0e129c55466070964aaa2b0384b12550f81c2550a9f3c0e127cd4fe607095a6814b03840524c3781c230da9fbc0e12ba94ebe07095aa80c70384031539181c25772990c0e127f1447e070911ea4bf03849fb465981c2196237ac0e10de94616070925e825f0384097470f81c21c3a88bc0e123091ea607087a88b4703842d146e381c21b8a374c0e10dd144460709116a2170384888510581c244123bdc0e10ef507de07081f686a307fc1a695cf06a1406e90e86ee9c1703849f483c49a931e6cafb4d3d9d52193a233c68108cd34be01893209a53165c4564d178fee43c46744d098b96158a653c5530d4d328620d8b869937006413a496592ca0bfc4b44c99807a02540a640e181c2406c69e4aad807a053a3bbc30117291dbe5428ba909c62eaa291ca4117b20c3c513451f82b64be2070c0e10a3e4e4428ed10b155a1374554444f8ab2152c30b40e1889e038469484131941113e22780e19c160382227c44f0a3a148c9d78c98889f147c291844f080234a433284111a91113e33287770ede03842fd8c99089e326c697840b1a2d326e20b84111a11113e0238549222a113c8874c999932329c2098d2e993310742088c9a81c3147c291913901c2543c68b841d1931543e20b8419194d4e4628e851f27222afc55784e515914e4628e851f2722155c61854cfa1de0e7400385470789532e27a9396a4bb037492e4d738c76148c1b58d72a47f1e0c91f54698d7251a22f3c6630bcd52de27a91bc926324c498c531b916e45e2361c6c302da129a93ac1b30e2a37e419c8ea90f4e48ba2e1c6270b8546862eb86f0991713d48d9493b85a63a8247fc6bf0ddd2326454802b0fea1fec3fb90d90f72007e8788e0d05b223fa00dc8c90036111c00f49378b7256da496c0db2341240e30088d48fcf07f43f3438189ee0e0247fc5bf191601fa087c15902b6160200dc01b003d033e19f91fe803f24ec0a9833f11fd006e4649275042e157400d8405003600340678153067e246c1b28903121e24b449280db03fa4c6c49b801f021d49d61ae815286ef49d41bb54ab943e0652a4cc57d0d514fa603493e8a91f03040ea52458f021a5c186871f248a3bda9e8d3d1257951fe79982bf1e15507e37f941ea8b71d0433f944d2319468610591a08d87129495b86c3054d330e66183b088df0484237542181ce008a9efc7730ece1bb28efc1410616056c70fd45b06d9170e27a8e1e8b83080c03c91df2a7d16062c095308a6f170c29b85c0a79f1684ad4539f849a0a2a981c30d2a664c0a007c00f2be54bfe0079638a5ab003cb06527d801e57ba928c00f2c291c36007870c8363003c0d845c7801e171a1ddc00f0775173600785cca43b003cae5520b801e577a8d5c00f2aa502d600780b4802b003c00a511d801e4f3a863c00f27bd18e60078638a173003c8d546e9801e1ba23d1c00f0f453efe007911c9467003c5194a1f801e287a5ccc00f1731008e00780228ac7003c2b14faf8b724bfa16ec833105e208c41282dc9eaf05441ac4f538066386a2eac5d51e331afc6bd40c783da031a406c20906e913a6100880c86ef13a41bb438d8c4e0e32779c33f1e3121de3c388769be7103cafc4809841a2022381c2110e05158610385608a5f1e442974c4b8b4a56d2343c687189536ae2bc955c810705940414d25841a588a4a2c51d2c61250e35d95b0927f0f6469240ef801e09e448d80ee926b0d8ca1049338b423d4a490c2011de51ebe1038df2839308140e44703a81642e22b0c4ef0a51155e27e8f56897b0c24863435183fe533a1a1c5d7291d03263c580c8842f153c2ae887a83530c448fe4153921e054c48181531b56089c1128217235e24941a181ff044e089410b91af1242068c496891b0a9e15741488617127e3e6c3c79203126e20dc38184eb10aa12f494381a9018656fc90e4153844e089410b91af12420d447d78925128a36ac0d28517123607f406d8365003e1ebc0ef8943105e205c415891f2b3a0db43d8875505b6237a00fc4af044e088c0a9801f123e0bcc17e836d106e1f94a678932803f054c2b0801f02c224d42258479088e155c2534faf86a236ac10b89370cca3e6a4a1c91b01b60d9411382230f5e20bcace836d0f160bf400e89429f371e5c9284351923603dc1a84f6d8c4e55b26d5c94511fe24ea296c2010a5923fe48788ff124925161138225042e)) (q (ReplayFast.packedGroup 6 0x595c8314bd985e60be411386c8974f0c3c5f24b8f861a0c2c5284ab1ac062e3c5d38bd928a22ac25c7c30d06062e3ab01cc45061a2f5a981c6b326052e56790915b1fe5295e52b8b948eef1ddc50dc30b05fe286a984d603001e4c22adbd6dd03ed4eb609881f6a50b00640d793ac9b6f36dc20d8dba83a7300c5dc8c0503a62e7262fc4fd0a02317a0c2d2850309428e7ef8ebd1e5a0aec7dd4f4f9c3210547a74ddba14e3d6483e839f1bbd35b61038a269acb376c6b2840d1ad9376e20d840f1bb5417e85195b720be3b12b81c12f1a955c06585830d16595bae5968b0b060e2ba2a3ec6bf2ca1280ea3e8a0306162c6a08bc9ff16c20c4458b4109822e04240fb45218a421deaa53d6eb294e2c72b7fc7950e9551eea3d8b169b7f36446bf82cd1b7d5bf659491fd16155bee0588402adf32d545a756f7898214228d3c7890d32469c8d256f5a7ee4a2ab79d1fd16c15bc68fe89feaddf1db43a5547ba8f62d8ab76c78b0f0a2da2b75c34f069a29e2811c48f090e408a1b7c78b06dd5ba659c91ff16195b9e0a08b10adcb2c2c8ff8b28adc74bd423b91468b47017c2d14b5d963629dc5a9835116b945ae1b486c122d64f144a187290d3e42e4b4e56e1a79e5aa28efc20523bd2d56a458b54a0632ce48d98b0c9b872a4cabb4663803202c4818460f8c22183c331865f243a370c39285e683570cec0d595bf066d5b7e1b48a33004607dc09882faadb3160cb6c56dd836256a29afc019102113e627c8a9e9903160c640935f2cfd40c688b9030acbb14746208c3109ce2aba28ed65d0a395b6e27584e317fd5b669fb86a08d8f1b1c2d5550186ce07da8acc153001e1d1a270d15909c2540455256d780d205a41e450038b2a400c7064ceb8ada33aa8e4c551079145362a391c882eb0ba40ba4a1f943e008c8828196a0430dec8a64e459c8a105481056d59fd638c420d8fe0ada74a847d192b6ada32ffc8d98bc894770cac51d8367279e28ec1948e0aa9af43bc00482730a920e725c6cc030d2e301251dc27104de1544a6b4a258f2a1d1a50acb8d147628541838a24ad9f183c3088fbf1c9d4d7e39685eb0c352e8635f8174971b2e341828311174132ce618939717a5285e5e491fd17fd0c269af8309142e289a184c30919655b36101897ead971b2417d56c9893a1deab63c0af04e95b162bd8616ad87500c0fb55498aea15e4aa48f6aad834fdc35353f98afa1ca49fc54279d0e36840e594271d0e36841e781caad7f102c84756bd815217eab5dc7730ece1bbab5cd3c70dd15ad63ba81f3095558363b596b49fff3fe46dd83cf1ffd538eb0694e2ad6f4874375432b8bee0caab5ac5fb0d915ace09695bea28f1c548a356b1835607dc096833cacb30044b2c56af9b563682b56c0e107910cae1958270ad5730dc8c45653a876594c52756a981c20f1ab53c01901e956269fb86a70a8e1b32397c72f0e12562409956a58b46018ab51d55d026531e663c82a6a8cf1cbca334e61a3ee11ca727c6c90ef50afe7938f09057e3a026b1ce4f1ac60f4c73056a181c20f0ab4fcde320d20f4c856569d8f264e42727ce4f1cae0f446b046c38f4e1b0ab2bc48b1d8956de762848f21451dde3bb8a2e8a4314843638562a92b595cadb94951ebd546e2478e72a52b352c8dd4befaa36359a5cacb95252a2fbab4dc443237d5a665e68079145d5a5e24f81f6ad2b081c4b45693801e4f7a498c6d112615a1e2a896869cb339646b355a7825e4622a33c73b0ef50c26ad383089db7519c76d50179bf6381c2068dfe86130c245c74ffba02e122c2468ffaa02f3fd42479016ad23122475b4ed3891e12348324ec1a79e0f126bfcd7f1d96360c1e78ed29aff3b041e983cd1afd3b066be83d11d815a3e1aa835d0e7256fc8ed46c98d921b142b1568d84f2246c1b5826b0652287c0fb568b8bea1deab44d0dd0de140d681a8f1eabc7578c83456878ab21b32b3fc6e10dce1deab3ccf5b1e760f347a356719b263d6c1e98f3aaccf36840e583d31da9597e366877aacb300640ba418182820602b25d1850115591e1948354ac5b0ca4057939aac1b0ca40fb54db8e5a1ce43bd4e4b9c9658347215295861228ba828d62d1b8138d66ae8e33079e38d272dc069252937ae7f2903d0da241025b6cb6d060a283a6eacd0b18ee0f4c6834da7a076122c75e4da587a636926d1cdeb20a2373c1e68dd482f705ec6d38e5b1b45369e1e683cf1b4d407e30d87050ac5370e90e86ec9b7f370c6df901e9ca739bca6d8e52ac8354cca98861aac731b34a985631a8ee14e2b16c1791d7958ae117805f230a0bb4a998562ac4b041428556238f261d1ab0ac76b0ec61bb2887c047221d40c60ba81f69b7f40c41e98dbe9fdb3fb41698eb0ac1b0f4c6af5603a43a1ba2afcc43f08ad57de2c28616abe74fdc2b14d778ad635da675c0550b2a33aa863d4bf218d3cce1658f32abdf168c12141119af61bc42c1921c820f044408381f68537162414d55dfabbe05040a1895eabbf25bc09e897cabbb3efc3a249fb93de27b44f989f7290627eaaedc1b109a94cce16382cb1ebd28760968174839f4ccc50e81ce97332e6425355d58d7e527aae7c5e11a21071e2f081c6ab9702c4056911eab870b4c82055bfa30a0a9a267c4cf018d19c62f18670ab6f595c16995b585763f5a7d8c2bb058e) (q (ReplayFast.packedGroup 6 0x14267fd80a318ee1424332863f1a0d14263328c7718ea0a44880828f01aa38ec58492750a1131d67fd80a30d9e0a4400d863f18ee31d467e860f1a0f0b6c803946c99fb18fc7fd8db529820d3c5864c7598ea342a66ed3f72ba531de7fd82608a6f0a4400d862b0c5a5a4a16dd6151449017e02f8c771baa341c66e80550a6e165416d942e98eb017c63a973919f95e4ea64801110212be65028af916395d5e4e8830514c126164c28960ae8f27d4b48cb0d060a2baaa8dcb1d23fa2d8aa60cbdb23fa311aa4ed1512982040a900c7991af645dc73386bf275d3fa68ff89f0930b26144c34f73a93a27ca2eac5d51af61af4ba34db59fd23f846da83d31ee5459ea7688589ff7175c0514eb3883637326dbcd81091e379250ad51b1c0117661e78ffc88a73fec75996911d71034e6db8d5c81471994900825501a6399c05197910bb2284cbab842f2282148a069d7910bb25092051c0a32402011412a85d90522399c069801108a6512c8b3445394265e42051d201008a5e442ec8291142a512c32d845301a6004405480a3087e459e1e3854722cd5e46332978fa40209546bbc63f28da480412a8fa51aed5dfe4c391fd132935de9008255008a35da900c66904c1405640692012491176633285d89c7f47fcbc14e3baefe38ec20c841b202938ee71f84171c7544ae895978d8e160d52bc5c28f1d51176650185d8af07299406089868bb35e0c2ec863f28d95e268c08df92df540ae7248e43205610748134ea185720b4475057838bb2098402282912f06034c008978522ce151cba35787ad024ba4a605785a896284abc1c5d904c201141e58d77852218fc06980a9201e36e47bb8ff3202240040168595081a35da7b9cfe91b6a3f847b9802d26fd14ee1ca853b1aed5e060fe8972aa57082c100895ea203440402296d4a20354ac63496d49f4b403c6dc83d31fe516f688085bc9b4b3eac6d28fa4aeff3fe47fa841d1c655df6874800b1a955dee61b8472a39f4fdc8e75779a08240942419036a05f40bc81246058c0a4322bbbcff3170e3c82bbac0f522095dce39e861caee3562c0cc4aff93162cd45348b3716662bfc0fe9218aedf113406a576d9f465d5abb5c12d054d5da68ad8fe0aecf39dcbb3572f80964c82b2ad6552e5d5d9eba283e8aecb56243bd56d7adae0fa28d5c04b23555d8e72d843ea35b0894b9941f383ce07cc0cd43bd83ca46b2036c3bd00d95d862ce96a8aebf1e341c2575da3aa0662badc77b24be18f28bfc63b0e9e03cc8bf519d81b64672bacd25f0ac55d5ea2583c127e2169417c5755917a52b414557539d524502ba5c63b2e955d4635f83c6a8db36e48078ff307a652947bb900f1c7251b47f9574f881a422aba6cd9307a23d1aba5c0f305155d269298562ad375a6c1f4574787d2110c1e457458ef64f3c36657438d920bd2ba0c5f30bee4442b9fc32f0369035e05380d6a24b4b9489293caae7b46fc1f4573b8b06113c35357398b2a45eab9bc2af05923f5ab9ac28329cd5cce37286df0dd24fdca4c57318c4e479a19dc13106755956b2a8f2d058a3d7a7f6cfed1e355cbe7908fe5059e404ab96c12d05515cae15387a72c9910f6a768405099a10f40fb5729aa7a0dd45f68c66a7d74fac60753f5a7ea2c4ab93cec71e760aec7e1447d9d8e3b7c23e8ee49b4f369c8125725a3fa2c629f5d39717953f567ae8ee905763f52745ce8b27d558fe31c828aa0e3542c79d4fc59f8a3cf22abc557157d3f1683882bd1f8927760a1814113b93f1e171832503ed3bce77982cf056a3f1a779cf4305723c3265acef3196958360d284b8a75b06c426c45c3840e170a3b4c7750ed21baa831c7732c19417e15494bf27cd405e011812d825a4eb27f7d5ed0c393b1682f8ec5091a418a7b8c79b0f2e1a9271bc79b2c7d256636086ea88173fbc4ac8f71081638da76dd0171db6105420d8ec28c2b160ca9987250c2949662b6925921914ff6a76840099ab4ff42ac8cd4899f133cb815723976e1a04a80c131025a54041525721a9da101ab8fd3410e7a31cab8ec7930dd95c6e51c813d153d5c66007850cae1b1aa4b45d4bf27ed53b62f8968a874b53b4b864397872e15b41d257178766585ab8ac7292e155c4e393970a94f72a3c9308a7a9ee33fbc7194e219c42000c7b84cbb885e32eca0357118f361baab87c7930e91393e1b48e4eae1b22743bd4f9d9cda06e47724ce7a31246ea155c32f19ce0aaa552cf9d087d13c627984f115495bc6b7889f0ae171dac3b186eaae132cf4b83c9f5161a06a459c5705895612940b68ce4ad6711f4850507da14e41941e6907cabdb160c39895330c2d507e2ac95ec805f545c0178e1886930d24a0f4145890a0512a0ec207283903c60f280f09227106c48952c9840a4b220bfc1fb02fd317e27b8c5ea1f3169487c557583e65aca0c0c30f0301431e32890c68daf1e2c36b539f8c764e7a7d7c7871f5d0eee2e383ba8e2318cc388521582d648528d2c7892349312e1f1957480d301a4625567d897e152420380190a9611e22d1c22f0b450e0e0fe8382846f086c11b517186a659f2489c5e31225150e2a19170813f087404f53ab840a4eaa0bfc15b02fd48661a39218adbb2ce48fe8b0c959f13ec5675657859a0b3c75c5603a0ca41ac2468ec69e2b0b3c15c8f14aa0f541c54c50638902) (ReplayFast.packedGroup 6 0x3a4a740cfed2cae3c9c1688e809f4b1d947d25673aed23c6aa46c20b29192b2e27b84df15953afe16382c105923afab36d1c1048559ae12182609d473a8ca7d565d85ea0bcca96c7652a59587e1f4844107915876b6b819aabf30f8cbae55c380924c82adbd3d91d7156a61f08260a92f04b4151509ba136495ca4b8e8ca4371d6c90d557fa27646fc14555719d1a3b9cab1cd8111b63b42aa5c5eb06ce44340d5916186d20b94a995101a91e20da84dcebd2b863cb26b7cd591aae0b4c6b74c33a2c2116a4dfc9bf186644045e944879dca42ac243909aaa6355fc6f2516187b257e25ccc12b1731005e00b9024a10b002c8424daba2c236ac7a185691e7d3aee75d82d3205954661b382a2a7db01841ef93ec899f04bc26755079e763f0c15a9024aa03036c8c954c1a7ca5a82a3dcdad1f860f3c7e44d7f85a635fa7b4c53503c656ba798c1e50a693c5e6f284831bb90ae678b8f3105723da25fcc47323752a863c3864a89cb139454e8bf909ce2ff2272c4e5181a13ac54f44e589ca13f45505477a1e64c84b53814e9dbb30dc76e546d9dca0b4c855542f85b20c6a9fdce8d22b63b1a6b8c02d006e35c2868d68b0d4d147628e8557a1a2155a9dccbb5068e2a42826c4df09ee2a826e6d04d073e37329c3d6af284d31ce63996cb06354d7e21b83e8a6ab506c5e5432583d20c9417d40c785c60b9419980c703ed0d86359836095a32b44a83532988825cf202cc0592c3d44ae895877aa61b54ccab7877a9cd31d9c734528197920d3454e5279a7ba2352363d5631bf90efe1df86c6a32b11cc8c4935f23ed33f69e48cfc9eab3d542418f5e9e2b4a8478a911a9d9f0b341678ecea257168c31e459b8b3654c276ed19509825b248954345868a3b72410c5951041421e4a39086899f133c3b9849d2d55133ea99956f2d56133cb4b47499f7e1d227dccf291f720af4816433383ee0cccb964ac195822a444be92eb1565485651982faa4031c24b3651f98db625528b0cdab0aee15b483a515f854654e4152812d087252fa895cc37231d38ce7199676a2034bac6114e33a20212247195101ad6641aa2abc51d0aae5972868d65d09ca13f45645087986230cc5e98809137d414e04582a702c6065278ac68b1bf244fa6cdcf1524f136266cd82b91b1141161b2961ca083160c7b8853526e21cf49dc40ff818203fa810cf4914fb030453e4fdd9d1e0b447b44f6588e652fcbbd4f159e2a3d9415a8fdc9ff73fec789d02105723c4a810cfd7056a3d7a7fdd0411f760af47964fa58ed61dcc3ba85209c9317b4ad4450daa020a9a270cc210d4a564c270850d208938ce23f905c9c2717b421995b69baf4f3c2b14d5d9e5e3a0c0dd8e12993714bc8fc8cf897eb2df41878a08944b457c6e7841d1ac117de6eb908720a60f4483a43318bee0cc464d951880bf289402f8bf51aba51dc0cc4d5d84c22fd62eb8a24973719dc8104905805a01544824b6997362fd2512c6650cd22da47248a250cd20a446ae960100be136c7198167067e394c0cd82111c7a40c2719caf71c65392602f81991c920982512c66904c22da402f8fa524221dac512932703313e9633482611c6635745b487952c02017c14881991ca6541499387470e16268c583962701823e66aa58a649c7f2b549188b0e9c6719a47d28d5d8cd2098402f8d5d1c7e0d5490a8e329c7f19943348b6900be3574908876b0d8a289494082609abb2bdc6ae4e3d9c7e37aa719d3fb03313576b00866900be05dc148863f1aba0c9c22586651c6638ec26d97831bd63e64ab44e338cd20a44b008b6904c218fc02f81771aba0c9c22586651c66136c72481989c672c349cb8b389abb38f47198d5d1c4615ac01685bd80aa16542de4e49a64e3fea5b4c6650cd22da4721c35d191537ae4ca80c114e5322ea53950496d35e3c5b4844b2e012da61ae8e490cd20984b00805f05220664993851316d251ec5aa90ba96d339247218deb2f062d846458b689c932cfc5348b39233e2c32721ce430a263922623cb552cd6311a7fdd12b0e993f068689314870b1e441c24ea39f820b2c1598ea29f833afc1588fc09bab2c5c5b0830715e536d61fd850a9aef3efc3a340c981922982364c6c92421341e59e898b166a2c346548b3298ef2f245fc89bb180632a45fd4c7586ce5aac9174be595de2d4c1838b10975b02acab8470f8e1e5d2250dd1471d5248ba193d113163d0b6e528830d1455017e334805f064e0b6c1e5930d088e480216dc05f2f220c9c22582da8bb34d5468c45d59b46358c20e841b2ce514de1e083c30aa24e1a193ca032f210b6e4958f7282d72eb41828be4814736e42ec8ff280bf017c16d8ffb01461e6400e8d190d8205ac376832722c10b6e7fd80a305b61bc2284d1ff14350b6e0518ffb0a120984116800718ea08b400385d480bf028c02f86c10f3200747fd853680bf199463b85091ff6028c02f82db0d3e435400380a31ff6175463acd071ee5017e0518ffb0de2028c7fd850918ee1b3c31f858b21aa002c5db8c7506ce2c2402f4c758146196c63a4d079af6399c66ec6bd2ea131d63cc8cdc8a133fec0518c750a110c9e193865b272131d6360801d0f3214de3768d1902d6458429b860f8d02574c13045378a6e1bd2284c0a30522006c2848c752652183c1ae4cfd886607da63acffb1aed)))) (q (q (ReplayFast.packedGroup 6 0x3086a538c21165641220ced549033936365b184ff14e5039e0738d8cae7b16241d057398ab24e327fad36306693ade7fa900b1d6d47b639d91ecae4b161c45e526b8a161d326e6c0b1080905ee6d18d631b2205ec6e6926aae1f1d14bc6874c82f74dcc0bd512b8e721cb4a6d82872255373620d841d1b995b7e5348b3b0f1a2482b6dd5a7297e5aaa653c547194d05ee6c8938502f55b5e38491f6ad9f0c1c58748498af6114442494ad087d5afe0a98fbf2e1d5a56b4a8aa2ad4333843ea5695a3fe2a2ab46cb5f0b722d8205ac04f016959ae148973a815f02bc1978cab2e5952ce2c492d897d32fa454a536186ce52ccb459360ac3b113c2864ebf873a43bcb05854b00163afaa68c12d2c3936ce39a968b24dd3636a6896de9b1336246c64671881a19c26c4cd89056a0b3c6d94fc594ce0d345854f61aa6a4634ac94d959ec23f141e98d94ac5b105c4a74bb185fe0c345d85071882e5afa791d07101023f9a2abcda10102072a26fc15109be2bdc79144df89be155a956c08b0a96496c956561daed652fca8c4ab1a2822ac48a255bfac3a5a8413055a5893a0f1aa98c4c72df5520ea828e452da12a76b688a9d2db62ff2a36cafb068e29928e4c01123914ef656c8b31161a2cec5348b390c4e038c0ff93f2a69f45047338a16a62336a4145974b29fd39368a096e89c8b39147264e79a4d6395c73c84171ce949ae9359073083242ca935c41d083641b20bdcda31ac649ac0bd41ed83da07ac98846158ed61d8c30a5311825a2eda968d4831625421e1b4947f025a421a7abd2f51ead4ab62a9854b0bba59aa927d761227736a413050b58aee0eaa7b5c56d0ad2159c7b54fc9aa623f247ec8f5a9f935d3415e8dad07a23f22847d0ad1bc63d741cf9080a10f02bcb9f4fd9857a3f4a7b0cf61216a0af47ec4fdb883a104c8474ded9f22377c03d8f588db716e436d4dd78b0a185ca568ce12b4a17b400392d08e93187467087488c475a543114d83a0a652fcaba4aab9bda360c1698d96925f3aa4b9a843e855707dc09682aa8c4752c4671862289bf375c26f892f15552b2e7b18eed05763f6a555c52515964ab226fc4df277a2aaa26fc4f709be2b126ebc5251b8534966928dd7040626ca7dcc1fb2f01206e40d836c9db30a04b464dd79a4a56fc5174dcf899a100a6e4c417081a3b626b0cdcf1b9210546b046c3a56e1b0a64cc25905d126fe8ca86c685d3199400d825b26220ba42c1936f0e621c944df86e10d3a375c1f449bf85d211ce332973a85d3096c94d82e9193226fc23984412e164f144a18e330d7e4652239c9bf19321994174929b04b60fa4b8593c5128638cc35f847323ee10bc22b49bf99324a6c174825b0cca17f47dc84412ede0fa4b8593c52f265c3c19f8947137d3ee664c866505d20a4c94d879304b64c4412482fd07d246d4b8593c5279e1afc89d828b269e03548434c99a5361994174831504a2113c3a18fb885d34a6c332931104b65ab4174831323321c3c22787390e5a493a174c66525365ab412882fd07960ba422080d502963264b01964928da285264cc5fd19310ba6332831b25361c3c12d83e905264c441248457086a5d2c9af94db2c5a0ba410a81f69f733fec045909a9de73bcc7dc546da8da2e1ab4acce1089e52b436694daa8db1064a3655bf84165a52a70c58729c15466a8c95bead932d5427d8b629baf54cc6eb56b388961872b57c0db01c62632b56c7430e1d4f762f6860d0802204438a92849fe32c44a0d8b4e9bd34f744ec4daf89023fc26cacd951bd20af46d74fe79bca36b415e8d929f6739cc71682bd1c3132be657966c98a7145428c851b18a53c8e7f38f23056a3ecab53c5a304855a862d483e8ad2f1dec2d5870cad271e6c3794f2f9e5e3ef41578fe68223197c08848c98ada2322b3bd00d1c7210647f94bbf86962efab2fc5db0de1595e9d397750291507e1b4941ea5931834bc442ab815e0aaa65dc3df197518de18892c8877f18dc1df55578f36555a9cfc0f3273d254600d829112a14a563b29294ab131d94ac451d983fa4762661c37b1985507e3ca96cea7f31cd49fc472f8e5a1cba32cc57d0cb149161a79244a2b31e4c8ac4623a83e561c3cf965e8c43188431188ac96fb5cd41984b6d96da2df25c2c625170958aeb928b5eab6f2b548fe8ae0aaff0924a09d74b052549e6b9a877a86770a9c19d82a49d633ac47f381bb1c61491e539834d162d20265328a7314ea20244bc52358182263a707c5ef2966491a579cae723fa2bca251c4a303ed32665a88b411622189493c433186621dea583d57f05251c3eadb8b071c1e113c387831301163fea387ce0f089e1874862938d0252022c64c92350af622f438791810eca07a4a098292ab6f052c583552ba2da0fa497d96ac960f2c1c04a819929f7094484d524f87d2115c21a83b72e894436103952a82630a9c152813123012c1e84d85870c2e435400588bd089e2c1c128858721aa002c45e844f0c3a0914149962b2eaa493c1544b0794260c6c15394fb221a2c1cab394b90d3256dab15c23b05e607c4baa523584c23a0e11d82928e1f22f4a568ce1089e006c154962b0e1e07ac7414fed8f2e141c91a4f3384924a82793c28905253afe65a8e8106260a9a749c23b28953a0ebaa82929d033a0475f8e931e663a0a749c2c50586) (ReplayFast.packedGroup 6 0x17da50ec6c321d6001c50e4d5bad720d7269ec0f7217a003418d86cf0f360a4422494d119973a1c0e58ed528d6164c02b807d1ed6438a659c3eb2891308669e914697db5bcc58d4be594ea13f45a84939927222da5aec6bf27892ac68e68b18953f0b4c7a74a89868e0d3457d4a3ba97251b23d2c37b00ae1e922cbc5930b2e3e4a48ac445281908e62ca82389093356c0018db08e7746d4375951900265322341c49d0b4a1a0c3664623a83216fa2d3c7670eda1d1a270c44f19c258e226fcf551e75083e12d819882c71d6436a40918b1e5ada041c573240e54da006c11f0232045404881990b4e4d4c107912d0cce095400683dd249d00362d380830afa083c048819b02ce0664403816304aa0a3433383bd05224c84004800d004a137c31184491ee24104b4590d125fe526436f85df29da1c642709429039a15cc86487f92212182c72282c12009188e2d68623294e4634aa38b032972559c5448a6515aa13bc48a4623a05e5b9226fc57d05220d7439a936327f21ca492f94e723590cde38581ed8f2e1d1a041c5a701220954107828d0336059c3338199077a4c84004873b0106112404883bd041e066499080090b4e0954146819b02ce0a441ae95950f2e100c29a94d122ea07b4a14951f059245120f6c17701ee0cda041c091077a083c0cc9321001a00240b185a704aa0a340cd81670cce020c148845110921cec12a829106ba0d5438581ed0b921744b5d95b9087e36d498441eda55a28ea0b1c5a70122113422285d30bb6188c107819b02c644b466681670332201c3468255051a199c14886a521a207b439a84de8c470954107828d0336059c3338199077a4c8400486230e774314a4b808b0d1215646654623877a083c0cc932100120954146819b02ce44b4333829106ba188c51d87a729a21cec7ab96a31c6614745f28cb294774d8c7548ab08b4f0244107819b02ce058c3338199077a4c84ae1800904c20a3403185470aa2154c2d38273054e4d8c50b8ca72189285e37896510d5124bea4c8727222121e6b6496f88f3f1e5ca7e43fda79e0f1a0dac55328064bb2048c115012105ee0a9858f1aed0246a638091041e05ec22681b521da55ecac590ef073a07a400485490a960a34139905326c63afa0dac17b0892113418c94c70122083c14883fd04a2096c085828d036a414ca68844f0f2e1e7a0dac15310f218747079595235e37f405a819503ee44149908009036902d60c480b490f31e7caca879710f245b40939321001206d438593610e8d21e60fb818921451e7ea5386a52a0a3082270cf611c8a2c7a1fec17b0892113418c94c70122083c14880f706ba56543cb853522ea458c128825b02160a34a6883fd29c628ec0b1816903125b6c8dd938687fb458c1ae83550e1605dc07b936322da5bec8798ec11f920cde0ce91411e4505ee18c94c70122083c148817b21da042c146972f032a058c19b8ebf088a0ff48299497176e360c227927524d61e7a1fed72f21da428a19bc091041e05ec085972f032a45b4146825b21da531c14880f706ba0cdc82985590a960e74874844507b200246c184050e7647b428e8dda866f05ec146810b26c6535c10781f703120d748768319052211146d9949482f7096c0bd41eda5161cccb45417b8632531c048820f05220944085828d02f60ff4228887905fa285c54f9105031243cc99081f700122d740da84e10e9a49b438581ed194e4c1c8b98337078e24ba5aed275258a522cb7e90490716541a54fca17032a45b40b18a9f16ba13843a68bb723191386a53950509c12d76a4b90a2953f49d496290a2942f136c2859275292e428c0c481f7098e520c8a0954687fb05ec1288319298e0244107829107fa21e6b35844f20a63fea1fec09107d20e9c222817b051a042c1288319298e0bf4107829107fa285c09c8189264207dc00488792df604cc28e8b5d17da4ef243cc19f24ea4b1454f81332a8e2ce45348b3309e621e254fcdcf080a15242ac86a70e9a366c71996f8942f54ac2abc553194e414c65a43fd84a24dcc1e5817b051a042c12494c70122083c14880f709b6142c28992750e12525c1fe8139031207dc0cf84c70aae551c43c45579aca391470b82b51c410ff6b9f8733196905ee146810b04a20c64a63809105fa083c148833f06aa0d740bd966b22ea3384227873920a60ff42ab8139031207dc0d9944d0a3a38cc6ca8a9e8aaf36ac10792fb22da569cb54942687fb0a44227820f088a0fa49ee84cf0c9e38cc28e956882f70d54146810b04a2092404882fd041e05dc07b937307fa155c0bd818903ee06cc28e8dec82f70d7438c833f25f6065450b8e4d1d52440c0bd4a17942e4d5436e455787fa09441aa833f051a042c1078291088a155c09c818903ee067c0d9851d2df604cc43cd6df1671155e22283cb26e60d541ae870b298e0244107817701ee45b4b9f952b0e6a154c8298ff51d5204cc2ab43fd86aa0d74385810b04a20c6404882fd041e0a44b4a850b216206cc43c81f70312013ca55973f08a25b841fe934eae7f083c22283e9279e54aa6b2ce17274a35866b28d60ad2b1cec3cf5355ad2a050c9aa4a9f981e304454f975f18194d569aa8c0ea84f03dc76294268db316e436c554997ca3fc2a45cff128a32c441a68a6ca0932ce45758a6928a22c326c6d48b1b19)) (q (ReplayFast.packedGroup 6 0x29a4108863f0c9a1e1c24c8a6b12f21dcc550828920b24ad41d383d912524492550c80914d218fc3268787093229ac00689790ee629e45508601256a0e9c8924dcf8c7e1934404849914d60034065c97901ba082c7e080cb02010a265378809093229ac3bc8767232e0844283905914d229c41f6845f21123d941449544954318fc32688090ece187c53c86951bda373c4668aa11bfb18045344ded89b6465c6c64dcf901218fc3268a6f0f0e1ac446e86d3012a16b482b82fd10fe373c5398f8d238a04e40b28493071239da6e7c63f0c9a1e1c404849914d600344bc80dd01964b4a463c44d12f120264638979101229a2463c9d1089a16fa404c9d10b7e110453588c714ea202430f8a651b8f037410183112a1a36ce46a88370f9e21bca168100918f274422585be901327442df844b0c9b29dc2ed8a7514ee1d9c3b9864d001a25e437982fd14ca1e3c1048f49106e20d43e7886f119e202400689790c3e11045358a6901ba10ac46392e48c9b29d453b8773121e27442df844d2d2646d44bc887714f21934534487792861a7c409c6390525193610182fd0c3e180446a8a648b7f19345394499884618bc2208a730b7e126440945bf8b7e204e4bc800d0c9a27422dfca7714ea16fca5089d0893336cc1d8ca6b0c76297c06d89d1093229cc1d885af9f825a0224cc63b14be18bc53a861f0ee61104a058a6714de54fc40988cd045e237443b82fd24223e621d8c9d114d618ec52f80db0c5e29d430f87730416550453392a314de4c54b1e88a3113e22942d78889226a433c46f8103045e0154013807f1af21ed453090fd076248a2065c20b1f82454406e87890c3e4c54960889f10ce10b41d38057019636cc4e840cba62a228c444809d004e1dcc488890d256a29bc53686b11b8e032c24c87bc9b8f4c5444f91350416187c3b984ef082a478c5328a7523fa0c1c3188a6114be1efe9538d788c9b299418591fc8b7f081c3c6861f122224349e091e7113e2294455913510ce433c467864d0ace16fc52f863b14d612d496093cb25d201d420a809d22f21efc06545bf8ace081c28a836501b6237c8ab9681020601542ca85e3004e026c03c85bf116e43643d0809f259605743f64db594be18ec5354db3835229926d8c5ed2cd136ae7e982b5207936861ee8cd899570a8c15280191955366e31388a701c649da6cad4ed2eb5360e963927884d3178c1344d7fa222473a6b6d53b0719334e6698bd7040a28fa669c20d1ad933066bf8b18992b342c64a8cc12a9e334a6bfc00d052258a457a4d659fe6253c7904a93952642ea67dcc95083233ea6adcb0f16162b549688ae69a7b15f49f44ccba19a4032664c7672ddd2fa6987913a95e753c48684a939526521c8344a9f833208448d54a938832105c7384a1d8b3a0f7467648eb825e339245dc77b05ca54e2416c3590a2248bc30691468d0b021c333439180560e4207ac05b01e916867008ed7081e3b1a2cbc59729f241fa2a6c5b11b95133e0fe80c1038111c66b48e7507a2397a228cdc7205a0f4c823433380fa22ec8bc40af815e00340a5432b8ef60b9caf741bd865606f47ce432b9d7a391c0dd903a815f096c057432988e21442170c75f2881085e208905483973a5c7068ee6836b3aec79440e781ce2cf20d7ca9317d104b62d0955481cf0034b8340af84a20bf40968685039606d410b832905c20b8c172810b051a045408d80af03ee013c148861d089e5cb41998df9035e039c98687371e2a569c28e8ec52ad10ca610b812d0522042c08d961c836b072c342812d04a20bf414883890b0a57dcab0861d089e22f42f585ed042e0cec18a9161051a1cdc085811b2e5a193c0da83d9065506d614884510a9a0e9c14896fd2b6e58ac5f686270369085e0e582511969072e08d810b04a2072c1aa8fc72929072e09682910c3a1ce410b8ce1089e046c0858249022a0a348ba868504a2003407b831b0a1a0ca41e584452ad6536c35f882d1b560fa448a84cf00a23b140e58cc91b4120b6148844f22ea16141ec88bd0a1a0d548a3832b8a3a20b2194d0bd241e013c148861d0e721144907844f0a1a1cb48ba82fd06aa23ac9868435085e0ca432796b10a3a4a5419548eb801a143407b88eb25b6538cb2c8495276923ae1aa850d26c65ac494281e9284120b607b8dda8d0b04b4128829104261124342861d089e1e5c146956b021620b40638cb4905b0a4422782130a1a32d2342c12d052218748ba873929f904b609694fa87ab112422694ce825b0bf40968685062a0f52342c12d001a0cfc17e8bed2de250dc7f8432bacce4faa194c32b29c60ca472d91ca87ab0cfc006829107a917de53991ff14c90f5657996f102b258ac1ea81411fe10f561ea8fcf162d0f563c793aa836b16e4a9f882d07a904b6224844d0bee046c146810b04920034096831b0f3635249d793f129820cb41aa412d825a4a841e093f1036a53022fbc5f729f502be17180af03ed17de128811b021609242fb949505c60b940fb832506a904b6148812d0f2e0d72096c2e3025a417c15096c28bef094408a811b051a042c69e85f7088a003418d86cf067e42f407b8ccb29d2143436181f70ab25964202908f2ae25ba454f88ea8bef003418d86cf217a0bf407b8ccb044e53a428681f70aa6152c3428d5b09b655cc50e8d911afe) (q (ReplayFast.packedGroup 6 0x1c44e8800d12f229940378497195229ba2d9c07113a200344bc8319195229da24bc07113a200344bc820914da1374539940505fa0c641898a7714c21acc34c935c88c301c44e8800d12f2299410484dd14e61184a028319062629dc9818a6088c31374539807113a2112c533821108c229dc22383430bae0c64aaf811f0cce562c35e8e0b1ccd118653684dd14e601c44e8844b14ce29bc28c8a650f0a00344bc835f1222243434a86b10b8a29ac06e83a9051e297c918862910d621c443687cd1112237440c8761092e1b4c92e86fb0df211842d985b71a01171626e844714e51706183952689bb137429285c089bb2994297889f111e47f42e28a7709ba0bfc53045c594ca0c348fe44dd80e2274417b80c92d3a1c2c3848a6d14c629c434584dd11ea4cd453745c1a94e17da174c78305d248fa0f6c8a503b247ca038c1ed00e229cc532852f115620e43c889790616203225bc15906025072174c1d9246d07b60388a73052229d4532830b2b9901c60f68a5f00e229bc0ad8a6505d225e418584b714ce01e43ed87d9219e225225bca6506160ba44bc84b71e9217c225bca6503da297c174897901b620dc41a87cf10de233c220844b249229ac5348a750c4a10ac3c7841526090e1e10286b106224d72174c29114ea01c4537815b019a0c2c82541ed80e229bc53281ed0c6e29b20f6c4b7070e0a34532807114de243c53b879b0bb6170418a8a6104b20a3c53a89551066208c95882950b8a5394b8586eb14c618ac0f6833f0bcd07b647681ed243a1614174462b80e229bc53294a70bcf477c53645c5870e29dc14784b714ca29d44aa882f0f1e01c453785c1062a298435c835f06d61464064967f0dee22c4312844114d5170625b85c086772984064833b035608c453145c182ee033427dc14b1d6912de1c38a6502ee0bf4188975714ee12663608d9e870f2994185807114de299c146897914ca056c3ed87d710663d241478a7480e30e1c53a84b714ce243c24c8a7701921e6c35f807106d61dec1dd8a79089a25e42208a6b040605dc53294a32eae077e2df8a6880e30e1c53a849914ee12dc533844d12f21104535862501ba146c10186bf1222297c1b28a650f1e367c17e8315101a4b5c9ab8f0311aa298441b807100ea159c2f1815910de077c9e5809f263512de25b897914d20e1c53a844914d6084c1e5817714ca08141468a5f09f60bf4bab976d256d13ee3c783750b7e20dc53c886f2b2a13ea25bc079070e29d40bb8a650f1e12dc52f862701b639f4978822f05fa512cbab44b7893229dc53294a3070e29d43c795c714c10e1e24c8a770d7e1e6c14889790406112c5338079088e29ac25b83870a6a078cad783a722a21f1c43385e6896f0a444bc80c90ef62514b5a8a5f14ca0e9c78843878522035453484470192112c35f879b0ee233d41c3949f0a8e1714b2091772e22582c12c8d60870f1bdc26d829112f2111c5358a6908ba130453883ed096e0e1c44944998932299c2e085f1889629d22e0c5c114c9179e918828f14bd170624c8a67088229ac53486251b8e231a2dfc625120513ee9198a70893313ec24c897889f70a4453a85b914ca12f618891f88933032c53243b18d56297a065c20300f21e2c18895c925e1032630f80cb14ce13ec53b83b114ea0a44317863112f229ac52f80c913a201e410191510f961f1c3eb8889226a12f4a2c88df14c229bc117944b05fa0334a9740c9876229d43188a5f0c5e29ac14889790196299c30f8773019229cc24c8a6f071e490c4388a6110321efa24cc3b128ba29d2064c3b114ea18c452f862f14d60a444bc84fb14ee032c533861f0ee61e2493884b51146227c46e913510ce237c918822f07a229946bc80c8876313ec53b80cb14ce187c3b9953f11a621bc2df89790b8227441d890cb09324f2a2e0c5bf12f213ec53b861f0196299ca9f88d30f9e01e410185c122a2036c6da45bf89f629dc0658a670b72187c00689d114ca08141888f0089f7032c32d84fb001a115427d800d0cb618ec14945a181ba454444287c689f713ec32d85a10b7e18cc06a81f5086229a4b6291408b7f032c22a45a189f6196c2df8a730ef21db43b38773121e11240fa8a69022a0a348638d95228113ee3b387730dd6274427d85f10ab2152432d80cb121e03340a586a910ee0454534960b0b4113ee27d87670ee61bac3bc876d279e27440658a67019a052cb05945e89f7179c4e8865b121e29b4315800f14f203340a597170c9a13ec534464d8cb629d46fe8eec8c571dcc3b386ed13a2196c53a80cb14ce1de418a8259015e29845328fa912f1179e4e885bf14e6032c53387670ee61bac066814b0a66582ca2f8435126619fc5d745bf921e149432684db0b7e29d4404862d0c561de43b68773001e179cadc45bf8a4a16fc4e8800d12f2082c3b3861f0ee620a4aa685ad0de520a629285bf06322742404cd8d14d9193629285bf13a200344bc861f0c9a29d477f85ad0632556a326c64d0f222992326c5250b7e274400689790c5e29ac06e863114be082c0658a670c3e1dcc41493f3093329bc1d392b485134ddc53740cb8ece1dcc4878809051229d4315862d089629cc0658a772b823e3c53682fd001e37b49cb8a648197202424c800d051229d42258a73019629aa144ca6d101200346e78a7301aa) (ReplayFast.packedGroup 6 0x3492355c47d27f5193634e92fe8c571d94b4146218e661c9c9fb97588c0b51845fc41b59d9e06d22fbc5730c0917c65918b2513122c2c6548b2c8bcf329c2c595f28baf15442a492932bb91716aec8dc91d92104476145c18a32145c61c45b7889a0a4a270c23d052513761498285850a0982250c74506d60ee224bc22105260914b1f446f91320e62230c46108a90fbe32e96a0824b049408343b9ac2a1d121b5c7070e0a4bfa1b4c7730ef239a4af68cc8851300c49a8938e81bf0484014859321fa21cc31088ad0bfe11bc1f780df085506c60f89762802b0da41b58585002a06c464c86650b0e160c2a582890c3a116c22a82110f2e18ec0798535018e45d47fd433ba46a2cca144c14b0b0e160c84d8665002a06c412483690b0a326422a974b0b06052c2c381e79f5a52520d8c0150cca0a4c0d880150cca115414481e70b0615ec378950883cf079c332861d0f2e03cc31d828906d606c400a85870af6151c11d8e9325be098484c908526964e6c1dc85072d564bd2144c36b03ce06c42c1857b0de2005433282110c3a11543cb95950c7603cc29a828906761382144c2111dde5454a0241e78cca06c400a845a836306c4b5985830af61bc400a86652d5a110406a81e70f2e465c2c2857b0a9210042c186f10b6d079e0d896b30f2e160c2bd86f1002a1994b56853503ce078438784410b0e15242a3960928a62044008828907be0f24130849d22550a260d896b30f2e160c2bd86f1002a1994b56853503c2079c0f1870f0b0a152c1f484412d66514c40880190c1a58243969195256e554c3b9968e8363160c2bd86f1002a19942c285870a960da41b5929b2d5a115c387872d0e720a241f483b9012a0224047821503610ee63a783f504965d2a144c45706d60a241dc83b7092e09821b4c015256506c6396854f0a9606c4aed84d7086610c470995a70942536a033c4fd09ee2d3a00ac1190af6160c00a800d00ce02ba00ac0150cca45d400685870b06052c740406786d21da418d401581ee003408a84dd0232160c057800d0296161c2c1801506aa3a0200ac5870af60464130811502360a342c2800d0296013c07b84dd021619942a7854b0a8e1704754861d0e1617149c485d70a1a019c36180151c2626fa2ebcff5228e39222e2c445238241bcb3680d925921b2ca6d45c18b0615ec3788115001a16142dbc085128e148a2d9c6f1083d13762c285870b0615ec1b48d0b0ed24cbc509831b19f6325224bc23b2ecd11868bf8292883f280c04240c7818e14321ebc1bd00e10ec639e96d887531e9c97a92c485130f7c22d41f3834a47920efc65d2d8903269c88ba080ef1304b8140738a6a1e7422a407180e629b426e8a7300ee29d42258a6714d201c40ef926480e301dc53a84dd14e601c44e880c914ee111c535844b14ce0e9c1d48288819329a403889d1001a25e40648a6b01ba29b426e8a7300ee29d42258a6700e607cc0ef9265075229bc95b8a6514c21e2c4ad41df90ae1f4403889d1001a25e40648a6b01ba01cc0ef41f394da1374539807113a201dc53a844b14ce0e2c0068979019229ac06e8073074e0f5c42b87d103bf29941048102819301dc2e28a7480ef01c44e8800d12f2299403b8a770192299c18681f2819301c44e8863f09ba077c539407780e22744006897914ca082453484dd14e6084403983b10c0229e4aca8a7100ee299c2208a6b22a20fb43e38867244d01de03889d114da1374539821114d20ec43008a792b2a29c43cd8a650c7e01cc00689790796115403b916914be35cc99a8a6f08be377412e909c80ef0f2c53483b10c0229e426e8a730f3601c44e8967b14ca03242d697132d3a0c6403b8a610de21bcc98b965b05fe40621d8ca6d09ba29cc03889d12cf629943c78a690c7e0ec4972864914d616b42208a6707160c64378960b08c21cf483443b194da1374539807113a259ec26d800d12f229941048a6900e6233446988530f9e21948a883b114d61104533838b083e0fac3a783a707ad077e04a8c9100ee077a19dc23b25be421c8d4407380de01c44e8800d12f21374539807314ea0cec0ef8a67092e29dc2d98a6f280a0bf40f98a648b6701cc53a806f14da0cec0ef8a67092e29dc2dc8a790d2a3ebc47088cf14d21804324449783be299c536807113a2557cac5846194f229d4534861d1b0d077e53c807113a229b426e8a730422077ca028f8d14de3244530846114ee176cb18965f08824744adf44618d2a01c44e8800d12f2170453241df94f229d426e8a7300e22744006897905fa2994104844103be29aa19dc06f00e629d403b84dd14e601c44e882110626410a0f9c6db1e9101de536807113a229840f9831914ee299403b849714dd07ce03889d1033229b426e8a7300e22744a028a6f03e60cec53b967b0bb6141c0fa8a6714d229c473d838b08be417219dca6114da01dc53241f394da07cc532424facf61d0437841f389ba29cc03889d1280a29bc5308797042201dc53b967b2ca21bc4b8981f30336250c35e93270e82059419d939304c101de03889d1001a25e426e8a730f2e0c1c7a48833111224f48cb850714e101ce536807113a21374539821100de00344bc879d0896299c039807714ca118453c849714de16cc2db8a772cf6093c2eb955f2e2607cc333958b051e5a9402f45b794da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196608f86589c17047c70540e1823e0382788c11f279d3c0e08f9538828f047c0a34eef823e54ca6a5c11f1a953bb608f95149dc3047ca874ed5823e4f9a769c11f27ed3b3e08f93ae80c7047c0314ec7823e4f92761c11f26413aee08f911e9d73047c92f412f823e04ba072c11f01c93ab608f91168f53047c3d446e3823e1b8a374c11f0dd13a9e08f91109d4b047c882477b823e1dea0fbc11f03ed3a8e23e963502f2462a053c00d014e466c96781989bdb122c6f64ea1a31230de08f94bf186d3a4e15782c71d5a3a941e68ea69d0f0b2477542338ae608ca73bcb23164a4f4c5934e698406490272dc3192ca1393609891ae94c3396c08f8e4d062e1b0472f971d0d3e0bdc340800d00361ea45304e4d85ee39343408e690d5139ce01e90da9cd315f464183170d8200346bd8e829cbf09346414e5b990600347414e4d8d82320c18b800d1e963a0a724c11f0f360f2c043825d0de245dcaab960b07fa40626d9c2090c4a03746d98f4884e337e47cd8b0881d7047c13a82712d8e002400c80eb22150b86aa085b905c120862b688209c532774710c14b1d79384e0fe81ff144e00344d440af823e024c0574a3d823e2eb450f49dd827a277451e4329865212a2707c11f2e1914de21785369bfb4d6488d91be9bef047cb7a4ded89123baa6f4c3cf28c5373e72884310a0e4dd26e4c01510f5043608680d497eb047c0574b73802a185a3edc30b16150536025814c8e3f047c5fa42ad85820ab41618e7e830b0c2c09e818521210d7e1af836516e5058e0b1871e8b9f080c2e787da9b8f0cec0384db5a04a40fc6508f2c9b2b196cab74a51abca3c820b5c16b249628641838a2a82d705ac5284829854e1e9c00988291ced363604e85e12549361e94b93e29aef15b49c74baf975e54946f449a5868e2692390c579006643243fd884511ce106c3fc91090f861fd487b89530e424c926b9c56b2539355602a802d0ad616541e986229a5317b49a048a7997e2872390c1fd083645949ff9323264a588427f87810e4242544534d2585a60af46fb808b1c51346e92f86f29a2f1e3ca624d0b8da245e2338c5710ce1342625f83f49a030f4c9bf448d891a391a38ed02320711a1e34391ba891b39cc38e8e708903121c2468481214133ee0ff912099c7580c769848b215521ee2f6887a86670f4402b83328f7f12fc72887be99bf0dec6944cd5969656045724cc1833e46020b1c75102c532c62b18fbf2a661d2a48ec681123932b6092893f20fd1636b3e90e90012002c66a4125a11a1054737908d081a419c023811f0b1a0494773458d8b1a4cfc64ac2d3215d16368468415081a16349bd8e568b1b16348464829ac9a446c153458d905216347ad4829882a43048768e1c8fb314c439985128293196c22d4125905205240938125255d1dd63b987748e5b3554b2540838ae6020a293c11f0fb10896112872c89cf15c429341f389ce07ca4dbc5db136d323e08f95aa8fbb1e5c3ee48c78ee6231a0d8c773036103b607695bc98e74434692420184023ee2623c291174d1496106852529ee0034a464c1da77631ca21ec773087914ee2b3853a8f6f1edcb944c138afa5cca1b3c5e92a9506ae1b381aa97f31624b6047758eea5622052c11f014926de18c9630917315f48d648878976221c97347dd8e1226da267c0dd034a0fb426787dd10ce223c215875b11712fd65d68272979f0c643784bcd8ba634225d7c1fb03fa07fc4b44ba7802a22f25d0d28f04c116de2ed865f0b6e1ce43cb87310e1e0a345d345b79742197c2db85db174f039c1494ba1849a197c2ed857b295a22f4146939f0516079422b8535171f5dccb564aa18bd218f21e2c4a9094e16941e24a7994f21e243c58bcc94f330743c88bce94ef311cb7c4a75961a2b646e98b3894db29b42364a7385a641d2538d1772ab617ea276d34d097e15646a28479220e04ba107c04523dd071e12e820e8107105404e9537038e178420a828909da020a537c2591ddd29b668d886294d70f4402b802b072243241d588db10ae080c3fa878719be57aa534c5852675299e02b8cad2631299683d8ddd07a242722eec4151dad166e2bd94f30bba166c6714a378182268a41fc30b146d01966d4974b00ca4c423ddd1bf05e9007e41e8847107e43643dd801e94c70a446604a618ac61b2612086c880ef084c03b94fc94bf1b0c23b4a0f801a11524e8c25d0331272e4e591b3135926fe006829292f3201cad8495b8526251613f8260927b017c494d0ed04c1244614a82f68947128c3bd40c7a30a031a487c5ed2bed24360fd81ff13e1240e1b1835f15cd23d61138c8f0166405a476d1bb182523863b9876b0eca001c00580c8918f1d94172951886d70dacb4e48ab8bd6407a44cc1e503e2065a077c019001209ac0774893891e3b82445c41b29dd22160dc807090ef45e467485ff2632222c65848738b06561ca58967f18fd215e2b688a907a2345a429c56d07a2015c1c8484f8d825c72414c00d01a9204600692ae90130944129824521da017a3ecc84f031e062405247cd9bca1f2e83583d3215d1efeb9080191a951e0e04e926324d249523bccea31d423edc75c4771885e0fa23b4cbf5061a0c2c5074761ae9e42a216dc2db171e2e9a396c6392a051bee00590ee8ddb054c3c985c90ba235da369c1012d02) (ReplayFast.packedGroup 6 0xf641e590df08de0eb468f446f8a36146429e43ad875a3472234c3d92b150fc6089804721d21594ac583d9116e4b8486f8d4d190a350c68e8d0b0a4e33da089c569022603521d7c255198d044e0898115073231aa089c11307320fc40168d4d2bfe0eba1f8c115192d0ebe08a8d4d0aea0e641d78ca51946105c2378502822734342b48d4d0ade32140168113196e16141f88469112634cc41e84bf21fa44e4431842f1a390fc61e583cf07a6347438d8d428227321401683af1a8e353449883cb079e0f4c68e8d430b3a324c699848307e2349caf8842f02261ff2498cd4d08d2324c69947fdaa62382a38dc42f143a54c49ba853301c116161d78d4d1a8e32dc6938037091e0fc22b7c10d0ad10fc61f89137289d15a664f83999a9a1ff42b4803308361c6c69989310ad235343fe856f08363c941cc8c2f1a4d0e66019856f08360e64421889b0b0a34ea617c517097e30ba2b4cd4d0ad2344a498c5691a9a24c461895ff2c0e562c6874c318ffa15a46a68c3119ae344e68695a32b1633c666382d3196d335e2478cb70256106c1c4856f0a36335c298869b21ce349c25f8e511a95335e2b7851b0a2e145462096051a4e439c38c8512986330c468680331a66106c38d4c31a66e34ca5b9c5190a2a30ea1dac51b0a320ed2498cd4d0ad21224afd958b1a191ff61d78d468b0b10742814569875e351c2b485851a1a0f846a145858ad235342b783cb0a3234341ec83e31a3a32141d6893110a233dc3fe82511152331a2b4c3cb075e00cc2c285691a8e3474426cbdb135115a62b483cb1a9a15d46f983af0a36145c28a884d2bfe351c69384bf0836309c2208c40909b161401983cb075e3534819883d21fa213420d8d511a420f9c4318c8c909b145442684411861213628d8c228b0b15a41e58d4d0aea37cc2c283af1a9a146c28b95ff1a8e349c25f841b085e309a2c2cd4d0aea37cc01983af0a36145c81988431a8e349c44d841b0a0610bc69d84bf184d15a61e58d4d006611a469943afa6f6327c2b483af07f317b45468b72875f35341d78d0d0aea15a41e58df31a4d0ebe2c28569075e21ec69343af87c20f641e58d1d0b0a4d0c28d851907f20eb41d7805719110fe6426885d07f22f4466b4c6b823231aa2b4ccf1241e4dec6a685691a1a15d4aff8f25193d15a66a6937b241e33c42b48d0d1a3a327c2ba8df3079e0f34642825d1a8515a69078d0d1a9a4dec2b48cf11a26327a6e4c6610e6e1872329c6532959344e2ba80151e4a120c6998cb70cca1874a5687371db933c66e48d268ad337246938d4d26f637249078c9f19e215a47948d0c8a0b145c28a84130a0933c664f8d1319e2349a689c48f1a1933c667885751e4933c6689865d0af6077ca5685eb2c661b8c1658cf09e53123c792c40f07e644dc8c34bdba2660eb25eac79b11fd2f4e9ba8cf50a623b025e8c665174d1eae23581210f552a3628d85150896110c5a24a2788da439427349a98ae24e2a431c51b0a32015c1e783ae87e310341f847618a3611b4afa8862842f41c410b90688eb71d8483244bb90ce223c216875b097507768b992b504221e6c794967a82fb14543ab851717ae2f540be8a27042256547928bda82fb146c5e8851517ae11045e481d103b607745468bd3027e05f422489a882fb01e4734923902f93c963ae81d703a22a348b88bd29b3335646c7841b1b313c7678e841b1e493d0ea158f4288eb3b847fa843908aa18c4aa2947108e9417632f859aa0b30824acd505784ba005a7d8d6352c9e0abc7d88eaaa0ab0c643524659a29a19647aa8e669c8303841e149a5934a25ea66cc0e119b134961f5864e9277293409e8abe91d30a3456e466f86160bfc50c45b58ef61c247d7451f91d24cfc2e240df87da3b5a014c20702b61ac43c39457251a48f4451889f00ae2374433815b0d62081c946927f0f0e415c904851f247a19bc2da802901be50ca195c573240e432211fc241047e3efc19545aba4da16ac65842bf80360a4c31c93a2850f0a1c14942bd857e0af4ada8eea857b0af449d44879c82349470843218f620c840d18abc890301c40ff81fd130d11fe24084871dd611fc76f47bfa32e426208fc11f0f7d346e08f8d1a9963047c65844ed823e13b203bc11f00ed128e08f84a28cc7047c331459b823e166a825c11f2b952eb608f8bac8bcf047c2f34621823e1882084c11f021121ce08f88728763047c1d84d7f823e35fa6c1c11f1b05412608f977c9177047c45d43fd823e0ff2063c11f018d3f1e08f8fc691d7047c4754af3823e2bca195c11f0655411e08f90d0a087047cbb25041823e5cba81dc11f2b853d9608f8f64925f047c4975039823e525a155c11f055540b608f9656a047047cb4b4b7d823e2df2198c11f06613b7608f8edca03f047ca3b5017823e457a67ec11f19f93fd608f977a9fdf047c8b3443d823e10f25fcc11f17f13f4e08f97449827047c6094fcf823e5aaa45cc11f11713f2608f97409f83047cb904615823e18527dcc11f2b4d0e9608f83a49f6f047ca764faf823e4ff27d4c11f2d153e7608f8fee9f33047cb814f93823e536a290c11f0a413e3e08f96e0943f047c50f4f6b823e519a7abc11f27f13d5608f96a89d83047c7604f4b823e5a927a4c11f2cfd3ca608f958e9e47047cb204107823e041a78ac11f26dd)) (q (ReplayFast.packedGroup 6 0x2ee64f846f0a2a2abc20d851b1572245c28c8ac707f203b4019838906f2044c07b80bb0946116c1a583cb2ee60edc25f8cbd1a6a348468a87ab075a015c6a883e71919128e23785150a362ae422184c687f3128c64f829107f1128e237851509460034262844509562abc263caa307162afa255c4a3001a131428a84ab167211bc64f81130832120c4e38d0507f64eda262c0ed08de327c28d8515157230a45228c4f083204fc65c44ab81da327c0dc81bf1971128e64f83f98a2a07766f58b3883af327c23780330a4e349a0b7c66b0ef503b62378c9f022603b40b781d7081e106c2418d2d0e7a144a0ebc16f0a2a2ce20e8c38b188105be64f851b0a2e052c00684a302de272455b80c1184d05be251814b042203b43ae851b03ae07443ab816f08960d2caca8aa7184645c4615416f8226052c108816f0cfe463c0ee95950d4905be08980ed0296128c09c816f0a0e131c1fc416fa45e2534268816f0ed645ca251c4a30882052c07684ab0422044caca84c5098f1a940eec6bf03b9131609c81130d1a1d740eb81d10eae146493d8c2d2c2630fc9178bbf290112ae251844701da11bc64f840f0836120c69685070c39128e223814b042200340768c9f02264c1c2b493352cea45cc21b87650a6a5c7c281859f198d120e2378c9f081e1064695434b88de327c089840f0836106469697731a5505be089868d0eba146c0eb81d10eae14646268ab518aa0d2c5e040ed81da05bc08981db82fa1a94b3d814a82fb46640a540ed82de05f44e381db02de05f44e3842f01da2dcc28a92b7174903b62178433086205bc0be89c716e604e423783890226145424193070996133407683fb12ae131425186bf1d4e524401e84aa898b14544ab8b7302264ad475d8fa50afa12ae3b88e6717fd128e28a8c4502261a340e8875719b628fa241c42f02de05f44e3813916e6044c346851703a21d5c28a84a52c36129cb3a876b03d213546328cdb14a50ec6252952d094d05f608985ed0906160c0be867f231e4c1c38d84cb02a6148485c94ac82fb044c2f6848302de0ec40be84431b61120e2c187310cc2184a0bec46f022605bc1d8843102fa128c2f6858309061cfc39281530a41128e28c8515098a30621d8c5ed0b061b1c30d417d8226111c6d8416f822605f4218842f02de110422383b11a52351a1d8c1130a623b4c68e865d0ffa350a0b7c17d022611bc64f85170a3214540b78c3b18c2131420d83fb1832110c255416f82fa10bc218816f02264e0409c846f193e1a340e887570a2a5c14b0d96750eca0ec46a3841b147e2e9466d8c4482fb04e40be81132702128c1fc816f0d1a146c0e887572c3659d45768b4919b627da251c3f919ea54c429e85330a62131c6a28e51094514f6089846f193e146c28a93751852106c6a3873d0bda2a34b0b44c7822654c43068cf5067a11bc64f868d0eba146c0eb81d10eae14cc298850701c23b04b598d470836308c5538bbd18560d2e1a5948082df044c9c0816f22360fe62378c9f0a3614646298c4d184a0e2c29e8c0882df044c9c0846f0712145c28c842f095a0fe4262816f0b820e2c62c44c58a32145461d838b18b505be1e59381085e12b426283fb098e10cc21885330a62141c2248cfd28fe4e440b792c30cb10fe60899381085e12b42378c9f0a2e146428a83f9182e30645fd83fb088e106c255d3411a8d0fe60899381085e12b42378c9f0a321454221844118765dcc428417d88de327c08985190a2a201c8c1884d02fa4e049cc90db00120fe4255842f088212b461d88518836351a255d531080a18342a4891d24a50fe608993810a3614641fc911b18110fe608993810a2e146428a8433085e12b460b8c19098e14cca3f814a82fb044c4039183109a145c28c817d07f24bd44988851182d0fe6255811282fb044c403918321b600243408893231e1b2c0be892f0226201c8c190db0012224c0be8a5f2cca271c0edc51b0a2a30a20bec113100e1a048c18893231e05cc365813903b61d5c28a8441254645741fc8117138e28fc6c3817c938f11bc64f841b0832353a449c5170a32145497a8931085e11044e3484d909a044c237838923061a0440390db000e002401e88930d822734354870b0f265a747db84310809273608985830afa35441e98c8c91270f2c34092d92516329c2c18ced1b4521361e5811308de0e244268c9f0836224a4e3c4ad18c124c628d85170a32446c62848938226460c4038893095712ac00490da89571a04403918f0d9605cc498842f095524c69ba892f880a3dc47db48938a36145c97a85c1184e214621784ac909b0f2c34088072702436c01e87fd1cce446c29b47fda9324a2c6e7892e8e3719fc643465d993e11bc01983cd1099167e69387611a8d161606089ce88df3434089846f0aeb0f2cb0542238b3e088c32e87d50bda193482d456f885e01845e945698a2e146456285c10182273229ec51b0a3211342208ab5184a03044e3446f88de3432293c3f322324d22237c5270a7a43b466383d90ad221442378d1c8ad30f84af08d428a7b044c2c493431909149eb0581128a0714cc81d4483a6d6044a1f8c3cd075b2f6c9b6439999ea14c43bd41138732327c1d681131a9a43b467843ad822a044c97090df07e243f4ac583cb07b20eb463e8c88875b044c1f890fd2b16) (q (ReplayFast.packedGroup 6 0x1bc202dc05b087d14165c190151379123e746848f1ebd12ae00480112096025a253c77b0e1a3f0223bcdef1d22105474444679eba107470c443b8056554220fc2c71d0d0ebe8898d1085df0844a3f4287a6ea1c44285422da33a4c52113c68b28b507e688e80f4821304f41a68ebc820f0454084868127660034084828d020e0c6c171929302361c7a083c00d02120a3418d82e5020e0a4417e8067052a1a341138549045a1e5c2248f9b29e2100403889f902961dec76d890d0e1607e2116c067001a08b4a61814b07ad08b6006918300e227e45448ebc844f042496c41f9aa8e14f2084c0670d021b843c983150211041e033868129661e4c370810702130a9c098801916f9041e18a94b280cf1a04033822d0212041c3538095083d042612c81078e7e1a04a01806705de08b49458ca7020e04249bd87410d1a089c172835507e2196c7938fc7062607e4549828687533b24766841d1bf50a1e17e833f052a14f2113c681045a4a2c177806707d2041c353858b044e1d0439a873f0bae098411d82ed1b2a0fc2084c09307d2046c085844501c24da40fb4107844e1d0439a873f045a175c17780670d02500c3949409020e1a04153801907524a2c08483e923ae04cc1d741098d020a9c00c83a90f4e5024403810920860f7c25341098d021a9c2c58e6502660964084422d80ce1a0428286810e6a019c1778287054e002c11687290e7e1a7c996832308761e9c3a08807079602544fc86aa88770a9c00987a728124c7c11383e91e22158c414906f0bf50a1e34f828700cd0bbe03386810b120a1c28b82a6850f1a04112c6a70d820c542828a1682133e34291852080cf1a04084869f050e10ec394873f0e6a1d04084869f050e4e4411282ef001a052ca7e80f70e32119c03889f91dca3a347748e9d1c02545c03395b288cf0454177443b8d820c5412a8a1685df042434f87350e520a1c9c88681044e12aa112c6810646119c00c8224850f042434f87410e521a0439a880728120a9c3d383a9263e002c00983fd21d60a1c03889f91cee52a412e945e850f042434f87410e7e1a04153800b21d60ea400680d515260eba084c7410e7e1a0408483a90d4e16240a8800d01aa2a4c293415186365422084c68128061d0421d828707e20b9417782ed25b215f42c4858b08ee0544084826101aa598c73984770a2a01c459181431ced145679a907d28be06ec038410982120982143c73f0b0a145406a843b0d02500c3a092d90afa11dc0a8828705520064732813315fd0a1e3b983230cb60a1c1498d7900ca052c4fc945f0be1161608c87350b0a0a447ab828d001a0a4434094030d4e2bcc2c48e67284a0214171811b1d8d161621d843529fd10ee3a087350e7e1ca434082270d96446c95b83f1026a44fc78885d708f2193c21d858505220a3431e45858d960fc495b911b227e1d04340813508f2193c21d87290e6a3b0439f90f300a23e8ca2a86a70b16089c2eb922101aa3654861827913f2380474e8e9710163a322b4c7730cb60a1c908453d80e227d4586813d10360b52083c10701a90ebe0388b0d166e2ccc1d783508a4f2bdc0388b0d166e0d4459945219e4240348088e390106400228dc9eb061a276228ac6810a2a145c154451984c20a3cb5345158a2a145e00590dc8a2b162434082270a2a204c28a8681054e0c8c2c494030e821cd4394822727220fc472792fd05da418c0a88d450c6a0a4a28ac681054e16243a087350e52089c85c93910bae393a282c5db251513e6abf845689e30a0413744d18cb61dea266c291003642e2263d0dd00163332262c0e12991130e13c891b0c7112ae31c90b9052502ee05d9044894702ec45944a1817649ca245c0bb0fd1120e05d893488df02ec3f5446b81761fba1fcc0bb0fd90fce05d88b087e31cd4394877a87cf3a9c6fb43cd8e4e1dea1dac7930941007e02a8595003d017602e92c2875f2c3417f8aea875b580c6718ded1dc90e4e1c98c1f154613fc607439389e213e460a4223878a0f0a10bc2170eb5075e0638cb483a315f47698562815302a465d411387be0184a9040ed8ca6338430a8ea70fa902ee9bd8113193e11bc07681d10726347405d8cb7090a11ac1f888750f5a350c425884310c60ed44738c85199e351c1f382228177044c0e881d7017614cc1a58d328727044c0e881d7017614cc1a58d33022602ec0e8842f03ae33d429885332a620384760844b2ee60f2c076846f193e32dc6a3841b07250d2e25f8d4511d5075e0768cb71a76075c2378c9f083206ec55441d788de075c2458d3a83af03b465b41d19a4e07442418c9f07e6217c44d80ed08de327c69d8cb7091614120e8c0ed08de327c0e88cb71a4e103c1f9885f0f5a075c699848508d5075e64f846f081e0fcc87f883d0176141c29884c10696350c33481d68697130426180bb01da32dc298853308de044c2b593a128e632141e583cd1d5a34741fe93ed0695075e64f81130afa35fca588d470ec20eba0e8cc9f08de0744693840f03ad074608981d10e8214420e8c0ed196e0eb464f40bb8a2a145c05d846f07f2306c0e885170a2a02ec62e43f98a2e145405d8ac90a36315c64f84450b0a310205dc11307f202ec0768c9f0a261d0465b83ad8372340a1a5c4c1093a1f643bd40bb88de146c28a8aaf157202ec4bf8445098d) (ReplayFast.packedGroup 6 0x24fc7fe810f0fd233a47d0864106f6009c2b3859500aa086c04d85e3254a151466190d7036e069c9914425a002165487e90d90b6209e42128ff3127e3ff41bd85ff26ca560a212c37926ca109211cc027016e17f4679853f04723fcca52937f0c821192212cea91f4108e6800856700aa24fc7fe82390c824e74a1e88b70c5231b211cd001127e3ff467982390fea1de211cc5410a7e009c02a90fd21b217fc98c82390b62560c0b0809f036d0fe61e883d31ffa24fc7f94237804e400402a807d11161ed47f990fd21b224fc2d88ffd0bfe560c930809b10d62224212415d884e0df42b3859500aa086c67984830a8a1fc445787c110ba442442288010c0e4e8411c86411fe61f6c71c8027013a08dc2369349000a1fccaf480dd085a07f40d2815d07f221c2241c4270ace12543208607118a21149d08482884f10542138e38892b33cc23284839fe608bc2d6806f125111962ca83d322f611948a14427881a1f6c7f942378ace086c1e88cf3004e027420a82370fb2038c314842708f622dc45f917908ca182a23dc66d00ae0dec87e90ff0f42150c98c95e9023a402424a847a88cb1abc37c868f0efe0fcc9f74427882a027401385670436164c02b83d106f6337c2a292a5115e4a7c34987b50f7a2174400877f19fe579c9a495e90472080c0d086fd0905109602b90fd21b2150c98c9469047108de04e84150fb2109421380270436164c02b837b0ace50f42d88d75046e190c402880321b220040af87b90f86218488488b7115e33fcaf393492bd2182c8bc86b508ca080c0d086fd0966221a3f4c60d1d52108c7e647db810a43023e2c22b012636e41e5829101ee0f7407383e11ffa40447f98057022a222c71c422b822a38e480780931b720f2c14880f701ce40442b3822b1fe65294650943f22623c82115d00f012636e401383cb01ee0f647fe805700fa08ac3fb8779915243b479047498ae63fe2363ceb7201636ba1ccc4410731197e01c8d70806f00dc01a94228bd72274b7d84032af258dc0fb45b78aa23502286d43b1c4113e675c8d5289c3030490f44dd85a6107c80944a59a5e54da111c4370445075e0eb8e8089432fd4130440b8c2e115c2f6874e81cf024c222861d09420f74073965108165384a6440e785da045400a86170bda0d9c4a3816b01cd128604982ed07d2005430b85ed0c3a0bb41b385b7022a251a176d0ed174e05ac17684f905da57dc2f5844f2ac2312c00a8bf51e921a9a24ec4fd15b9121e5c2956c85db312c87a95a9089e1874ab08367090e003408d810b05da47c41eb42ed8e7e3e4cb2f8a0305da47c415e42ed85da1432243c3e118965584487816b09ba30ca1d8ceb91e220fa21b3c36701265dcc5fa8367001a052c1b391752ee60ec42278ce1090e095474044879b92311c0b5850b1bf200543298f23012611141f4840b2cbe003494780070016245415486cb14261de2205c261051a12721d8d1f121da3a021b3c16b08ae5dcc25080150c2e194c2f6965f193230cc15fc0f3052505ae225816b089a0d9c149824b0cbe0afa1b3c25902d50afe22580152d665d543cb8f3082d7113425280150cca2e9cb59976f0ca621ec670844f0c2e1e5c77783670e7e1d0c8cc8535052607840f29453092e0afc96f86f10d9a05ac1ec83b082d71bc41f486831c6605ac6e3848686cf5acc3cb844d002a199430b8eef089e21ecbb78ba7003612941b3865f0e9214d420581e50d8d102e8cc87970a6a0784a29918108820f2c1308e8309c20f5c8e8930707d25324509840b1996551cb3943b1a0920ec232fc44d094a1284bb986f086cf113400a96b30cca194c5d38c99003633847df87970c2e0d9c45d8251089e0afc0f2853526e247c465a456f812a199a252c65f0af6129422688bd2d8a15bc29a81e50bcb0a4c12686348adf113432f85db0941129632f87970c3912768df849d1bf912865c7861c883312a425281711b41040e06d810323ba49821efc573051103161ef856e80670274aeb88470f8a031441e90ff21b215ac01984190b2a0154680943f1c1a3f2c8bd895d0f0e03e40ac86b30c4e128425985e507ed1f6642d85fe8fab1cc43bd46c9801a006c2a385510d911eee0a58eea8f5b0d74193959301aa391a3d5ccd125991d8699b8a64805b00cc01680391ab11d760a0814313b50c465a489f706222c3a3add123079216943dd475786160bfc4f7471f82b65192363c5872e4a125a35cc7270e661dea355cb6d140e4cf2348c25917e9191e334893c8b43056c10180790b41126e17e91fc8307056c10283050d72255441987d71112126c0c140698632003422a80951b3e14e42ed965f238a474403483e88c8b0a54b0841638f02191c46e81630daa23c43af86448c8f1e0446688ef0c8d1a2eb088a5f245d1986aa391fe8cbb36048c88ddc8cb317841be90c906561a443fa4571883600cc2b887fb0ff21f0c4229109264a235c27f96208c273ee48dd45d78ece1dcc77796c48b33175c22485988baf166408a82910c3e16b431984312d8a4ce48a0800d0522334c59c954d167517065af91ff16311666146829129e20e7408a85c10b320a4455080d922811706148861f0b5a00344fa8b3b161a08142cfc30b1e011616b0d867f28c1011e02390df2d1114f63ed89f28a431e2c82c45178ed61afc1fe4515a62e)))) (q (q (ReplayFast.packedGroup 6 0x1744374446b888a37f41f44465a9d6407a231c79b0ba23a9c80d44598862129a013c4590056009c70c4459812e359c013c097004e00c46c942bf8312063c0fb402d805a4e146c780271c29025e22c8441088e0464017802521e60afc04b445988b2052c017445984b200bc22c812b024e004c08c801b004a3aec21c84332b764d142329177275a589428e846288cb006c213446388c639540188f3c88c700e47a944618aaa109c8bb4459805e00940a7405d830e017204bc0971d76049c0a7442d8a8e154c35e8a16884f172460940358cfe3982017d517006a00ba212d70f06b9103e3bd917711721bba204cc3708f104bea38812e87f310048e4840287ef18c4317947087bf2c641488986879f2cec148898a86f327e43dd43678f161e1c58c41ef8f0a23cc0f742eb83464aea154d07728290a2630685f919f9099e75e8d5d058e3ac211ccebd2a460b1c1588f0a846f021c50f405b80c2016a01fc03f00920662115c68100ce1aa2107c0270ace3632101c00d191d07e6235881504f5073e2ae854f0c2d06de39287d4834f55fc583415f818201c203fc07f02be1cf437881839426000203fc0a7049a01fa0afc15f0002280c39b872b0e7a5aec9c8415f8e86054c39e86c902be060c72f884e8307069c0c180a7117a0a4c741974b08a9069e0c1905d0e86029c0a9854b0c22161c7418293242246a413087732cc2023404381a100460a7c23041a1803203bc15441838d92029c3a181530e7a044c387815f8caa507a089c5db109d029e0af80010e6e1cac39e81132d7623fc9c8828d014d044e0af800d052200043a187370e7a060c77781131fda11249078a1302960b6c14686cb1eca46ea089c1830bda0a440af96330e6e3bbc2f485510002044c365855b078e4d2c6d480071741060e00a92e282270a34089415f85220d9a089c00d29ee0a4426d85fd039e295c66286aa821b052c75a80c58eba5c6a05dc14b27b23ad2054c52521f62a52053c00d00e2243453187430e7a136c2fe80a71fda11244fd8d5b060a2bac5698aed1f122bc2053c77723c21ddc7b986492e622b5456989ed03062b7a050c9f909f502160a589f914063ad2041c61d0d823e74427407d8d6e4f0203dcfbd037638aa019c01b0c7207e2000c0011b72092c0008db91eee01f4790811900f640442b9825d201e00cc0428ff301064de431f866b0ff21fdc88490f109ce4e748009019018a10bc03080a9201a3b0471c962d219a15c426584091f4102160428001268636e2041c03300fa3c840008db90232097403d90111fe600e49bc87f50ff643fc42280a11c7226a480c8455084610bc04140a180fa3c8404280011b72046412e8ff326f21fe488487fb108a1fd487f803906f200cc7bb900f0b2a01ec8088573043600ec6349001081a1784a2792630cb25ddc45687192026406433686a10226029c7248fa11df61162019c07d1e4200046dc811900f640441e583e31fe632840198e38810711b4800407b800236e4086807b00ff2f4433283672826115203dce39000236e4625807d010a59dc43d825d00f6400203ec00104a636e203dd00f1fe615ac8068f211aca0a246658489037e404c38d8fe480034dec00040339fe640441e58b952eee103420b87c500fe4002000c033201e01f47908e39004e02141268f7700aa00045e8887b1f42400404d826704f229a47f9840f17a23e847908ff30af2254c07b9330800300cc807807d1e4238e480881f51fe6529465083cb1c7200cc807824d1eee000407c80f700fa3c8480895370ff244243fa90ff0ae601543348219004e3fcc6b28379079e3ff49ad90010bc202741ef808308da45bc93183f70f42068431290e108c612ec465400180fa3c8471c90112a6e1fec3e18573004e00cc807807b0fe605dc80081f51fe652946b28de9000204fc7fe88a71d6901f60198255201d00ce050808502be44547f980bb00663ddc1228f2100fa4044454977705d610347fe8eaf2001057e05d80331eee091479080a100fa40440428e3919423fcc1d08eb52c16137205dc0331eee0914790802b014201f4808808507a20f4c1fc8ffd1fe640047d19115084629b471c40a1814240042d6822b079601f4808856700663ddc67982451dc63c847d082190056178c45487f50ff61fdc87e87b921e202ec7fe837b00ae164c1cf88db10a6215c2ff931910ee027c45682030c86190406e86b102b619d425140bb879624fcbbb80d52949028603e90110bc20df42d6822b00de159c0198f77048a3c8410c802b034e3ff41f48593014238e44548415013a1fd423d88ac8143015c790802b043201f480885e106fa02dc8878fa1115202841cf88530fea080c87b90fd0f42027c461931902be02ea0d3c3cb20220f647f9840d2eed01f603e8033226101f603e815d8cca0bb4907407d810a3fcc1e9887b20025ddc207937b1c7100ce2d6806f045e098403e815d202219940198ff305da568a019c1a700fa0574808932b1c72199402a8cf30ad6103c019940f201a03dc1b38326834f0f2c1e995a31fe501f6800808500fa21ec808407da00208bc2d6806f00fa38e4107826080ff403427695f12c6901f603e80f901f601fa03ec02720020fe402a823700fa10943da415d8bc2057203fc0270ace0154679900107f208e421287b5107a22dc03f89a91fe6) (ReplayFast.packedGroup 6 0x746336825b03a21a5633381271559074600686930e6a1ca475c869500364cc41aa828304da074234ac5db0afa4b649b146938bb61a92348c6a3161219f419c466d84b63e3232ac79d232d0996a4782648c9f082410689948c9b4fd458d46458e661a92319c6c71d69186e10481ff130100de01b8e848b9b5654a3045798af21d222cfc01b0c9a109c31985168abf0a4400d85cd1d4d106690583f087ef07f453e836c871b0974051416982d2023455682230ca907b61058f1f03da40d21b8c6a50d210b760a596531d690b560d1830b03fe0d340ac829705ba0dc43a887530abe05c203bc599021623a40068b110cd216b416a8a39149e290c1c680e311a61ffc437852f23d6293403b8a4885ab19a40b98b11040a23a42d686270b3d01de3cd86bf083201dc3bd40518cca014209ac1351da906de3d181b6847f193c1aa40518c3601420e7c13f1d7903a633694d880a30b5422d937b0d2203b42c18c4701260b549ba828d01d2003407b81cf0c3a3384bb98db11f3a0fdca568731020e46bc21f86e114760c6cb30823f2542375c1e390251b8240f44a3950500a253d231bc5951ae5007e00f88d08baf052c1d642d5802a0b5431b861d0f2e52b42eb8449051a411a31bc69105ab18dc16a88bd2afe115231bd20f0c370bb416a45e9a38610122ebc6151e91170651d870b294d15ce100910d2d9914363c986ed2d0913fe0a595df1d6902ce10892fa815702ac059843e844743cc761814f0256088a21ed34b0cce3d52154c2a906f105be22d814902dd03b6334857d01da175c33485db18fe1cc46fb43f78e7e186c2f4873f19021eaa151c2a31e0509f641b827d0f9e4aaa1b4caed2d9e2d22182c925123e0c1448342a385460fdc81c4345831e085211ac055270608d216ac09319310af62b990b683df277c5478abb0c6e2ad2073d0511fc9024e073809317ea0a440f787250e7e1cf41b48f492e7507be1488872807f00fc947417382e62d640f78a0116a22c6402391de83f71bfc1a241ef80e207bc006899716762f940fd8b6716322ac4880920c83f700344cb82bd167607f45a8817316b207ec5ad82d508822d1c06e83ed0202225c47b42d582e600344cb82bd01aa1e5c0fd8b5116b22d6c22f821108ea39aa0fdc2112b2907be16585c082e72d440fd8b5f02e628040068997163207bc5b2967b14c22bd426d807103fa011c17f836d106e0af40ea41ef963205cc500800d132e01c40fe8367087a2d9c55884ff241a1a5441981ef103a2d6c349835d02860c3432282d4887b05cc5008071042200344cb959523322d6c15e84db034a011c94341fb96a201c42798b19272e07ec1868b6483f705cc5008a6105fe2bd20b9c173156205dc1ae850c82e701c40b98b5f16a2511458c41738f2e01c40fd817716a205cc57a830101420b2c2868b1906360d541b683510d7e1c2c41b8b5b0ef621bc28381b328a610c430f879f07d62d1c8fa899682e70b2c0bb850d02e61b2c0a58b510f2e01c409e8b1906aa0c2c38583510ef62d6c28381b328a64bd421e89971676035415e8be51c0510f610980e508791a4e0388b6716321e140ff834916090b2e0238b18857b057c59d42b1857a0ac416482ca89132d542448a768813399c2659140825f04bc204468f95263fbc10b42ef8cce0ef4177468591be48ac13d41f383e61d6438f462d8f521c2c37a862d22b119b6006818f0312029232cca250cb1198e78b8dca8cb335a47598de68cab00645cc45d1a0523dec6de84a78b2a17421e6c77507990be625382f88ca31624afc406380c61a141214649869e47fa321cb6905fe0c345d9464195ee000231ccdb51c8d18c6a0b80008c43052caef8ebd008e261a30bc3192cbd0baeb9b912682e30d1c17540e78522039a089c315022501b60b8806c89e31af468d443b815613c201cc0390875175e32885d68c2307ec70946078b124bf21fbc29107ed17fe18986c88bcf3ea42b145d180aa232205ac18b0169173e4ac873a8ae332fc816456b86f6299a110c2210bcd0326064877a8abb0cfc7b0443d8ece10f2267c4eb099d156e0568662881b10343c1454f8afa18821dcc79307710b2e15982cb1cfd0ac67758fd705620af22a2ce932cf1150e0af89988a830a0c13a87070ef5076603c84b103b2173a28bc59908a90f6e038814b0a2d05767148070808f0d340384041808e11a48768040820b29d41e740418a8202547c6856f088619a48e88047051e0f6c59e8a5123aa152c323822f008200042a18105231e4adc0ae454387d62cc4ac08ad8820b0414b12851d059242aa1edc3db08961506970977087b71e7402383db0896510c00043db8cd2010402383cb253243bc99b8a650002002c32d8fcf256e0c22020c04107b6011c234c52300010f6e125846903310106323804107b50576b138000808f011c0ae453fae8e00020aec1f509f61bc48e890ed005e0f8c1ec86cf02ba000429f8541058e558a2a0c2c71dcd14feaa18f5d1e8e3d6c6c9955911f5145e4ee8eb489f74ce4b0586f089db145c37544cb885e4dd4a988cf50a6614c40708ec089772e7c17f8bca84fb036c104878f2b3a35b441785ad226a09f413044b39e9a0c2c1868a5a894f46a4362938c89472ec45cb830317e112565f48e668913317c56796f8890727ac1858a9888f75cdca14446d8d82)) (q (ReplayFast.packedGroup 6 0x34e069809d07b21114049807701ce0cfc0e787930b8228ec3a592c90d16142a0e7c00d00ee474408a80d301ce0cfc1c4829107ae136c2858173033a280c038833f001a01dca7b868d00025bc4ab48107027e21f4b088b0281cf034c8e8807701ca039c03881cf16664f6c59c41cfa3a21d040e78b3281cf039406991d100ee0464038821309b61d0475e80e7027e089617e9568842704548e883d701a643b408a91d1013a0f6404981f5023203dc0338ddb1faa10742338e6f1ace0e7c72e40e580ee00347f480e483bf089465740d386ba034a072c00d13fd034e08a91d100ee144c1eb409d813a0464b058bf4813b07d4006839d2c1616ca03bc119089a0a34072807703be02741ea95a304c24adc9b382430a8e0e7204ec0e5060a01dc04e80d3022a113408c84091525077e04e807701a60454226811903be084c73385372281084e072830483bf039418283d5089a568c14c809d00ee034c072828d022a112408c800d17de0cb4130822f03be1a8c1f587692b020c420efc07702320f54069844d051a112414885310d421d8204ec07701a603942268449023202743cd84fb2aae0f0204ec38d053101de072844d0892003403b809d2eda077c184800083bf113403b85b70892084c04e8cd91b9a077c0fa811522810276148844d00ee16dc0ef81f50b5a039414681150892003404e800122820fac0b987690622366c0cec78f06ce2c6a04ec44d00ee16dc0ef81f504aa067406980e5051a0454224811901ee13046c58e351ffe12944a98ad916620274ac144c180ee0e36006852280ef1e6c0fa80d301ca1134224800d00ee27d406c80ed0aaa2f547679691071901de08a80e500021e6c0fa8213089a112400682912b420c1406c80ed2282032425f959502e601dc28d8af88783399c8bb8ece865b03941e040d3889a03940698bc9001a20fc00040d381ca034c182d291014e1e7a14cc0e50001034e069832c833b0674076937281a7034c072844d001a3dcc06cce370d8203b497940d38f360a64072828d022a084c2248119052203dc2608e3b200a034c1828cf52a6215e427880d9274a4e447a5843a898303940fa83c18cfe1bc214cc32d05321134072800d04aa38dc7b9429982160cb414c8531089a568c0728115042611240069005019212fc34985032c690cb60728001089a0034a124299889a0454ad18a9281cb113408c8bf504b60a341098449052213042e685312c163ea40728e671d9e0f0472087270aa2132438b832d19150396224844d051a04645fa868d09820a6408a960b00a2084c072914125261a94aca840081cb1124226828d02322fd434684c1053204542e6960b0a62014410983150dc245040068faf1f6e1014b2c80e485330bf4006829113ea2fec4a4894b16fe2fdc5e48c01040a25541c3862701c62354419883718063c042b3882310de0c542159231173a17842c992b105324a7a2e6c2132b421e7c2e646a39fb6526a2e6c6a517e91306260844d02322fd4224800d06365b4c08386a4898304645fa828d0426113422482910f361b84ad084c10ef653c47d489330b9a383a260cbf505221e6c10995a10dc2096cb8986a3098256b470746a397ea590caea46a18df63a82349c213001a0a44608869311d1032667a9531080639446a281f7002200640644695824a425a349ca39180e2f2c10289550b7e20dc60a886f2b2a48cc606467f889a582a0f6c07903d9195e38695da8c07012c86d436f86de20cc46e86d68a9f489c95f91d28a2f120c000446197da5bf41708b172a7a1b6c5f6438d871a406221dce231ef2106c7ba44278cae10c428b40a5814a4b0a0dbc087030e063401e8191001a092c1498a0f0223003400d80f3147a5d2a052c18d007a0644006801b209610cc50f403394c2201c006818d007a06440a78ec30032049c0888f712b420294283869d0d3e463439e87271a8a00cc2789159087617ea088c1b7014b4b8401e814f025659340939327001a06340c380a50322006c04a8110836f00f40a7812b024e00640c68ec314c2201c993800d0322006c34e869f231a00cc51d84270e7a06dcafe851d1e5d109e006801b032206340c380a5264e2984403803d1d86053c00c81270256593434e869f0066463451d92e10f26025421384610c723e3c00b4111a94e590c7aa811120ae18e2088c3b302225c5a28dc6010c3a427a198c2830661120e24189d905fe2752241c30b06022a02207c51b061e120a182cf1d1c2103b6076854e8457180c09640ed845603b4501422b8cd208ac2ed8455081e0a4a115c25b049a1b7c076857d0d2608ac17a867f060a0002349c1530cff176c2cc84268cdb052c073440f8b921b7c372825b273e18ec207459fa4161ba22a7c25b000108c60a094de83a3045480240ed84aa19a42be80ed03a2167412d8d5304ba0664118933521e62fa2118c25b0afa0744076859d1aa609741de800d003619fc97f8fc90bc9074612d89d101da00340e886690462167ca57423181da074411885b70e0e3a9a118c1d10cd203b4006801b0a9e466422d41d184ba096c33380ed0cd2093469e8c8303a21db4403973d04b60d7419c8b09205e2c2c57e823115d107463348d3d0dca3b4ca4c40ed87c2074434985db0cda0f2c2be869501da4b648c686a1147618e2350c811217d1a56336825b0d29) (q (ReplayFast.packedGroup 6 0x24ac378965b0a7e09f40008059197e4b0a02cc6651ee645045498ce500b109f63329601051e24acba9853e839f052cac980c506ba3af207ac453199a18ca058d2e101610166b3c8f350cca4dcc31f90c90fea1fdc87880590836165c2dd90ac816319a4147824b016201bc223844b00020a4406a86650c7e450458f8b31161a0f3c56c88950f8e219c1c78b351e32512cb1340b18522112c3348253051e0004223879d07d609f405880f5095612041469679058e517a02cc1cf209e3e148308fa71d960dec02c428d93122c8411c8ad681eb24ac148879d089609f422380d50002006c07a82371ee6261479a815f2e8d02c6148879d089609f422383eb01aa0a3c12986690002006cb808f35016203d424082370ed20c4411c8976846f02341088236816302b40589099042251fc0388a372c4d09f626587bf197508e60818d372b0108c658b899526ae2d12110cb1b13322d846e98ae284271914106d293044107e60609282822b082406d811483df0d940fc41d183de0744103c28f15ad07be148898883a31994223829116162c84596878b1616074458f83272506488c3e3833f2b26219c7cd946e83a307f41048a8a839f16ec2c985951f0106f606d80dd1701055e147935882ab07bc559411b8cca0bb208cc239055a3ad416682b71e1101660908058822b09f4ace411389ba3ad2087c5770579041e18c810f0bb6041a087c1070ca21bc2083c1070de25cf42c483a30331041e2bf83a103320f9428a400582aa055c00240d38e3a3af2057cdb71b95029e8dd8a5f292902762478f3a8127031475e407786b22c2475e402985c65c8a006c0af013a00a4053809300ee003417e81bd0f265c3c26d80d323661ddc0899475109e084c1b540d3867e1704b1140af813a0464196409d8052046c069809d272e13dc038409d81a6046c00680a7015e052c0148093013a01dc0858047021e3af408386e10e820d541f885c5022a3942069c00d00ee00a4069811b00520034023830b236646dc27789e0823700a400689f50616029c0578071166600a403b800d07b62a0c08386e1008e0d440ae8c410e820d541f8823f022b55f48a340af837a046c3468115039e0a440de8029014e01dc0068a5518ce0e1c63180af000104560de811b0d1a073c0148077001a27fc5b0838716ae003403b89ff088a06f40538093013a045414680af0609073e0de91fd005106f60148077001a045c520840f02b3011c8db411b8002003417e807700520a448fe8173165227fc5b0968d0979043e0a58eb5021708c449d4029805201dc58b4029805200344f840f789e62cca072c2512ca100a614881730f1a00a4573830102b25b9c97c4029852205cc10380a7001a00a436094571146227c450887f226a219c3ef828d15aa189caa680e5062a02ea072c5ad15aa1b3c49282fd2e3a01c4346869f0d3a04f458884f3092613a457d870b01ca44745878e3f1e56498449c931280530b641488173040e003407b8a0316360b845858445051a081c587930b113e219c89a88a30fae0b84491892715aa38fc67c810f0b02507401440e594060c04b4e8ae681a70c2c4ff40a7a94e0d74006815d00ee21e414694a7014e0a440b98077001a0c24072830b162d029e0698093013a01dc05381bd203a045471d84db2a361a6cab440a7852205cc03b80a70d1a083436780d30126027403b811901ee36ec7fc8115023607440768e3b06963fdc7878d55021610ec146846a82172cbc5948b0b2b2652da069c11506e21b3c049809d0232073c1288249021600b406983330cb221246cc8d61071a0e5c15a835d1b39034e1b8811505fa01dc08c81cf17ea0a34085800d06ce1b84373829102e6024c04e86951cf23edc26d93c9071a0d74ab98335088a2c24069438d8796132c73343338232027404981cf00ee04548a0833307963f44733433381ee046404e8093022a09441b881cf26e64504367802d06660e3402a85950c450e361b8810b022a01dc08c8bf5051a09241b3835d0dc21b9c7db83eb052205cc049838d088a373466a83350c022c247bf438da6ea2cac2178f8a86cf0274049975284bf09ac6c1410b8236042c08c83152e462fd2106c077001a0a440b981bd2a3608345b094cb1635083612f8b17041a27c212fd245069e486a106c4f50f5e1d7c9ca41bd852205cc03b80a78c02546a049d291041a04540288093001a0a4405380830de21cfc28b814b0379083604992910f260144053857b01da027403b800d0b92097cb5f833f0002175c2848b1081270a34b358051012601dc00680010bfa027408c8291284a12cc16d81170ed20d9cb988207041a28d434d959f0b361f321b3d66b00a2003404e80a70bad0cb65fa800081a740c4184914901a50c268d989f115aa170c58e4305962e2b845a28b3912aa32cc80242998a6e04ca121cf631c36106c79e40af801a02bc18d81071e65084e2cc93de839f03b45fa40e7ae6224645b840d3962e54747b68486813b07d404e80d321da039c0e780af14a1073e04e80d303ea04641ec83cb01ee073c6f090af20fe015c85a41cf813a034c08c80e70426379436881ce842702741ec80d301ce02bc00086d1061e214c84140e7813a034c0fa844521da039c0e7c0af0001039e03b811905fa1bc4250828d045e2c6c5718b6119362d22066c0cd13e9) (ReplayFast.packedGroup 6 0x50c70142178e9a582c0be9267042e01c411680710c670d1c5dc462dac3e03841f445ab84120cb201cccc90b5500de32f8039006d188e9ec93b91d7918865c38f0511f9106609290ac8037006c20c4237803608da006c00d0c9d186e006861a8bfb006c32b40a5801a02922fdc00d12c9167e00d859e868b00341a24573801a15ca0b4c01b02d113fe00684fe8bef0034310412f801a04ba2f3c01b0bcd1196006846488db006c2364543801a150a231c01b08c5024600d809088b3006c22c40a9801a02a22f8c00d28e1179600d901a834f00340d345d7801a1792205c00d0815173600693308b8f00343d64569801a15a202ec00d00b9120600684808b8b00344d24475801a11d22d5c01b0b55077600681dc876b006c1da45c3801a371a0c2c00d030916f60068bae8b77006c5e645b5803632c22d9c01b2d95166e0068e828b3300344e54597801a4b0a039c00d00e5164e00686d28b03006c90a433b801a0cea2bfc01b1155125e00684968af700342f8457980362a7a2bbc00d274515c6006957e816b006c05a4201801a08022b1c00d2d5d14fe00685708a77006cba145378036408a28dc00d0e1d145e0068ac08a2b006c60e4509801a444a193c00d064d14160068dea8a070034bc144fb801a38f227ac00d18ed13ce0068d0689e30034bbf44ef801a2bfa274c01b22d5137600695de8997003487d40f1803603c2007c01b001d132600d92fe8983006c93e44bf8036494225ec01b0b8d0eee00d83ba8967006c90e44ab8036482a252c00d12d512860068976891f006c88e448780361e8a235c01b1f7d119e00d8a32852700341494215801a085222dc00d12dd115e006897488ab003448040238036008a229c00d131d1136006899a889300344ca4445801a258221dc00d130d105e0068998881300344b343f38036158a1f2c00d13050f7e006899c87b700344c643d5801a25b21e7c00d13550efe0068988875f00344dd43a1801a27121cfc00d12f90e5e00689a0872700344d64389801a269a1c3c00d13690dc600689c286d700344c94367801a258a1b2c00d13210d660068972868700344cf4335801a25ea199c00d12bd0cb6006897e861300344b44305801a26ba176c00d13650b8e006845685c300344c542bd801a26e215bc00d12e10ab600689b0852300344e0401b801a006a146d4a70b821d2a0ddcee91ce206ec85442698f3602c427d83c0847f47440cc40ab81563cd2103c1770cd907ee0068454839f00344ad41bd804e05ca0b7cdc10b5a0e24a8281770836159c4ae80551efa09142fe80b70b5a0e24a82863882a71ca40a987070d3e003c1dd93e1077e4dd206ac6b90b6a04ca049c795088616d2018c665067e18b4a9a402790120a3c018833f004e2c2cb80866505220d741aa83270f2a024c53c8505272e136c21280671842413454e409396160a4419380272e02111c06a40319f8a00c405b802716160a444c48b2d01262b5a018c02716165c0433486650c7e06f4596816f1f8a40f47188f1b1fd63e7c0188d770136178c3fa8d110bee43dc20e869703f609a20b7cfc51e5a19a47e2903d0c7e05ba0dec6690c7e3aa47e2903d039e3cb40b7c56d02de00c40de953718f6081a0b7c669207a15b4013863f04b209246af8e25005605ba103c2910c7e0eba0e7cfc5004e5c0433282910c7e38c478d8feb1fc6444cae741bd8cd2199481e80270c7e09641248dc51efe05be2de900302ee50ba06ac989165a06f429040938f16488a013cb0b005e009c7e2816f23662ca2013c291005e19a419393751012580401382070c7e0bf418c825904923f140a580c518e60db46ab8df11bde381441b8ceb0f9e036c36940638296024a017c28f0522073c19380d5047e582c7e28809005e0d0c18c821114c21af405880630c8d00be38c86690cca18fc0a580c5005e3af47028e071bf61d0429d84171c0508fe14880d5064e1b3c33491a11012092418c814b018a00bc6f78e05072e37c20e7c1cf06860c6405886472342582c3349557088e0a3c3cc876b0ee61af436096012d4e00440098fcf047e14cc0318b23197e3dccb1a423f8cca56840f096a3163d05be27284db0c7e2544334866505220e4c1dc87090d3e05bcb7f8f19243a0d5411f85f92dc509de94986a5231a09da143c00d08b509f6076826084e719bc5158301172506be0d79576846319cc33a83f2845b3af407fc1431665025e03780b1012e08b4148828f090201c411880ff2c4e2c34ac28b3c81ff0a4407f899916362b8c3c880db09a503fe27b82910c7e1e2429588a5219e03fc1ef89a32b0908c64ca8dd5162e2b84a808b60845b092c8aa411781622d8458b878b052201bc0828117088608c2110c20b251245420a4c0670d49041604b8291051e02c4037800118e6045c3b48977045a0882055d45f037641f204bc66900b34b84058805900b718fc037828f0209016602c80b1052205249ba801b1af6596c02d80ab04fa025c3a7843f04e603c4143427dac021994bc5813280b745dc3cc84f10de23c6402c80b12c020a440a493750cca016c5498d7b2cb602c4148814926ea016444c843f012f142c25f91770f3213c437882910036142c388800f0a25016e00d803d24f6025c02d81330bf64eb4b8c4097810e029202cc0b12c024dd414886cf210a094c12580971af6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a743a5833f00ce05c41398101033214e4129808709760ff41d18544820309cc09c918f21e6040408581af05fe1dba085c0a903562f8c897810a83570bfc5d58ba9070a2a120b8c07b01723d24000410189aa17f401e8666819f01ec05c87931e924e4406781012cf619bc0004101819e01ec05c84730f263d249c88741008e04043378b3326f613fcb6a8e3125c2030410389e082031e4c03d80b9019e1d040238b330a0e136c2398f492722041c9bd8e4507d60fd40d596d505fe2e241cb8ba9150a2e2c9809216819f01ec3c980b90ef61afc35e8ea71e924e441c98a9117262f7c0fe836302c2033cb3d8211020e093c2838b3317c20694080844108962f740b980dd0c4a5222080cbcb087a406473380170582094cb3c40cf84e602ea05cc69d0d3e1e4c24784c30172136c067967b02020e4c5488bdd145605c43e3886707de0e9c0e28bcb0b423da45ef41c58d3a1a7c266817302020e4c2478bdd09862a4405c84db02e21f1c433922707d60fbc1d3803f00f6090c59991f709d62f820b8c39303f22cca080c0b909b6033cb3d85bd0d3e1a74247803f00f61e4c3a58067067e130c266817315ba1dcc3c78373105e44d4080839f0742116c67c8f2b045e098c29a81e103c6476c17d838905aa0e5a080c0b909b61a7c34e803f00f61e4c3a5833f099a05cc2618add01b604042708b3282031a7c34e848f007e01ec3c980b909b61d2c19f84cd02e62acc28b958d083a2cca067c03f00f61e4c05c84db0e962d3c067869d0d3e13340b98b4f0f1a02e426d848f007e0e4c6e18bdd263a489c9e583eb074e5b5c9bb824327b228ac0f68bca81731a7434f84c3099a05cc56e848f0c3e1b3c38c945102e202e40548b4f2366166498e8381125a3bfc8f18bdd244e4f2c2b385e122f2230430540b982e2514434e869f098613340b98add091e02e41c98bdd03fa036c0e2810123b21f1c0d181a510ce2ed45f092270a0e34920e2c0b9072605c409dc0c1166502e60b894510d3a1a7c26184cd02e62b74247878f03fe481441b882f0fca44d405c83a11e56098c09d80b7038a052c26e8ebd038646e4033819f23b60e220e2c03f2cf6041c3a0850716663944722413b83fe07240e2924d08b6067c1c4967b0e82460205cc17128a21a7434f84cd02e6130c56e835f091e187c3468b41240a20bc89a9157043a237c06d81ff106e1f9409d886f0f9e20e43c792eb2b1a454491393cb1dea178c05f80b906fa083c2b586850d6a1c0414e82310cf105c6a28869d0d3e13340b9848f073e2a44559851704121e3c1b9958d106e21bc9138415166501ee3859567048202a40b88825105e20ac3f287090e161ca403d8ebd0296460c17b810b23f60db417f8baa82172f8c5f093c3152101ee12080a902e22094417882b0ffe1c2403d8173169e480c1c98dc323a501ee58896010e521c2c0b88825105e090408581390e4e01ec8fd8abf1012099a085c10b23f61492120c171104a20bc38587290e4e59ec18b85bd0a4a05ccab2920282e31a7c23587070e121c2c39487270dee1e4c17a82972cf6052c29295651d7a138c0b88321052a146c29a81e3048216ca18bc69f0f260c5a17ac70b0e52119417a85258296188a17ac4650d3e11ac384870b0e521bdc3b5956505ea0bf4a0d42f582963af4271832102e20bd428dd4d51431138e511813d150d0bd614a824105e91196384870b0dee11949dc8bb517c205c43d8891117250c5eb0087250eda1dac225844716660e7406a429797c631745e28b03157e4af43d88bab052a0bdc0a58109149901ee393967b01521c2438586f705fa0c5c03d8173169e54f441b882f0ffe209405495650f1a14ac3c6829702e22ea42718a84852f2a1c9e68bc282e305c495e8abc80f71c2c18b932d05fa1c9cb3d87090e521a34b00851b175631745e28b03157e0a5c03d93d08a371c2c232ca3b23fd07960f2846489cb5a641764097812a025a0fcc1fd03f1067631f819c89a31a7c2cf4499862a126224bc1770ae5086e01f9140841f086c107446d8bda17aa138c33f04e111660948978874b11641d243298cd2175a0b6c16d06510a8e151901688c71a1c1d642e980f20ba2227c5c908d90fbe56e923117b90c1633584d0820b096408240a9899614942d580a882d7117c182407f894213fa01fc015007e11cc332816b049a0a4c12e83ef00a21554b5d84630bde18d40f283bd2b4201fc9a3403f807e1994149403f97a20ea4332803f2e9607ea01fc24b08e60144378803f04c208ec320440b8cce4d8a01fc05121da00fc20580f30b0e199445e844f092d102e02883a908e61bc42728e67284a102a272c0512eda060a239cf150e7a11cc0be801488e73c5439f873d26f60f5a205c05100010eee999841f1d190ea60b58014810739cc0cb40158cca1874041866500a20a1c5e880152cbe146c39c8665050e33842bf8653089e0b8c149840b01e64b7c1db8fd28237150c59e40838cca0a1c3328583117a03b4028861d1b625dcc227861526f61cfc239808328fa046c72691f7128e13ba180c5fb06160c041a1426f8a8209ba121c6bf2b5e0eec0f495b909ae1612116c67d0e260fca09bc1370045000e565822d0486000c20d82bb075108b67178e030576386a10bc7971f361d2c383821710b2101c004801909ca053c19380711646) (ReplayFast.packedGroup 6 0x29c43b8828680b33d242168199020208543bd84b31e92005407990dd11c207dcb238a7107f614744fc8ee4807700c43c9876b0e1645dc01d805904de15c201cc2490071016600490dc807745dc385872909560134022803300f61e4c18a8f03007501360a5804d0ed6396a026c0450006052c18c827d006659ec00a90f30f261d2c03382f72d4e251420540458d3e4354001803300f6002c0268049008a016439f80e50d7e1b8466681991d462a4c4fa4059808a012401983d680631a7434f84cd0abe000c3c9803121da437400380592e2a13a47a4851880b31a7c018839d0d3a13342af83d90cca00cc3c9874b007209248bb40318d3a1a7c266855f2c02199400180330f261b3c02c80610e9649b42da870b0e12164428e8031012604ccaa3903d1b8245ec813403180b200cc332879300c21d2c384851d24da580401880330cca1e4c030874b0e16016434e869f099a157cb0080032a0a399caa381530531018634e869f099a157c001971507e213a47a486bf00be055cb4d8e67004d016634e869f099a157cb008665000600cc3c9844b088e0164b8a83f11e921afc134802e80b3499c936821701aa551ca824031806240acb68400380060964030400381da0964001403b9fbe369a001c03f0d3a1a7c50b84b322ee000c01d914f01ae5af2001d34504a6016403a8095029600cc01f869d0d3e285c93680670d8201ec00084832e8e13f400140758d3e1a7450b86c128fa45dc019807b00fa0a1cb3d814b1a4603d47b980ab09050166019803f0d3a1a7c50b926d00ce0cfc360947d00f65804058828f268a0d5461095971996016404a851d2e8e13ec73640338d3a1a7c3c987410e7a1c9c03a80332c0213342af93910ef63d2435f80b925c2094c00b863881731af4147880904fa146463c90f3023100ce34e869f0066130c149406181da556a019c0750e4e1d047a48061006608fc0a589f91d7900ce3938ea70f264e4434f873d00663d243bd86bd0d7e12cc03080b9195e08f4837827f14e102e639e80330e4e3d2475387930ef61afc03080750e8209f4876900707d202e43b882e30a0e0fe205cce45136e0572030c69f0e4e1e4c3bd84b30d7e4e4401980750e824b8439e809500c24b840ae82e326f6391428385330ab6100a030c4410a1605749bd83fb1c8900ce03a87270e8201ec34e869f0f26582c0fd84ab0ef63d2475386bf0966005c031806100fa00cc44c8287087e0ffc11b40619e923a9cb05877b0d7e005c03180cf09664e44aaf90f30116463c1fe83390e2212045928b2715fa486403840178216005c030950480fb1e4c78894072cb6134203ac0750d3a1a7c05c84cd091e52840fd407580ea1a7c34e80b9091e141cabc807b00fa05040a584cd09861cf43a087930d9e02fc12d83151dd23b9c76b856706fa17840fd83cb0a6604c409790a31d563b7c123821f0cee0c7c74b40bf8d3a1a7c05c84cd00ea123c3b98d9f03f501d606f807d092e01ec0a0869d0d3e02e426684c3091e187c26d868d0d9e1c6403a834d068e038c29488a3113e1f5c444887f10ce223c25b84930922117405f8b7b16de2dac5b8854f27960fac1d3922f095a2ddc0f98b74817f036c29488a5219e227c89a88df2d0239a405f80c10c6e1f4c0b940e38d3e1a7405c848f099a1c64346807b09b6187c261807d01be01d41a6849702821d04a948b0316f2038c2c987c70f9244d43ef827b0382098c66040e38e321a3403d84db0172187c34f869d091e130c266807d01be01d41a680c117ad01d624b814101c62a5453f9529159a2ae41a0830b0f1e58ec6d992d711aa416403a880e81c7050429488a3113e229443f8867219e124c0718a8f152e039c53d840d25d1037e03e869d0d3e02e426684c3091e187c26d807b0d1a037c19a832d01c70c2c9cb40df892e05041a682ed070e17141ef83cf0f1a14a497b80e31146227c1a193f310fe219c1d38491085611741f5922f095a05ac156407d8d3a1a7c05c84cd0986123c30f84db00f61a3438c807d09ba0ccc1b383d508ae0d1c071840901be0d6410085290f1a479c44f887d226a219c79586710855037e1ea84dd02961d0428389f52592037c15b407d8d3a1a7c05c848f00f601f428389f502e20d340a1816082e31a7434f84c3091e1d0426d807b13a6277c4f2948524660fb44eb88692b06089c44882631c9a46040cf84b908be446c4f1407d8d3a1a7c05c84cd0986123c30f84db0d9e01f44f389e913a6277c105878d125a4efcb1e80db02e101f634e869f01721334261848f0e820d1c0d58a451212242c5058a2100fa291a0d5c34d0d3a1a7c05c84cd14621a7434f80b9098627b426d80b90c3e1b3c4ff80dd03fa1e3477f892d277e05c68f393f30ace4ea20b0ca29061227d42678a2c826304c415394090be20aaa080c39d21da077c13e40b9808e02e2067c1e103d207ac0cb8eed0ccd02e634f87270f261dec25986bf27221d0403d869d1476393413185f904da583c0388ad5120610ec2408ae716262c5406d8161034a11bc0f78891193901eea2881010e82033c03d879301721dec7538f4927221a7435e86bf000209cc0838171231e43cc08584bb0ade0254837962482170f2c085417184e6066429c80870976042e1fe80168203033c34f807b0f2602e43bd84730d7e1af47538f492722)) (q (ReplayFast.packedGroup 6 0x3aec05281fb0ec603c429884d4814b02c475d80d504223ab4129825d2b2a07ec05280f109b21dac8bb929b0d4a163c125853681ab10e40fd40bf887a16742d286f28173172435e86f280ef010402f4069875201dc007404d87520134034800f000601deadc84bd2e2901a602695a103c21104034814b27b22c341d4879b00ee0eb4775847f07c21a6c22e8d490dd61bc454d8a3517ce1ab417e817e80ef01dc1d996430a3e2a4c2c48f45045a534a026c06902964f64586879b0172176c0268e3701765a4c378842d2ab60c0424186bb0006030469c851100ee3804a6e86192c3e130463a404d8bb602e4034814b27b22c343cd82fd009a144403b8715017e590c3708f4901aa035c26390dd0b1248bc06fc0090749035e1d48edb04b2587c1f4844b002208aa06ad64329ba4cfc12c961e817f1bac77586ad0d360af454d8a3517ce03040bf845d1c0246eca00922e809b01a4586800f067e01344f840b980d24f6458685db08821afc0a583a91a92000c288807702da12645db9611228e4dec4168d0905363b6a034c441089601a2055c25907d102861f982a10a75024e04980ab0006329c94987950cb63b4c96a80a08157000c8b1833f1012092412c8795194e4a4cb00863f037a19a432d8ed30d4e4b542b2802d2ce2454c03882fd0c7e06f433480ab0caa0c4caa4807d17d902ae18d814b13f20b640e58032814319a431f81bd04b254142e08a3b0ef60a3c9d882e52a32393400c966e812719ac32d8ed304b218fc0de86690766590c96a8e4281230c2c0bb80a10f3601440a5810906ba000c3ee970f09b6011c17e8185067601341a88b3680fb0bf4048807d01260b84367869906f21a9414784810296050c5869121008e0d444198ebd0fae1d041aa80672a5e30844fe40918d320bf4189807d0122024e240869902860bf4a5a888310fe20e43e888a32242469421d8b1703f2111c5874091961a2bac023836e80fb120434c814305fa05cc2dc86d911ca238c44094b5161901ee007844c80c30bf427e81ff0122024c0bb807d00f6018410881730f1e345c41b88350882215443788cf07b618942df864b089a1054aca842906d60e9cb0688f708ba59d41b2409381221114026833f0bed024627e81ff05fa0d34132407d83fe13f4222807b089605cc68b88370fca2154432807d0882465c1ed85bf089a141c1b581a507da070421084852c1901f63cb879b089a1c8c20b407b95061122030c2fd02be1114030844b15060772030c15f09fa0bf4193838b10760d44282836b042207fc17e8143008e0db4419887f21a6105caca810706ba4092026c07109fa16f417e813f009a05cc030917d06d90186038813f09fa10ec28194790fc21f8c3eb90cf03f203f4587807908862c2a026c07109fa16f417e804d0876140ca3c87e10fc61f5c867964524590136038813f09fa0bf43c794bc805f003c01c802f06aa000c3c98061004e0132030c443009b1bc40288251052615c41368090805f000c3788259007201349ba802f03f50136007835500064f1437880512346250c8da8b5d0f260fa4a6485cf00264624026828f0896286c285404d8d7a0b8c29981a72c8e131201dd09f0656137a01cc3cb00061e4c01c9299267243bc99b8b5d236a001c0058fcf09da299201cc04d00f600e403089f526f600ec12c815f1ca5013603085bd007600e41e5800302960134ad1933921de4f1400588c7292901361e5814b00a2000c3ee82fd0f2601341d691bb26f614cc23a89f50d7e047c8a0404d801e0cfc4f08a2b009a27d203dc3cb0cd20a1a030c3190075013613284fd09d6292a022c003076900ee01d804500061e4c37786bb0d821bc401f85550e8a5aec47f83cb029616f426d86690072003c19f89f5267201344f08a2b04e60992026c0030f2646ec6738c6f1fea06b4a298286808b01bc00187930dde1aec36086f10cd200fcb5d83cb008a003a01dc003007e1e4c01d86ef0d761b0437886692d760f2c007825d008b06641de90f30116337414381fb087e1f741fa840a8077000c3c986ef0d821bc4334803902960f2c4fa825d267202bc4f08a2b04e640840b940398796000c03c807126f600e4378825d02ee052c99c8e59015e04ea01cc00f00f201c417e8177067e052c01993d907ee2772019c2591b0100c600187930e8a12f41dc400f8006003c028862b0dda4f12007c003007e1432001c0ed009a000c019807b0d3a1a7c3c9803b2cf6003c3b587290e161c943849177006201141ec8038808b369c347954680631ca41ce85c12a0a018a007c47300661e4c3a580450062000c00790dd001201846c182930dc22512030c0330f2601843a540758b7a480c41b807509fa523a03ac4831b6605044ef4061806600ec3c9853503c2006e0339362801f00cc01d801b0796011402680030f264dec85e967b00621a7434f86cf0e320fa41d8800f00fa130caad8249025a17cc099807113ba024c03a859500c1024e74d86211d2901f63bd8f490d7e4ca413e401b80661e4c3a5803b0a6a0784033804d008a00c403d869d0d3e07ec1ce84ab00363d2435e86bf097e565c7d840759de23a7c7658e8f0e423812030cd7324b23a1201dc03100760b8a02ccee91d1a08cc74e403b8956005402680450062000c019869d0d3e1e4c01d874b1e921dec2598059039e) (q (ReplayFast.packedGroup 6 0x178c04d87f50ff60eac1c887a1013e001407d80f90242122a02fc66926f6017c03b85031cdd01de33480a526f6017c1478125090201c402082fd00ee02c47378871018220e467d836d11b2150c19f807a8163111c1f58e6f01820f9493083da80ef4dec334805f00e2011c8db85051cdd01ae00794a680bf010417e8b0d00e2017c1a68b0d28362ce202fc669088e01c458681ff26f60a3c020825100be029431f81bd05c22b64598806b00f227d418c8313167a2bac1a6943880d7365c08195cf1ad5017e12c80418c7e017c0358647008219a4052812500ee3abc06b407780ee19a4a008e6e80ef19a433290ad00be01ac323866900820494757863f01ae01dc02f839c80ef017c03586470cd201040928eaf083a18fc0de80b70a92152c03b80b10b1a429a058c6690cca46c42ea4077808219a4092805f00ee43bc3348041024a017c03586471d5e18fc06b407780be01ac3238eaf0c7e06f433480d70736299202fc6690cca42b402f80410cd24dec737815f00ee0f2c0358cad00e2111422a80c3017a378400087a502f2047496e8ee6814b19a433290ac80ef01ac323937b00be010433486651cde110c117815f1f1a47445e7811b0c62105414783e52b020f6a02fd37b0082199433486951cf201ac02f866907d202940ab406b808219a4332807707c601aa03bd29926f601043348665225101ae8948c7108310106020805b8162016a020c04100ee038c404828f161a2b6403582e1079608bc33486650c7e3e8c5988da31b22560431485e119de39f2035cb0d1012038c03580e58cd2111c02086650c7e368c6c8807126f6358ca9b87f9167244248cf860880d719a407183cb00ee01040ab8eaf00d616a41e386cb2c0218bc07286f506aa551c81e40e5888e108c332863f0a261224859906d2126289c73a40e390124dec020866901ca038c70e8b871cad0396334866520e62e1c7b340e3961a0a3c013844b26f6110c02086690c7e038c79f8d1115b22cc4170800d0bc208e2071c02d0cca19a49b9863f19420e546cb8841122644247838ea909ce3d4206bc3e91cce06f2052c42f095e446c1ee91c123d21d6a041c1fb01624dd2039c167004a064a021c02501d206441d4914107c20f640218dd91ace10546f1404381d245048e88177008643b43018fb2808710648a08043210243b44298f5c8087105483c90ed10a63d3a012c02500e6010c074958b01ad010e01281890086029403980832b160394028821101ce038c54940e7acf60e3421386e281c70e342db80be814b00940c4821101c602948cc9595051202fc2a8854908da111c2b840a586ba0292072c2110ec617d405f919681c70094ac5807301d2035e0289140814b562c012807301d23f1402882fd2056136c05240bfa79233f4b0c81f6814b01c424083bf04ca2c2a039c0e3014a30d4052807301c60094041958b0d4a096c3e640a580e602940388025010604e48cc81fb2b16136c0518437057e067c17e8b0d0c220d34ae84073804a038c0528189027205cc03882fd0422039406b84db2332465c03980bf0ec6039c0d9831303a5039e0fb843309ad03960388b0d1a2e20cc40e8c03034606945dc8bfd2b2a3014b17829506ba5842071c3190049035e586807102e60ebc94080d58f1e0e0a052c0250caa562c223879d0312020c01380a3014a1c0c76e90f30789029604180252b16009c051844721e60f0a051c25b1ccd009605180250f3a020ca028107088e19a41e0803b0b8d028e01281d101065014012958b00be36a406a40258106501409c82110336199c177816501ae01c401280a503ea4c3c071879b2cf6116426d80a3173a30141d781fd25522ee4076855529a5028e051947b01da5cdc15982551e85038e69894091a7a16b40718173173a30146018b8d06a60c0c595816281c74c3c051825508f5029604183bd042240ec05240bf980a0ebc60187e717f9029601280d700e2020c17786670422066c0fd94052b162ccc052879b08b202fc37991771cce06c40b98c05075e1e040fe834917720cf47718260814b1a9461a87cd173a300c1819012804b035c1088083033605941de8ea5007e0bbc33394052b2a4664ac590bf1d8640ec73d8025007602945998021092a0c9a01dc0030de100963cb8719004a000cacc4025804a0024599803f03f6571426f803b0bbe101c0d886ef1a625024b9b40d78422020c1de81fb280a035c3cd80bf01c6565400186f12d7610fc1fa939f0b9a1bc2071c2110106501406b879b017e041c1de8ea5007e42fc0718e670a122cac73840e381ae1e6c07185590a9603b42f240e38422020c06b967b0a2250143cd80bf03f6463c38884c881af562c1088083077a3a94177940501ae1e5caca90bf1d860024071821a814b458cb9180a481c73f04b43840681af0844041819b007e0bbca0280d701c6440c9bd914081c700fc05181cd0946180432140d7810600fc17796eb2b264dec1ae96d481ab19a473340a597d2399c2ae86388107035475d82030322084401f80832cf64664039843301e2562c35281331c662cca041c0d51d76064405882032b1607ec04184330435020e06a8ebb04a608440b481910162061c04181fb086e03cc556812b2b162ccc05280d72b8a5cdc26f40d78a22006400187270e8209dc19e84ee81ab064406740a58162) (ReplayFast.packedGroup 6 0x38e0028ea081c3001416e40df800a04ba06ec0050bcd036e002817281af0014b2940cb800a069a061c005137d02fe002859a817b00142bb40b9800a15c205bc0051a6102c600282ca815b001428b40ab800a1eda052c0052399027e002863c813700141494097800a2952049c005152d02460028a30811300140fd4083800a0a1a03ec005189101ee0028a5c80f300145f94077800a01bc03b80790a0e35141fa828b052501e6002807b00f20b8c219842f050e03b403b806f0d721d04001829322fe0a2c8c6807d04c202540478089042a23d203ec2e50d861dd203dc06f0006084a03cc06f0e663b4c9e4854900061a9a03bc0050e6601e41718287000601bc6fb87270b464a4c03b824b0ee101e6001929300de1ae424387330e4e141c2998401069602fc21782f1208659d40a8406f800a10c40378e5080ef162486e848701bd01ce82a814a80df141c171406b800a01c40b9852d03b901a62818b0c80bf0014171405b88ce0bca02bcddf1f22429c12884a71eb10106769820d001e574a01cc33f00d500be8b192930bd100460088019015a05d40fb40279c021774774400d800601a2002c027051e18fc01c81bd089600345878ad508762c5c586820b005e27c400288a50ac22c42017c00d0c7e00e40de844b162e009c1478b0d005e19ac33480410c8e0bf4189831915ce2c6c3598d851621010621d820b161a2b54587822f0492016cac08cf91636205c3c487ff0f9e14ac2099786801b00bc31f8039037a112c013828f00ae47f417e8647045e0034038805f07ca0f6c67c88150081017e038800d0082433c40a978702be2cc467c8ad880b7185c53080b9047e59b202bc63f007206f42258027168a112459c805f00ae016c41b405f8c7e00e40de844b16720a3c5708449004e2d1401782fd0c8e08bc67c881700b71f3c0fc807080af00341ba912106da1e145b0833f001e2d8a002c63f1012001433290cf10da4a0c8a892612462105442b8f5c808322943c8852b09ee03da017c63f007206f422580270cd201bc04a83e300e200bc020844905c211148db919f03520cfc226800f082d010633480270c7e00e40de844b00de02541f18071005e53dc12c828f293a433c4528835241a010401d892b16962d8c57c8220808353dcb8481170f22524a017cb0f08762c5c58680dd2296134c58e8789005e2c6a01cc027079600e412c80828073009c1478669008200e41f283db00ae191c1178cf9102e1ffc437838f06ca00042978449280a555c25040578072015c18c8071082e01f4229405785fa009c01c83db051e0f940208005088a13c41028057082e448441988370fae21bc91883d10302114a02bc09100e100e60208027051e015c56d80dd00b60bf456c805f13da032c03c8ae3096200e4572405f85fa009c1478adb01ba0c640af852115c5016e0008027051e015c56d80dd008219a402d805f13da16847348adf219e555c452852f15c1017e02d828f00ae010453082ff15a5016e013828f00ae2b6c06e804104120f2c0028ae30ed21e2c368830715a6017c0388ae123fe16bc25a81bf03720f4c43e8adc80af010410483cb004e0a3c2b1805700b65274867883500e60bf4323822f1cfa1d541b9807706d20c4402f8dd3168901de0138039069e2d2a039c4b123262d2c01c8b4880b7015c0138563008201e44fb807305fa0c6402d8b4880e7009c02b8073169601e44fb800507a201041e586471f4601dc576807b168650149bb8b4506d247f203dcb4b2452223441c920d00e101de02f8071233e2d12039c057004e158c020803916920c3402d405f842201ca02dc0270a42057c598405780820824002805707a201e49188871103220e43e88cf9249208bc32382fd101a448402d80390235016e3c296ed0632281202bc629004e0104104828f293a39f4867822f106a191c17e836d008e0106586850300822c741e5802726ea10ec1478ad5161e0014332848100e24a0c1bb87c7162a44d44338f2b2462098c1e8827106ba3702020c3cb004e4dd421d828f15aa2c3c332848102be4a0c3e3913510ce33e4930822f2976191c04987dc804f0a3c2218447004e010402b805b163a2b5421d8b170072036c58d85030b5d016e038805702b2111c2248041088e2d8c2238443004e00e402d878b16c1016e023844703ba132c02b828f06e6488c41b849d03a9015e2238b39161a010459f849b0886009c02b8b0d1012196c32380e51b52055c36586f50cc101060208b0d088e01c48cf8b3880af096402d40418886009c33484470082015c03b8259012e4dec02f8f3480ef010438c8443004e19a4223937b00be529c1ae8e4a80af010422180270cd20414733842f00821994b009140808301dc02087190886009c334844700e20d6c02f850100ae01ec94c847080f7111c2894057888e110c2178e6d0a1e015c91740778082111c02f84430cca582c246405f80e207748cf850280af0e7487796f70a8e001cad283048083110c91d402b8b864bbc6ff402381c2008a002d601000a017c02082fd08965b72002c6691cde017c22186690cca00143068418800b017c3348665000a0f6489440058cd2029420e90a70cd2029420d8005195a413a002c669014a049402f83cb00820bf41bd80ab07c609442c6909d1a7e3d6c6f08fab2ab20864015953700ae)))) (q (q (ReplayFast.packedGroup 6 0x4292014c0170022009c06280cd00524dec10d801904b20e32013c019007e00449bd802f0dba009c99b858d1dbd00be00c803f002200a49bd80890846141c38c8ee71dd200cc70085672a22094402c90e707ea3b5a015c01700fe110400c850700562b0c75a8523081e0c441a684cf17d500ae00b807f08820064283802b1d6a148c2078311099e0c341878a2c80574f64186800080230044014c03b002e0212008c017003200fc28384db05fa00a400880cd0056005c008815d008e2c32008c02f0052110400b80190a0e14cc9bd821b00de0e64a98840300221b2c18d402f803200d49bd833f005e0f640148441002e141c29984db06364adc020806f073254c40088402808300fc02080d7004d010602085bd05fa00fc01393d904ca36cc0aa4041807e13740134035805e005c01f8099007e4dec4fc8026805f0f6487692e100520bf400c8017019a00fc28384db1da203546c08e8d1dce1a342b68a6a80571d0403e402985fa005c0019711001e3524360833f0052033403884a513ea2e8c70f8b0c80530064007937b0a0e1e5c001833f0a66110400b80c92e221b0401f8029009a009c06b807509b900a64fc802a802f00bc04a802f14de00640178253002e00a43a085330f2e00d40cb81672aea0ac201ac019002e1d0401792e10a0e1e5c0148ff5237609742998bcf03164dec599808925c23dac10d8cfd0aa2156418986cc805f006429980170052066401792130f2e031c3a09494805300a4018c253005f09440cc40298052006403780170e824dec01793ed0436029c599402f80324dec03785330332065405a8283013500a606180190c76022429992e125f6005c0cc937b05fa041c3a0833f09b600a4599807109022c441328452805301c427980610876382458d4017803200fc283853309b6003c00b803525c243b40cc921325f606548b68167005e110404c8031267e00a48c6807109de01040a180611d7a11dc21d82b5018237d2020c0db15de2d045a98b0106c22d32018c0190a6643b4018402f8f2e0224b05863b005e1d1a01ac017001e00642998797006a022431d80f30082066497d819502ce0f343cb80190a6609440eb4041802e00642998797006a0224079863b04a6075c044863b00ee1ae40d89590806b003c01a8095008100d600c803f0132011428387970c561d1c19b8705006a46ec2318605093e554c05940358b4e2ccc01a86191daa32d204cc01900ee01bc3158398808b003c00c803f0a661e5c9bd825325f6010431587470b4e118c5998399006b00d476d4041803245b429992fb194e071c31640359c8a0b4445a4017803200fc28385330f2e005c876937b006a18ac2d3804108820e6406f80ff23762ccc45a82d11db5010600c803f0f2e00d43a38705066e005c9bd90ed0a0e14cc129819924264bec0ca8ee10c26059c599804104ae0e348a0404181b62b74313800f11da302c5dd8c0d173e1e1c3589535104d00d600c801726f643b4007803f0f2e01dc9498ca70082162c6ca809f07e611043408253033245b4051918d006a2ccca9a8e44806b00fc03881431d7a3b6c3194017801e1e5c00b80352c164a4c65385890882037201ac0190a66005c9709213006300fc3cb85a703ad00be00c853301120e74877854700123d545524017838e006401f8797006205ec03b801726f6086a00bc02f0f2e006401f803102f600d404a8727001e14cc0228197019e226427a81672e46005c8c69546808b003c00c850705fa011201aca6f005d00c600c803f0f2e003c65383370a6617fc1518cb4805f003c00c8533242645b4a3f8557003214cc0ca816525f645b40cc803f0f2e05ec316807700520f1c8c68e672a6a3af4078937b1c89006601f80190e9a1e5c3a5870524da003c65385b50b120a34017919902b900be9bd902a803300fc01882490032000c0844019806202ec9bd8797232e11041e5951302fa0cfc18d853503c2078c00c91a30e8a4f1c3ee82fb0e161c1409a85bb08fe2ccc39792e107b202640dd80ac8033544c394806725420bec2d987730b1200d4200860d080a00bc47c801901c500d601a81331666033423e41018ee60a0c9be40bb8062466418d937b067e1e5cb87868d00ce582c950853503c62a4c17d86ad020501165998071161a0d440804031a33200c405d8045029600043cb810b021a041416d410d800200c4bc2410b800200c4033965d142502ee0fa92e1125100c605d80310f2e465c05f818282131e5cbc68744817702ec070c025029502ee05f80bb0f2e1d143858705054a091415840bb800605f40848eb50d1a0cfc8cc85bd021a02ec070836d0f1e20cc41a88dd119e2b0ca9f85b90ebe1b52084c0bf00061e5c8cb8a128133026420a841d21163ebc1738056813339bc7368d671cd6380472e8567082254440908e632aba3ebc20080990032231c17385df1c5a2e6c71341038b7a01c44fa8523161a0db49ae8833020630f2082c74524023b12081c15b0fae04f49f14101852230e46548c4281ab148c03e402983e200a203ec9f5166601c458680d5066e0cfc4a094bd0f1e01f206acb3313ea01c409f8b0d2a8e250403e8371178e035207fd7791c8a2cca07eca731d9503eeba5805e81f309e404d40f780ce46a207ac57d09f103c607f8070800b00140e740e7800a186a072c005036d) (q (ReplayFast.packedGroup 6 0x1c0098019045242f40fa805101261fd486c802080270024124809b04f20b4c00c8229217a014400381f501261fd486c8d810b623a5a008c019045242f400381f500a2004c04987f521ee004485782d31c0a3bc49ff8e9e8023006411490bd00a207d404987f521b20044010cf970b623792008c7f521b243dc028801904520b4c0088e9d27fe1ecc6b74013864632aa008c2d31dd10026003860300e9001e004800701da08a412d9654801300ac3d38229015a01449b9824905fa001c00c80090022201c5db803721921fec422801306321a9400580710c32050c75e847d0cba0194023924700ee0f2c58d91a722824e8403e4013805602b4003809b0f4e00240088bb70026201c340822900a24dcc00c831b001e1b9c37096432e560cc405c83c91b7e0fa4ac980ae8023014400c8229005e03a4bbc8663213e008416787cb0165002601580ad04920bf4003801900220c640048681100e414c10880650796456c01e82cd00f9019624080a6801300440158229015a01449b982490136001c00c800901d24ae40459385063a156434490c9238e0afc197828b0132169c8ad80c0802300ac0568249000e0c6c0078065100e00443cd80790796456c01e82cf20d501e617e807880cb001c056809b00560c6c00787a7045201449b9824904f2006401b800921921a0437386e10fea5024254833121b201941e5915b0175019600c8229016e01946df40c1a94e00f2015c0ad0626052c0568313062a08a4028937304920bf404d8279003200dc86487f521b200ac01a83cb01762e1c278815f13f24dec700402b801600aa05dcf830a9a419a05bd15b2b2600f2056c09b000e00641148261047603044039654801300248ad80ac8167328483540af9d7a050c0a09025028a40da03ec0191d2a3b2c2538d7c807b00642e84009803208a492b807c800f00f40948009118e006412d8249015e201c04592b90f4e154c191809b2e96436c003835d02964f148b983c907d2399c2bd40af807a0024050c313029502663fa90f7015d002601e90db001202cc04c80a10c8102ce191973904e9028605980b70ba6172c126803d0032026c1aa80a10c6a0ef40a540b78166026401e8019016e4e3419185cd010a0ef4a08877325bd02ce04c86410452006405f8260813300f409480b301da5aec04c95190f260d7204cc24d190601ec04c8000816700f400c822904c21bc405f8806815f5a7c72993231b4900f601e806706b900f69bd803c80ab0d749e380bc807b02bc03a805500a200f48ad40af80ea015412d805100325a7c72987cd08360b4c05783d31dcd02be00c80af129d015603a825b00ea03f41148019006e02cc12480bb05a601547c340bb849203f40598e950452006401b805580aa03e441040b3803235f41698dd080b7181c001829a807b285465095e2806b53dc053401984b2006404a8001007a00d4a6c8019000200f416092e107520f2c1148638807b006404a80bb007a02cc000824b1426436c9d3805a8177000420f80b3058e0abc0a48eaa816700642ed80b4803302cc07280188167096405980c5017609741258001058e2bdcb80915528bd031604280bb8176030601a8eb5059a3f9205dc25d016b00ec1ae40b380024c5c20f40ad845206d201ac2c10069029e23080da814b24dc58d40a386da3bdc073406dac8e097c13582810cf643e434186cd057e01b40278136813f019c39a8589012e476c12f826d090d025e0f081eb208245b2017ccb50f4e00ba048c3bb000101ee2ed825b01da5aec2aa8255049a09742d6844f1a32007406c939103e21df4048807b25be0d5cb2a409181220004999830b03da10ea048c001061613946c982c91bc901ee04f80970122192403d409f888a027c52c8a2f141a0d3c08a409f888a58f45088649141102662ed853c8127043c864407981b613c4b7896fd2a3607641748b16809b0144212403195ee1182012c3cb004a00c2014c00b00fe0134014807900fb114475e82d31e5901e6568807d0b720294049835300f102269dd8690809b096c12a804c80ff01fc1e595a31d7d01fe1e5958a80fb495c7ee4075883e044a037c2bb1b590186a6689f080b34b648c6404d81da3a02022c06706ad010e1e9972680830d740058082806b0b1c75e403380160d72017ce8b24ae034a015c6a5055100a600586a4804f0edcb3a4019997e165a00bc60f0039004640391b50e59002e005814b0022002c00c8507004a110400b804319220c6429340179a8a54c415f4011801600642998797002e1c9c8e88011004a15bc04a83b1225a03b431640178016006429980272b164b8487681f50096110400b8147050a14fa00bc017004f002c00c85070a66038489e814b08820254b2f94310806324489683bd1dc2086c59996272b89005e00592e1227a15e2008c14b001700643cb800b004e004400b80030e821c9c07a802b1d79005e017802700223ad40148019001607d400b803f0f2e46ec377811f26f63b6c291402f802200a40138019001607d400b803f0a0e14cc3cb876b0ee60f9c8dd8ff51f32352c5ea8d450c323b6c23440298022009c00b8eb505b609cc00180d0804f005c4fc401184b6002e00b80190a0e1e5c0088027019a031401492e1073a4cdc877960b0a96001c005847914ca031406b803f074e13b456185b9195a) (ReplayFast.packedGroup 6 0x4401597010001004600a8003002e008c0cc8007264e2f3c0088000800f005400180230152005c06d8261017e00c4038803b020e001c00d4023802a000c00b824b011a021c01280150006008c12980db005200247408fc5008e491c34680a5087500a601380150006092c0118253002e000404880f715ed00960c3818d004a4dd2013c25300270d74009402384a600ec1ae801d8072002200dcb0b1652467c59740178052005c00d85db0109006e0428017000214f403d802c802f021400d824504a6000401d86f1002e00b200dc0850de2556c00d801d005a000200ec0bf003a346413e86810046023c233401b8002556c378802d017e007468c802704fa011402e801a805b1d5c030402baa0a1f3416280008037000400482c3003500a6028800384b6000a013c5d901350096088809a8047068404d4007800e59c2010c26d0135007e0038f1a8037001c74640199c8e40940b7903e801f38c481e8feb02de3f82006c003016a003404a800301090036006835d000600ec0078a03002309140cc925b0a9600447d691a915ed00461de81990136102c14585690115003e0018000801b00f4001c25904a2001c007800300723cb2001c00d00060bf40088003001a003c12882490032006c0038f2d2ce25cf40a68f12803700640038f2d2ce2426c2c4808903d2145200ccfc500c5003e0018040801b001c001800f003206240c7800d00fe59c47338049044500660078003001a0c6400c80a905fa029a00cc319004a00a2006c319001a0944003800f0006002cac98f2c801f0c6400182fd00660192006c0a9000606f417e84608007096400180e900060084015802f001e052c00382510626201c3d384df0019003e001814b000e000c017800b068a02a4010800f006a136c01583e9074e0944016937304920f2c17e817703120c4c00c8289175a385c00f87330e4e4a4c075973528b61ae4821800900361ab40138047248e02c43c6852b1146227c411886727ae02044ae89052796014c16f8b90803f001c7798d890572007c01140358042000c01a802f0e9a028440340358006052c003802b07d200840018251063200bc3a6913d2526006407596110012475c0238e171619006612891af003100be0108251002500ae001804b21b6094401080030296001c796818f002641040f5918d14750086001835d0016008409488c70c060fa40158f6b086a017a015c0671f5a002c1a293c7029604a4463831320a61e9c2a991730195008600180210295008e0038efc80430084001835d001602a419f813905fa0c6401584db0046067c06d8071033a070c49087df162e20c40554023857e4d7c01181e48057001c1ae800b067e000c09c825105fa00ac017868d05ae207c40e87ff1066028c01a81af00d6386a01ac1b306a900be015964703d60152015c02106ba002c001802f057d008e140936280430d74001804b00160d140a78ec300420a0404d40218006049c9b1401b800e363c79f8f411df2385479c8f0d1e6e0dfc33b8123041d000e9bd8002803328ec0044003800e000c1288e8d1c3222147964013a94e0022006c0130e99000e9bd802107d2094412483cb001a0d743a0802b0e521cd41d88067000609448618019013601b41aa4019a2da006a006c00704a2008402783e9049202741ae8019001a004e26d800b044900361aa809b0016085400693c72346013418d80ef064a004c14f802280330d7412880210032136c003800b013a089200cc251003100be9af805e8043001c017805b0d1a00842de825105fa00d47968039008e529c18d800b223619349234035805e0084124809b06ba0d5400187290e6a019c18d810117f100be128909b26f60944017835d00160cfc17e803509b601a48de81dc806b0d74005833f04a20bf400396491fe100be0038e188057001c7ae80571d1a386420e80cc8043001c128955f22da00842c4802f1e5a022402c8a3a8043030c12882492136079c1ae800b01f50066909804d0ece079c05e4011801600d2004cf2d000f002400382290042004486280ed00550046004801904520044076803704f9008600480210452002400c85ad007b098401bc0bf016a1902015d03d05820ad47da4021800e000416082af1f75004600382ea80134dec008824904b6001c00c800927aa001c6d58037000e0064a8283d3056a3f0a004c0110012092412d8021007a010c00c80510cb200840158b871b95010e12d824900120044010803d005601445498043170e419a021cb87094e3e0a015c3cb005500f63a080728057076c04140218042001c1149435008600aa01bc007006e129c6d54037800e3df415a8f6e802300248e880210022092412d802a805f0d7404d809f06a900ae0038229286a129ca234021800e00640378d80802315d4004d37b00a2096c0048019270a092404987fb108a01440878007003208a47f38fb32a16004420d91292d3e129c7ca4011800e00641148fe72a1623441e98fd90f99002600382291ff60024008814a80271d943b380ef0b01004604d804b000e00640c7835d06aa3b6404b91da8013001c1149494800f4dec0048681000e34e4001926e8013002400386030452426a004c0070c06026c13c80090492001c0fa8051021e0064114801105b2004c5558c951c0a3a6411a938e80270024124809b04f2))) (q (ReplayFast.packedGroup 2 0x2bdc0b38bd905f200841944005802a000c00b8007012a00342b78f8d000a0914876932726f626dc008862b1af248948c68a3b15ee003a008d37b21da005ca5380192079001600180170ade003404a8261000a02fc0088af7003e529c8c08a3a8023003400e4007802a000c00b80230332001c8769327179e) (q (ReplayFast.packedGroup 1 0x529c1ae800304aa0022001c00100160d7401f80030022000400580128007000400580268003005400b8003000a09741268199077a020c2e985db0002) (ReplayFast.packedGroup 0 0x10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34238 : (runProg 6 (evenMask 217) (s34238,get4 s34238 0) p34238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7662 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z4949 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R Z5758 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2767,(R (R Z6896 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R Z167 u20 20),Z3713,(R (R Z7789 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R u88 Z1158 88),(R (R Z5116 u78 78) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2143,Z6006,Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z7041,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z3985 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1397 26),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2368,(R (R Z6514 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u63 Z3137 63),Z7190,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4765 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5465,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2571 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),Z7353,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7689,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4994,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1946 u40 40),Z5788,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2808 63),Z6919,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R (R Z7836 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1274,(R Z5152 u78 78),Z1274,Z1274⟩,⟨Z2231,(R (R Z6084 u44 44) u108 108),Z2231,Z2231⟩,⟨(R Z3012 u106 106),Z7095,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4266 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,(R (R Z5374 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6595,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,(R (R Z7233 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R Z4831 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1761 u102 102),Z5615,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2632 113),Z6783,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,(R (R Z7429 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z7726 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z5027 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2061 104),(R Z5807 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2860,Z6981,Z2860,Z2860⟩⟩,⟨⟨Z262,Z3811,Z262,Z262⟩,⟨(R u26 Z1299 26),(R (R Z5175 u78 78) u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2327,Z6186,Z2327,Z2327⟩,⟨(R u127 Z3051 127),Z7128,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4304 u22 22) u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1501 26),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2521 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3222,Z7255,Z3222,Z3222⟩⟩,⟨⟨Z693,(R Z4871 u102 102),Z693,Z693⟩,⟨Z1812,Z5681,Z1812,Z1812⟩,⟨(R Z2672 u20 20),(R (R Z6834 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3375,Z7587,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z7756,(R u65 Z118 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z5075 u22 22) u78 78) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2087,Z5853,Z2087,Z2087⟩,⟨(R u104 Z2899 104),Z7006,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3862,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1369,(R (R Z5323 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2351,Z6414,Z2351,Z2351⟩,⟨Z3101,Z7159,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4735 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5413 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6721,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),Z7287,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4914 u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1856 104),(R (R Z5733 u96 96) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2706 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,Z7633,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R (R Z7673 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z4955 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5762,Z1923,Z1923⟩,⟨(R Z2777 u22 22),Z6900,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u84 Z177 84),Z3719,(R (R Z7803 u44 44) u108 108),(R u84 Z177 84)⟩,⟨(R u88 Z1165 88),(R Z5135 u78 78),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2153,Z6019,Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z7045,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4089,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1404,(R (R Z5362 u22 22) u86 86),Z1404,Z1404⟩,⟨(R (R Z2395 u102 102) u106 106),Z6540,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),Z7215,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z594,(R (R Z4789 u22 22) u86 86),Z594,Z594⟩,⟨Z1712,(R Z5591 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6751,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7694,(R u1 Z37 1)⟩,⟨Z864,(R Z5004 u96 96),Z864,Z864⟩,⟨(R Z1998 u40 40),(R Z5792 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),Z6959,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R (R Z7844 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5158 u78 78) u102 102) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2238 u108 108),Z6098,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7099,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,(R (R Z5378 u22 22) u86 86),Z1481,Z1481⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6612 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3210,Z7238,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4850 u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R Z5633 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6792,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3322,Z7458,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7732,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5036 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2065 104),(R Z5814 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6988,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3823,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u26 Z1303 26),(R Z5183 u78 78),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2331,Z6222,Z2331,Z2331⟩,⟨(R u127 Z3062 127),Z7133,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4553 u102 102),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u26 Z1507 26),(R (R Z5395 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3226,Z7262,Z3226,Z3226⟩⟩,⟨⟨Z697,Z4878,Z697,Z697⟩,⟨Z1817,(R (R Z5708 u96 96) u102 102),Z1817,Z1817⟩,⟨(R u84 Z2682 84),Z6840,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3393,(R (R Z7600 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R (R Z7761 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5079 u22 22) u78 78) u86 86) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,Z5954,Z2104,Z2104⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7015,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1377,(R (R Z5342 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2356,Z6438,Z2356,Z2356⟩,⟨Z3115,(R (R Z7165 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z545 79),(R Z4740 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5417 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6727,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z7291,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4918 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),(R Z5743 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2727 113),Z6880,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,Z7640,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R (R Z7680 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z4965,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1932,(R Z5771 u106 106),Z1932,Z1932⟩,⟨Z2790,Z6905,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z184 84),Z3735,(R (R Z7811 u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2159 u44 44),Z6030,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2971,Z7051,Z2971,Z2971⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4127 u22 22) u78 78) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1413,(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6558,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3164 127),Z7219,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,(R (R Z4793 u22 22) u86 86),Z605,Z605⟩,⟨Z1733,(R Z5600 u96 96),Z1733,Z1733⟩,⟨Z2594,Z6755,Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7702,(R u1 Z41 1)⟩,⟨Z934,(R Z5009 u96 96),Z934,Z934⟩,⟨(R u104 Z2006 104),(R (R Z5798 u102 102) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6971,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R (R Z7848 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u26 Z1291 26),(R (R Z5163 u78 78) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,Z6130,Z2300,Z2300⟩,⟨(R u63 Z3024 63),Z7107,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4284 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨(R u104 Z2494 104),(R (R Z6654 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3214,Z7245,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z4854 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z5650,Z1788,Z1788⟩,⟨Z2653,Z6816,Z2653,Z2653⟩,⟨Z3326,(R (R Z7573 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7739,Z88⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5040 u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5823,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2886,Z6993,Z2886,Z2886⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3830,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1307 26),(R Z5192 u78 78),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨Z3086,(R (R Z7140 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4578,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1516,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6703,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),Z7269,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4905 u22 22) u78 78) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,(R (R Z5717 u96 96) u102 102),Z1828,Z1828⟩,⟨(R u84 Z2688 84),Z6847,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3399,(R (R Z7623 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3688,Z7765,Z146⟩,⟨(R Z1071 u86 86),(R (R (R Z5083 u22 22) u78 78) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,Z5970,Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3877,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,(R (R Z5347 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2360,Z6455,Z2360,Z2360⟩,⟨(R Z3121 u108 108),Z7170,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4746,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z5456 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6731,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z7330,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z5750 u96 96),Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z6885,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,Z7646,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,Z7685,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4984 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,Z5775,Z1942,Z1942⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6912 u44 44) u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z3745,Z7817,Z194⟩,⟨(R u26 Z1239 26),(R (R Z5146 u78 78) u96 96),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2212 u44 44),Z6064,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u26 Z2981 26),Z7065,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4176 u78 78),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u84 Z1440 84),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z7226,Z3177,Z3177⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4797 u22 22) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1737,(R Z5606 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2621 113),Z6762,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z7396,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7722,(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z5014 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2013 104),(R Z5802 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3794,Z249,Z249⟩,⟨(R u26 Z1295 26),(R Z5168 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2317,Z6155,Z2317,Z2317⟩,⟨(R u63 Z3037 63),Z7117,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R (R Z4296 u22 22) u86 86),Z459,Z459⟩,⟨Z1496,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3218,Z7251,Z3218,Z3218⟩⟩,⟨⟨Z688,(R Z4858 u96 96),Z688,Z688⟩,⟨Z1798,(R Z5663 u102 102),Z1798,Z1798⟩,⟨Z2664,(R (R Z6824 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7746,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5053,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2081 104),(R Z5838 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2892 88),Z6999,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3854,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1341,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1341,Z1341⟩,⟨Z2347,Z6346,Z2347,Z2347⟩,⟨(R Z3095 u44 44),Z7148,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4656 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5405 u22 22) u86 86),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6714,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),(R (R Z7283 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4910 u78 78) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1845 104),(R (R Z5723 u96 96) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2692 84),(R (R Z6858 u44 44) u108 108),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3436,Z7627,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R (R Z7771 u44 44) u108 108),Z159⟩,⟨Z1129,(R (R (R Z5087 u22 22) u78 78) u86 86),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z5990,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2935,Z7034,Z2935,Z2935⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨Z1392,(R (R Z5351 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2364,(R (R Z6476 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3125 63),Z7178,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z579,(R (R (R Z4752 u22 22) u78 78) u86 86),Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6736,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),Z7341,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,(R (R (R Z4945 u22 22) u86 86) u106 106),Z758,Z758⟩,⟨Z1897,(R (R Z5754 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6890,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,Z7650,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,Z7663,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R Z4950 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R Z5759 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2774,Z6897,Z2774,Z2774⟩⟩,⟨⟨Z172,Z3715,(R (R Z7790 u44 44) u108 108),Z172⟩,⟨(R u88 Z1159 88),(R (R Z5118 u78 78) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R (R Z6010 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z7042,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z3986 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1398 26),(R (R Z5359 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2369,(R (R Z6515 u44 44) u108 108),Z2369,Z2369⟩,⟨(R u63 Z3140 63),Z7193,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4784 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6745,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7691,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4995 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R (R Z5789 u102 102) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z6920,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,Z7839,(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R Z5153 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2235,Z6087,Z2235,Z2235⟩,⟨(R Z3013 u90 90),Z7096,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6598,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,Z7234,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),Z4836,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R Z5619 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),Z6784,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7728,(R u65 Z66 65)⟩,⟨Z969,(R Z5029 u106 106),Z969,Z969⟩,⟨(R u104 Z2062 104),(R Z5809 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2870,Z6982,Z2870,Z2870⟩⟩,⟨⟨Z265,Z3813,Z265,Z265⟩,⟨(R u26 Z1300 26),(R (R Z5176 u78 78) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2328,Z6194,Z2328,Z2328⟩,⟨(R u127 Z3056 127),Z7129,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4306 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1503,(R (R Z5391 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2522 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3223,Z7256,Z3223,Z3223⟩⟩,⟨⟨Z694,(R Z4874 u102 102),Z694,Z694⟩,⟨Z1813,(R Z5688 u106 106),Z1813,Z1813⟩,⟨(R Z2673 u20 20),Z6836,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3378,(R (R Z7592 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7758,(R u65 Z126 65)⟩,⟨Z1023,(R (R (R Z5076 u22 22) u78 78) u86 86),Z1023,Z1023⟩,⟨Z2090,Z5857,Z2090,Z2090⟩,⟨(R u88 Z2900 88),(R (R Z7011 u44 44) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1370,(R (R Z5325 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2352,Z6426,Z2352,Z2352⟩,⟨Z3106,Z7162,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z539 79),Z4736,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5414 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6722,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),Z7288,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4915 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1857 104),(R (R Z5734 u96 96) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2707 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z7635,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7674,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4958,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R Z5768 u106 106),Z1929,Z1929⟩,⟨(R Z2778 u22 22),Z6901,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u84 Z179 84),Z3721,(R (R Z7808 u44 44) u108 108),(R u84 Z179 84)⟩,⟨Z1181,(R (R Z5138 u78 78) u96 96),Z1181,Z1181⟩,⟨Z2154,Z6022,Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z7047,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4091,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u26 Z1406 26),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R Z6550 u44 44) u108 108),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3154 127),Z7216,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z599,(R (R (R Z4790 u22 22) u86 86) u102 102),Z599,Z599⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R u113 Z2576 113),Z6752,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3271 63),Z7368,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7695,(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5005 u96 96) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R Z5795 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6960,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R (R Z7845 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1287,(R (R Z5159 u78 78) u102 102),Z1287,Z1287⟩,⟨(R Z2240 u108 108),Z6102,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7102 u44 44) u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4276 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,(R (R Z5379 u22 22) u86 86),Z1482,Z1482⟩,⟨(R Z2477 u44 44),Z6615,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3211,Z7239,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R Z4851 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1771,(R Z5634 u106 106),Z1771,Z1771⟩,⟨Z2645,Z6807,Z2645,Z2645⟩,⟨Z3323,(R (R Z7480 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R (R Z7736 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5037 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2073 104),(R Z5816 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6989,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3826,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1304 26),(R Z5185 u78 78),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2338,Z6230,Z2338,Z2338⟩,⟨(R u127 Z3063 127),Z7134,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z4555 u102 102),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1510,(R (R Z5396 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3227,Z7263,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z726 15),(R Z4885 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,(R (R Z5710 u96 96) u106 106),Z1818,Z1818⟩,⟨(R u84 Z2683 84),(R (R Z6843 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3394,Z7604,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R (R Z7762 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1063,(R (R (R Z5080 u22 22) u78 78) u86 86),Z1063,Z1063⟩,⟨Z2105,Z5955,Z2105,Z2105⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7022 u44 44) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2357,Z6442,Z2357,Z2357⟩,⟨(R Z3118 u108 108),(R (R Z7166 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4742 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5432 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6728,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z7292,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4919 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5745 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6881,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,Z7641,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7681 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R Z4980 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1933,(R Z5772 u106 106),Z1933,Z1933⟩,⟨(R Z2800 u102 102),Z6906,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u84 Z186 84),Z3738,Z7812,(R u84 Z186 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5143 u78 78) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2162 u44 44),Z6034,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u26 Z2972 26),Z7052,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4128 u22 22) u78 78) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u84 Z1428 84),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6559,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7222 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z612,(R (R Z4794 u22 22) u86 86),Z612,Z612⟩,⟨Z1734,(R (R Z5601 u96 96) u106 106),Z1734,Z1734⟩,⟨(R u49 Z2597 49),(R (R Z6759 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7707 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z936,(R Z5010 u96 96),Z936,Z936⟩,⟨(R u104 Z2007 104),(R (R Z5799 u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6972,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7849,(R u65 Z239 65)⟩,⟨(R u26 Z1292 26),(R (R Z5165 u78 78) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2303,Z6146,Z2303,Z2303⟩,⟨(R u63 Z3025 63),Z7108,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z1492,Z1492⟩,⟨(R u104 Z2495 104),(R (R Z6655 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3215,Z7247,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4855 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,Z5652,Z1789,Z1789⟩,⟨Z2655,Z6817,Z2655,Z2655⟩,⟨Z3328,Z7574,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,Z7740,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5047,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5824,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6996 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3831,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1308 26),(R (R Z5314 u22 22) u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2343,Z6302,Z2343,Z2343⟩,⟨(R Z3092 u44 44),Z7142,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4593 u102 102) u106 106),Z512,Z512⟩,⟨(R u26 Z1519 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),Z6706,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),Z7270,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4906 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1834,Z1834⟩,⟨(R u84 Z2689 84),(R (R Z6851 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3420,(R (R Z7624 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z148,Z3697,Z7766,Z148⟩,⟨(R Z1072 u86 86),(R (R (R Z5084 u22 22) u78 78) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z5978,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2926 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R (R Z5348 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2361,(R (R Z6473 u44 44) u108 108),Z2361,Z2361⟩,⟨(R Z3122 u108 108),Z7171,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4747,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R (R Z5457 u96 96) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2548 49),Z6732,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z7332,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4942 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,(R Z5751 u96 96),Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z6886,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,(R (R Z7647 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,Z7686,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4987,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z5779,Z1943,Z1943⟩,⟨(R (R Z2804 u86 86) u102 102),Z6913,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R (R Z7833 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u26 Z1241 26),(R (R Z5147 u78 78) u96 96),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2214 u44 44),Z6072,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u26 Z2984 26),Z7066,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4254 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6582 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z7227,Z3194,Z3194⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4798 u22 22) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1754,(R Z5607 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2622 113),Z6763,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3296 127),Z7412,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R (R Z7723 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5019,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2015,(R Z5803 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6978,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z251,Z3799,Z251,Z251⟩,⟨(R u26 Z1296 26),(R Z5170 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2318,Z6158,Z2318,Z2318⟩,⟨(R u127 Z3045 127),Z7118,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4298 u22 22) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1497,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3219,(R (R Z7252 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z689,(R Z4859 u102 102),Z689,Z689⟩,⟨Z1799,(R Z5665 u106 106),Z1799,Z1799⟩,⟨(R Z2669 u20 20),Z6827,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3359,(R (R Z7583 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,Z7747,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5054,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5839 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7000,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R (R Z5319 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2348,Z6402,Z2348,Z2348⟩,⟨(R Z3096 u44 44),Z7150,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4660 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5409 u22 22) u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6718,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),(R (R Z7284 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4911 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1848,(R (R Z5724 u96 96) u102 102),Z1848,Z1848⟩,⟨(R u84 Z2693 84),Z6861,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3437,Z7628,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3706,(R (R Z7782 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),(R (R Z5091 u78 78) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5994,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z7035,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,Z3884,Z364,Z364⟩,⟨Z1393,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1393,Z1393⟩,⟨Z2365,Z6478,Z2365,Z2365⟩,⟨(R u63 Z3126 63),Z7179,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z586,(R (R Z4757 u78 78) u96 96),Z586,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),Z6737,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),Z7343,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4946 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z5755 u102 102),Z1911,Z1911⟩,⟨Z2750,Z6891,Z2750,Z2750⟩,⟨Z3495,Z7651,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7665,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R (R Z4951 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),(R Z5760 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2775 u22 22),Z6898,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u84 Z173 84),Z3716,Z7794,(R u84 Z173 84)⟩,⟨(R u88 Z1161 88),(R (R Z5120 u78 78) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R (R Z6011 u44 44) u108 108),Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z7043,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z3988 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1400,(R (R Z5360 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2370,Z6519,Z2370,Z2370⟩,⟨(R u127 Z3151 127),Z7194,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4786 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5484,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6746,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),Z7359,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7692 u44 44) u108 108),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5002 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,(R Z5790 u102 102),Z1989,Z1989⟩,⟨(R u63 Z2814 63),Z6921,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z7840,(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R Z5156 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2236 u108 108),Z6095,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7097,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z5376 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2454,(R (R Z6610 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3208,Z7236,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4838 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5621 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3319,(R (R Z7448 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7729,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5032,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2063 104),(R Z5812 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2880 u40 40),Z6984,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z269,Z3816,Z269,Z269⟩,⟨(R u26 Z1301 26),(R Z5178 u78 78),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2329,(R (R Z6214 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,(R (R Z4310 u22 22) u86 86),Z481,Z481⟩,⟨Z1504,(R (R Z5393 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z7257,Z3224,Z3224⟩⟩,⟨⟨Z695,(R Z4876 u106 106),Z695,Z695⟩,⟨Z1814,(R Z5689 u106 106),Z1814,Z1814⟩,⟨Z2678,Z6837,Z2678,Z2678⟩,⟨Z3380,Z7593,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R (R Z7759 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1038,(R (R (R (R Z5077 u22 22) u78 78) u86 86) u96 96),Z1038,Z1038⟩,⟨Z2099,Z5864,Z2099,Z2099⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7012,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1371,(R (R Z5326 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2353,(R (R Z6430 u44 44) u108 108),Z2353,Z2353⟩,⟨Z3108,(R (R Z7163 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z543 79),Z4738,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5415 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6723,Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z7289,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4916 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1860,(R (R Z5736 u96 96) u106 106),Z1860,Z1860⟩,⟨(R u49 Z2717 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,(R (R Z7638 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7678 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4962,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R Z5769 u106 106),Z1930,Z1930⟩,⟨(R Z2779 u22 22),Z6902,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3724,(R (R Z7809 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5139 u78 78) u96 96) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2155,Z6023,Z2155,Z2155⟩,⟨Z2965,(R (R Z7048 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4125 u22 22) u78 78) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1407 26),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6551 u44 44) u108 108),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3162 127),Z7217,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R (R Z4791 u22 22) u86 86),Z602,Z602⟩,⟨Z1726,(R Z5598 u96 96),Z1726,Z1726⟩,⟨(R u113 Z2577 113),Z6753,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3272 63),Z7376,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7696,(R u1 Z39 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5007 u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2002 u40 40),(R (R Z5796 u102 102) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6966 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R (R Z7846 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u26 Z1289 26),(R (R Z5160 u78 78) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨Z3018,Z7104,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1483,(R (R Z5380 u22 22) u86 86),Z1483,Z1483⟩,⟨(R Z2478 u40 40),Z6623,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3212,(R (R Z7243 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4852 u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R Z5636 u106 106),Z1786,Z1786⟩,⟨Z2647,(R (R Z6813 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3324,Z7487,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7737,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5038 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2074 104),(R Z5817 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6990,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3828,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u26 Z1305 26),(R Z5187 u78 78),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2339,(R (R Z6274 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3068,Z7135,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4561 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1512 26),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2528 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3228,Z7264,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z727 15),Z4889,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1821,(R Z5713 u96 96),Z1821,Z1821⟩,⟨Z2684,Z6844,Z2684,Z2684⟩,⟨Z3395,(R (R Z7607 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z7763,Z139⟩,⟨Z1064,(R (R (R (R Z5081 u22 22) u78 78) u86 86) u106 106),Z1064,Z1064⟩,⟨Z2107,Z5958,Z2107,Z2107⟩,⟨Z2912,(R (R Z7027 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R (R Z5344 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2358,Z6446,Z2358,Z2358⟩,⟨Z3119,Z7168,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z551 79),Z4743,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),Z5441,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2545 49),Z6729,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),Z7321,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4937 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R Z5747 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z6882,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,Z7642,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7683,(R u65 Z26 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4981,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1934,(R Z5773 u106 106),Z1934,Z1934⟩,⟨(R Z2801 u86 86),Z6907,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z187 84),Z3739,Z7813,(R u84 Z187 84)⟩,⟨Z1235,(R (R Z5144 u78 78) u96 96),Z1235,Z1235⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨Z2977,Z7058,Z2977,Z2977⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4164 u78 78) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u84 Z1429 84),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6563,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z7223,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4795 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1735,(R Z5604 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2598 49),Z6760,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7710,(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R Z5011 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2009 104),(R (R Z5800 u102 102) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6973,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3774,Z7850,Z244⟩,⟨(R u26 Z1293 26),(R Z5166 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2304,(R (R Z6150 u44 44) u108 108),Z2304,Z2304⟩,⟨(R u63 Z3030 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4290 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1494,Z1494⟩,⟨(R Z2503 u108 108),Z6667,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3216,Z7248,Z3216,Z3216⟩⟩,⟨⟨(R Z669 u78 78),(R Z4856 u96 96),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1791,(R (R Z5656 u96 96) u106 106),Z1791,Z1791⟩,⟨Z2658,Z6818,Z2658,Z2658⟩,⟨Z3351,Z7575,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R (R Z7743 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5051,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5827,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2889 88),Z6997,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3832,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1311 26),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2344,(R (R Z6330 u44 44) u108 108),Z2344,Z2344⟩,⟨Z3093,Z7144,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4596 u102 102) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R Z5402 u22 22) u86 86) u106 106),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6710,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R (R Z7278 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4908 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5720 u96 96) u102 102),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2690,Z6854,Z2690,Z2690⟩,⟨Z3432,(R (R Z7625 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3699,Z7767,Z152⟩,⟨(R Z1074 u86 86),(R (R (R Z5085 u22 22) u78 78) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z5982,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2929 49),Z7031,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z349,Z3880,Z349,Z349⟩,⟨Z1389,(R (R Z5349 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2362,(R (R Z6474 u44 44) u108 108),Z2362,Z2362⟩,⟨(R Z3123 u108 108),Z7173,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z562,Z4748,Z562,Z562⟩,⟨(R Z1631 u24 24),(R Z5458 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),Z6733,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z7333,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R Z5752 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6888,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,Z7648,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,Z7687,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4988,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,Z5784,Z1944,Z1944⟩,⟨(R (R Z2805 u86 86) u102 102),Z6914,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R (R Z7834 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u26 Z1242 26),(R (R Z5148 u78 78) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2229,(R (R Z6082 u44 44) u108 108),Z2229,Z2229⟩,⟨Z2992,(R (R Z7077 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z406,(R (R Z4256 u22 22) u86 86),Z406,Z406⟩,⟨Z1447,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6583 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z7228,Z3195,Z3195⟩⟩,⟨⟨(R Z617 u108 108),(R Z4802 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5608 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2623 113),Z6768,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3298 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R Z7724 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z949 84),(R (R Z5022 u102 102) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2019,(R Z5805 u102 102),Z2019,Z2019⟩,⟨Z2855,Z6979,Z2855,Z2855⟩⟩,⟨⟨Z256,Z3800,Z256,Z256⟩,⟨(R u26 Z1297 26),(R (R Z5173 u78 78) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2319,Z6163,Z2319,Z2319⟩,⟨(R u127 Z3049 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4300 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1499,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z7253,Z3220,Z3220⟩⟩,⟨⟨Z690,Z4864,Z690,Z690⟩,⟨Z1800,(R Z5672 u102 102),Z1800,Z1800⟩,⟨(R Z2670 u20 20),Z6829,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R (R Z7754 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5055,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2083,(R Z5843 u106 106),Z2083,Z2083⟩,⟨(R u104 Z2897 104),(R (R Z7004 u44 44) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1364,Z1364⟩,⟨Z2349,Z6406,Z2349,Z2349⟩,⟨(R Z3097 u44 44),Z7151,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4672 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R Z5410 u22 22) u86 86),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z6719,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3239 63),(R (R Z7285 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4912 u78 78) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),(R (R Z5725 u96 96) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2694,(R (R Z6869 u44 44) u108 108),Z2694,Z2694⟩,⟨Z3451,Z7629,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3708,(R (R Z7787 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R Z1154 u24 24),(R (R Z5093 u78 78) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,Z5995,Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z7036,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3885,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1394,(R (R Z5353 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2366,Z6482,Z2366,Z2366⟩,⟨(R u63 Z3127 63),(R (R Z7183 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4761 u78 78) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R (R Z7348 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4947 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5756 u102 102),Z1912,Z1912⟩,⟨Z2753,Z6892,Z2753,Z2753⟩,⟨Z3496,(R (R Z7655 u44 44) u108 108),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7666,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4953,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),(R Z5761 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2776 u22 22),Z6899,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u84 Z175 84),Z3718,Z7795,(R u84 Z175 84)⟩,⟨(R u88 Z1162 88),(R (R Z5131 u78 78) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,Z6014,Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z7044,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4058 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,(R (R Z5361 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2377,Z6522,Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z7199,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z593,(R (R (R Z4788 u22 22) u86 86) u96 96),Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5589 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6747,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3269 63),Z7361,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7693,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5003 u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,(R Z5791 u102 102),Z1990,Z1990⟩,⟨(R u63 Z2815 63),(R (R Z6927 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7843 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R (R Z5157 u78 78) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2237 u108 108),Z6096,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7098,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,(R (R Z5377 u22 22) u86 86),Z1480,Z1480⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6611 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3209,Z7237,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),(R Z4842 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R Z5623 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6790,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,Z7450,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7731,(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z5033,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2064 104),(R Z5813 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2881 u24 24),(R (R Z6987 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z270 u22 22),Z3817,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1302 26),(R Z5179 u78 78),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2330,(R (R Z6215 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3061 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4312 u22 22) u86 86),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1506 26),(R (R Z5394 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3225,(R (R Z7260 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z696,Z4877,Z696,Z696⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨Z2681,Z6838,Z2681,Z2681⟩,⟨Z3392,Z7596,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R Z7760 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5078 u22 22) u78 78) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2102,Z5869,Z2102,Z2102⟩,⟨(R u88 Z2903 88),Z7014,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1376,Z1376⟩,⟨Z2355,Z6434,Z2355,Z2355⟩,⟨Z3110,(R (R Z7164 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z544 79),Z4739,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5416 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z7290,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4917 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1863 104),(R Z5742 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2719 49),Z6879,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7639,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R (R Z7679 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4964,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1931,(R Z5770 u106 106),Z1931,Z1931⟩,⟨Z2781,Z6904,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z183 84),Z3733,(R (R Z7810 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5140 u78 78) u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2156,Z6026,Z2156,Z2156⟩,⟨Z2966,Z7050,Z2966,Z2966⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4126 u22 22) u78 78) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1410 26),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6555,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3163 127),Z7218,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,(R (R (R Z4792 u22 22) u86 86) u106 106),Z603,Z603⟩,⟨Z1727,(R (R Z5599 u96 96) u102 102),Z1727,Z1727⟩,⟨Z2593,Z6754,Z2593,Z2593⟩,⟨(R u63 Z3273 63),(R (R Z7383 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7700 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z917,(R Z5008 u96 96),Z917,Z917⟩,⟨(R u104 Z2004 104),(R (R Z5797 u102 102) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6967,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R (R Z7847 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u26 Z1290 26),(R (R Z5161 u78 78) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u63 Z3019 63),Z7106,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R (R Z5381 u22 22) u86 86),Z1490,Z1490⟩,⟨(R (R Z2479 u40 40) u44 44),Z6624,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3213,Z7244,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),(R Z4853 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,Z5648,Z1787,Z1787⟩,⟨Z2652,Z6814,Z2652,Z2652⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3649,Z7738,Z87⟩,⟨(R u84 Z1006 84),(R Z5039 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2075 104),(R Z5819 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6992,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3829,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u26 Z1306 26),(R Z5189 u78 78),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2340,(R (R Z6275 u44 44) u108 108),Z2340,Z2340⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4564 u106 106),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1513 26),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3229,(R (R Z7267 u44 44) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z728 15),Z4894,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,(R Z5715 u96 96),Z1822,Z1822⟩,⟨Z2687,Z6846,Z2687,Z2687⟩,⟨Z3397,(R (R Z7618 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z7764,Z141⟩,⟨(R Z1070 u86 86),(R (R (R Z5082 u22 22) u78 78) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,Z5962,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1383,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1383,Z1383⟩,⟨Z2359,Z6454,Z2359,Z2359⟩,⟨(R Z3120 u108 108),Z7169,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4744 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R Z5443 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),Z6730,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R (R Z7327 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4939 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z5748 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6884,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,Z7644,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7684,(R u65 Z27 65)⟩,⟨Z811,(R Z4982 u102 102),Z811,Z811⟩,⟨Z1941,Z5774,Z1941,Z1941⟩,⟨(R (R Z2802 u86 86) u102 102),Z6909,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z189,Z3741,Z7815,Z189⟩,⟨(R u26 Z1236 26),(R (R Z5145 u78 78) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2210 u44 44),Z6063,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u26 Z2978 26),(R (R Z7063 u44 44) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4173 u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1430,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6564,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z7224,Z3175,Z3175⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4796 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1736,(R Z5605 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2610 49),Z6761,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3293 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z7718 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z5012 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),(R (R Z5801 u102 102) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6974,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3793,Z7852,Z247⟩,⟨(R u26 Z1294 26),(R Z5167 u78 78),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2316,(R (R Z6151 u44 44) u108 108),Z2316,Z2316⟩,⟨(R u63 Z3031 63),Z7114,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z455,(R (R Z4294 u22 22) u86 86),Z455,Z455⟩,⟨Z1495,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6670,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3217,Z7249,Z3217,Z3217⟩⟩,⟨⟨Z686,(R Z4857 u96 96),Z686,Z686⟩,⟨Z1796,(R Z5660 u96 96),Z1796,Z1796⟩,⟨Z2661,Z6819,Z2661,Z2661⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3660,Z7744,(R u1 Z92 1)⟩,⟨(R u84 Z1011 84),Z5052,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5828,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2891 104),Z6998,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3841,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1314 26),(R (R Z5317 u22 22) u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2345,(R (R Z6331 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3094 u44 44),(R (R Z7147 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4606 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5404 u22 22) u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6713,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3235 63),Z7282,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4909 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5721 u96 96) u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u84 Z2691 84),Z6855,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3434,(R (R Z7626 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z154,Z3701,Z7768,Z154⟩,⟨Z1075,(R (R (R Z5086 u22 22) u78 78) u86 86),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z5986,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z7032,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1390,(R (R Z5350 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2363,(R (R Z6475 u44 44) u108 108),Z2363,Z2363⟩,⟨Z3124,Z7177,Z3124,Z3124⟩⟩,⟨⟨Z565,Z4749,Z565,Z565⟩,⟨Z1659,(R Z5459 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6735,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4944 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z5753 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,Z7649,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,Z7688,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4989,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1945 u40 40),Z5785,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3758,(R (R Z7835 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1273,(R (R Z5150 u78 78) u106 106),Z1273,Z1273⟩,⟨Z2230,(R (R Z6083 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3002,Z7079,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4262 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6591,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z7229,Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4827 u96 96),Z618,Z618⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5610 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R Z3316 u96 96),Z7423,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7725 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z951 84),(R Z5025 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2029,(R Z5806 u102 102),Z2029,Z2029⟩,⟨Z2859,Z6980,Z2859,Z2859⟩⟩,⟨⟨Z258,Z3810,Z258,Z258⟩,⟨(R u26 Z1298 26),(R (R Z5174 u78 78) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2326,Z6182,Z2326,Z2326⟩,⟨(R u127 Z3050 127),Z7127,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,(R (R Z4302 u22 22) u86 86),Z472,Z472⟩,⟨Z1500,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R (R Z6677 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,Z7254,Z3221,Z3221⟩⟩,⟨⟨Z691,(R (R Z4869 u102 102) u106 106),Z691,Z691⟩,⟨Z1808,(R Z5674 u102 102),Z1808,Z1808⟩,⟨(R Z2671 u20 20),Z6830,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3373,Z7585,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,Z7755,(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z5073 u22 22) u78 78) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2084,(R Z5849 u106 106),Z2084,Z2084⟩,⟨(R u88 Z2898 88),Z7005,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,(R (R Z5321 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2350,Z6410,Z2350,Z2350⟩,⟨Z3099,(R (R Z7158 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),(R Z4733 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5412 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6720,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R (R Z7286 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4913 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),(R (R Z5732 u96 96) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,(R (R Z6874 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3452,Z7631,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3710,(R (R Z7788 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u88 Z1156 88),(R Z5098 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2142,Z5998,Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z7040,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3911 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1395 26),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2367,Z6494,Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z7186,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4764 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5464 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z6739,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z7351,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4948 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,(R Z5757 u102 102),Z1913,Z1913⟩,⟨Z2756,Z6893,Z2756,Z2756⟩,⟨Z3498,Z7658,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34238 ok34238)
